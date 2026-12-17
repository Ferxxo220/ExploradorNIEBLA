from juego import linea_base
for s in range(30):
    j = linea_base("instancias/explorador.json", "codiciosa", s)
    print(s, j.puntaje(), j.turno, j.motivo, len(j.con_llave))