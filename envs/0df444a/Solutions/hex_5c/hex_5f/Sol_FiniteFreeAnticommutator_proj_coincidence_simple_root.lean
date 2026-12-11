-- Prove2me | solution 1 for FiniteFreeAnticommutator.proj_coincidence_simple_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:42:47.478115+00:00
-- url     : https://prove2.me/submissions/15d14ab5-85d3-4eb9-a2ca-4bb0e04c9c3b

theorem solution (pj pk t_num t_den : Int)
    (hpj : 0 < pj) (hpk : 0 < pk) (ht1 : t_den < 2 * t_num) (ht2 : t_num < t_den) :
    let rj := -pj
    let rk := -pk
    let du := 2 * t_num
    let dv := -2 * (t_den - t_num)
    rj * dv - rk * du = 2 * (pj * (t_den - t_num) + pk * t_num) ∧
    0 < rj * dv - rk * du := by
  have heq : (-pj) * (-2 * (t_den - t_num)) - (-pk) * (2 * t_num) =
      2 * (pj * (t_den - t_num) + pk * t_num) := by
    grind
  constructor
  · exact heq
  · rw [heq]
    have h1 : 0 < pj * (t_den - t_num) := Int.mul_pos hpj (by omega)
    have h2 : 0 < pk * t_num := Int.mul_pos hpk (by omega)
    omega
