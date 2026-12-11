-- Prove2me | solution 1 for QuantumEcology.T17_sic_povm_parseval_mortality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:17:24.914895+00:00
-- url     : https://prove2.me/submissions/0d288240-e59d-4447-976d-914457587ce6

theorem solution (m1 m2 m3 m4 x1 x2 x3 x4 : Int) :
    let M0 := m1 + m2 + m3 + m4
    let Mx := m1 + m2 - m3 - m4
    let My := m1 - m2 + m3 - m4
    let Mz := m1 - m2 - m3 + m4
    let X  := x1 + x2 + x3 + x4
    let Px := x1 + x2 - x3 - x4
    let Py := x1 - x2 + x3 - x4
    let Pz := x1 - x2 - x3 + x4
    4 * (m1 * x1 + m2 * x2 + m3 * x3 + m4 * x4) = M0 * X + Mx * Px + My * Py + Mz * Pz := by
  intro M0 Mx My Mz X Px Py Pz
  dsimp only [M0, Mx, My, Mz, X, Px, Py, Pz]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega
