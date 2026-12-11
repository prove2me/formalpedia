-- Prove2me | solution 1 for QuantumMorphogenesis.T20_dephasing_reactivity_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:22:37.26796+00:00
-- url     : https://prove2.me/submissions/0acf671a-bcf4-454b-9ad2-11ce320a0f72

theorem solution (g1 g2 a b gp : Int) :
    (a + b) * (a + b) - 4 * ((g1 + gp) * (g2 + gp)) =
    ((g1 - g2) * (g1 - g2) + (a + b) * (a + b)) - (g1 + g2 + 2 * gp) * (g1 + g2 + 2 * gp) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : g2 * g1 = g1 * g2 := by ac_rfl
  have h2 : gp * g2 = g2 * gp := by ac_rfl
  have h3 : g1 * (2 * gp) = 2 * (g1 * gp) := by ac_rfl
  have h4 : g2 * (2 * gp) = 2 * (g2 * gp) := by ac_rfl
  have h5 : 2 * gp * g1 = 2 * (g1 * gp) := by ac_rfl
  have h6 : 2 * gp * g2 = 2 * (g2 * gp) := by ac_rfl
  have h7 : 2 * gp * (2 * gp) = 4 * (gp * gp) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega
