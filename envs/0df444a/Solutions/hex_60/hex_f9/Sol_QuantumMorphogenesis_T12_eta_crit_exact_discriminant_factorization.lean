-- Prove2me | solution 1 for QuantumMorphogenesis.T12_eta_crit_exact_discriminant_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:20:39.779623+00:00
-- url     : https://prove2.me/submissions/13b061d7-cd08-4ebd-8203-43a69729ac5f

theorem solution (g1 g2 a b : Int) :
    let A := (a + b) * (a + b) - 4 * (g1 * g2)
    let B := -2 * (g1 + g2) * (b - a)
    let C := (g1 + g2) * (g1 + g2) - 4 * (g1 * g2 - a * b)
    B * B - 4 * A * C = 16 * (g1 * g2 - a * b) * ((g1 - g2) * (g1 - g2) + (a + b) * (a + b)) := by
  dsimp only
  have hT2 : (g1 + g2) * (g1 + g2) = (g1 - g2) * (g1 - g2) + 4 * (g1 * g2) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have h1 : g2 * g1 = g1 * g2 := by ac_rfl
    rw [h1]; omega
  have hV2 : (b - a) * (b - a) = (a + b) * (a + b) - 4 * (a * b) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have h1 : b * a = a * b := by ac_rfl
    rw [h1]; omega
  have hC : (g1 + g2) * (g1 + g2) - 4 * (g1 * g2 - a * b) = (g1 - g2) * (g1 - g2) + 4 * (a * b) := by
    omega
  have hB2 : (-2 * (g1 + g2) * (b - a)) * (-2 * (g1 + g2) * (b - a)) =
      4 * (((g1 + g2) * (g1 + g2)) * ((b - a) * (b - a))) := by
    have t1 : -2 * (g1 + g2) * (b - a) = -(2 * (g1 + g2) * (b - a)) := by
      simp only [Int.neg_mul]
    rw [t1, Int.neg_mul_neg]
    have t2 : 2 * (g1 + g2) * (b - a) * (2 * (g1 + g2) * (b - a)) =
        (2 * 2) * (((g1 + g2) * (g1 + g2)) * ((b - a) * (b - a))) := by ac_rfl
    rw [t2]; rfl
  rw [hB2, hC, hT2, hV2]
  generalize (g1 - g2) * (g1 - g2) = U2
  generalize (a + b) * (a + b) = S2
  generalize g1 * g2 = P
  generalize a * b = Q
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have e1 : U2 * S2 = S2 * U2 := by ac_rfl
  have e2 : 4 * P * S2 = 4 * (P * S2) := by ac_rfl
  have e3 : 4 * P * (4 * Q) = 16 * (P * Q) := by ac_rfl
  have e4 : 4 * S2 * U2 = 4 * (S2 * U2) := by ac_rfl
  have e5 : 4 * S2 * (4 * Q) = 16 * (Q * S2) := by ac_rfl
  have e6 : 4 * (4 * P) * U2 = 16 * (P * U2) := by ac_rfl
  have e7 : 4 * (4 * P) * (4 * Q) = 64 * (P * Q) := by ac_rfl
  have e8 : 4 * (U2 * (4 * Q)) = 16 * (Q * U2) := by ac_rfl
  have e9 : 4 * (4 * (P * S2)) = 16 * (P * S2) := by ac_rfl
  have e10 : 4 * (16 * (P * Q)) = 64 * (P * Q) := by ac_rfl
  have e11 : 16 * P * U2 = 16 * (P * U2) := by ac_rfl
  have e12 : 16 * Q * U2 = 16 * (Q * U2) := by ac_rfl
  have e13 : 16 * P * S2 = 16 * (P * S2) := by ac_rfl
  have e14 : 16 * Q * S2 = 16 * (Q * S2) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  omega
