-- Prove2me | solution 1 for ConvexBodyAffineGeometry.szasz_det_3x3_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:51:00.948585+00:00
-- url     : https://prove2.me/submissions/a239cfce-ff6d-4825-9fca-58e4d0d14ec3

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_64.hex_71.Thm_ConvexBodyAffineGeometry_hadamard_3x3_schur_deficit
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution
    (a b c d e f : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hM12 : 0 ≤ a * b - d ^ 2) (hM13 : 0 ≤ a * c - e ^ 2) (hM23 : 0 ≤ b * c - f ^ 2)
    (hdet : 0 ≤ a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)) :
    let M12 := a * b - d ^ 2
    let M13 := a * c - e ^ 2
    let M23 := b * c - f ^ 2
    let detB := a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)
    M12 * M13 - a * detB = (a * f - d * e) ^ 2 ∧
    M12 * M23 - b * detB = (b * e - d * f) ^ 2 ∧
    M13 * M23 - c * detB = (c * d - e * f) ^ 2 ∧
    detB ^ 4 ≤ (M12 * M13 * M23) ^ 2 := by
  intro M12 M13 M23 detB
  have h1 : M12 * M13 - a * detB = (a * f - d * e) ^ 2 := by grind
  have h2 : M12 * M23 - b * detB = (b * e - d * f) ^ 2 := by grind
  have h3 : M13 * M23 - c * detB = (c * d - e * f) ^ 2 := by grind
  have h1le : a * detB ≤ M12 * M13 := by have := sq_nonneg (a * f - d * e); omega
  have h2le : b * detB ≤ M12 * M23 := by have := sq_nonneg (b * e - d * f); omega
  have h3le : c * detB ≤ M13 * M23 := by have := sq_nonneg (c * d - e * f); omega
  have hadet : 0 ≤ a * detB := Int.mul_nonneg (by omega) hdet
  have hbdet : 0 ≤ b * detB := Int.mul_nonneg (by omega) hdet
  have hcdet : 0 ≤ c * detB := Int.mul_nonneg (by omega) hdet
  have h12 : (a * detB) * (b * detB) ≤ (M12 * M13) * (M12 * M23) :=
    Int.mul_le_mul h1le h2le hbdet (Int.mul_nonneg hM12 hM13)
  have h123 : ((a * detB) * (b * detB)) * (c * detB) ≤ ((M12 * M13) * (M12 * M23)) * (M13 * M23) :=
    Int.mul_le_mul h12 h3le hcdet (Int.mul_nonneg (Int.mul_nonneg hM12 hM13) (Int.mul_nonneg hM12 hM23))
  have hhad := (hadamard_3x3_schur_deficit a b c d e f ha hc hM12).2
  have hdet3_nonneg : 0 ≤ detB ^ 3 := by
    have : detB ^ 3 = detB * detB ^ 2 := by grind
    rw [this]; exact Int.mul_nonneg hdet (sq_nonneg detB)
  have hdet4_le : detB ^ 4 ≤ (a * b * c) * detB ^ 3 := by
    have : detB ^ 4 = detB * detB ^ 3 := by grind
    rw [this]; exact Int.mul_le_mul_of_nonneg_right hhad hdet3_nonneg
  have hlhs : ((a * detB) * (b * detB)) * (c * detB) = (a * b * c) * detB ^ 3 := by grind
  have hrhs : ((M12 * M13) * (M12 * M23)) * (M13 * M23) = (M12 * M13 * M23) ^ 2 := by grind
  rw [hlhs, hrhs] at h123
  exact ⟨h1, h2, h3, by omega⟩
