-- Prove2me | solution 1 for ConvexBodyAffineGeometry.ellipsoid_section_projection_attainment_2d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:52:51.587131+00:00
-- url     : https://prove2.me/submissions/2b9cb6b3-efe4-4710-b553-492f14b4898e

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_d1.hex_5b.Thm_ConvexBodyAffineGeometry_int_sq_eq_zero_iff
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution
    (lam1 lam2 x y : Int) (h1 : 0 < lam1) (h12 : lam1 ≤ lam2) :
    let uAu := lam1 * x ^ 2 + lam2 * y ^ 2
    let uAinvu := lam2 * x ^ 2 + lam1 * y ^ 2
    let normSq := x ^ 2 + y ^ 2
    0 ≤ uAu ∧ 0 ≤ uAinvu ∧
    (lam1 + lam2) ^ 2 * normSq ^ 2 - 4 * uAu * uAinvu
      = (lam2 - lam1) ^ 2 * (x ^ 2 - y ^ 2) ^ 2 ∧
    4 * uAu * uAinvu ≤ (lam1 + lam2) ^ 2 * normSq ^ 2 ∧
    (lam1 < lam2 → (4 * uAu * uAinvu = (lam1 + lam2) ^ 2 * normSq ^ 2 ↔ x ^ 2 = y ^ 2)) := by
  intro uAu uAinvu normSq
  have huAu : 0 ≤ uAu := by
    have t1 : 0 ≤ lam1 * x ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg x)
    have t2 : 0 ≤ lam2 * y ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg y)
    omega
  have huAinvu : 0 ≤ uAinvu := by
    have t1 : 0 ≤ lam2 * x ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg x)
    have t2 : 0 ≤ lam1 * y ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg y)
    omega
  have hid :
      (lam1 + lam2) ^ 2 * normSq ^ 2 - 4 * uAu * uAinvu
        = (lam2 - lam1) ^ 2 * (x ^ 2 - y ^ 2) ^ 2 := by
    grind
  have hnonneg : 0 ≤ (lam2 - lam1) ^ 2 * (x ^ 2 - y ^ 2) ^ 2 :=
    Int.mul_nonneg (sq_nonneg (lam2 - lam1)) (sq_nonneg (x ^ 2 - y ^ 2))
  have hiff : lam1 < lam2 → (4 * uAu * uAinvu = (lam1 + lam2) ^ 2 * normSq ^ 2 ↔ x ^ 2 = y ^ 2) := by
    intro hlt
    constructor
    · intro hEq
      have hprod0 : (lam2 - lam1) ^ 2 * (x ^ 2 - y ^ 2) ^ 2 = 0 := by omega
      have hgap_pos : 0 < (lam2 - lam1) ^ 2 := by
        have hpos : 0 < lam2 - lam1 := by omega
        have hmul := Int.mul_pos hpos hpos
        have hsq : (lam2 - lam1) ^ 2 = (lam2 - lam1) * (lam2 - lam1) := by grind
        omega
      have hxy_sq0 : (x ^ 2 - y ^ 2) ^ 2 = 0 := by
        by_cases h0 : (x ^ 2 - y ^ 2) ^ 2 = 0
        · exact h0
        · have hxy_pos : 0 < (x ^ 2 - y ^ 2) ^ 2 := by
            have := sq_nonneg (x ^ 2 - y ^ 2); omega
          have := Int.mul_pos hgap_pos hxy_pos
          omega
      have hxy0 : x ^ 2 - y ^ 2 = 0 := (int_sq_eq_zero_iff (x ^ 2 - y ^ 2)).mp hxy_sq0
      omega
    · intro hxy
      have h0 : (x ^ 2 - y ^ 2) ^ 2 = 0 := (int_sq_eq_zero_iff (x ^ 2 - y ^ 2)).mpr (by omega)
      have hmul0 : (lam2 - lam1) ^ 2 * (x ^ 2 - y ^ 2) ^ 2 = 0 := by rw [h0]; grind
      omega
  exact ⟨huAu, huAinvu, hid, by omega, hiff⟩
