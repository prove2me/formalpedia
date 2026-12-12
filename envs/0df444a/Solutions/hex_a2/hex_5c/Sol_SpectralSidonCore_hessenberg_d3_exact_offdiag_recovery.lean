-- Prove2me | solution 1 for SpectralSidonCore.hessenberg_d3_exact_offdiag_recovery
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:07:09.287096+00:00
-- url     : https://prove2.me/submissions/95262772-7290-46fc-b772-e36e23c03662

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution
    (s1 s3 u12 u23 u13 u12' u23' u13' : Int)
    (hgap : s1 < s3)
    (h0 : 0 ≤ u13) (h1 : 4 * u13 < 2 * (s3 - s1))
    (h0' : 0 ≤ u13') (h1' : 4 * u13' < 2 * (s3 - s1))
    (he2 : 2 * (u12 + u23) = 2 * (u12' + u23'))
    (he3 : 2 * (s3 * u12 + s1 * u23) - 4 * u13 = 2 * (s3 * u12' + s1 * u23') - 4 * u13') :
    u12 = u12' ∧ u23 = u23' ∧ u13 = u13' := by
  have hsum : u12 + u23 = u12' + u23' := by omega
  have hkey : 2 * (s3 - s1) * (u12 - u12') = 4 * (u13 - u13') := by
    have hdiff : u23 - u23' = -(u12 - u12') := by omega
    have hlin : 2 * (s3 * (u12 - u12') + s1 * (u23 - u23')) = 4 * (u13 - u13') := by
      simp only [Int.mul_sub, Int.mul_add]
      omega
    rw [hdiff] at hlin
    simp only [Int.mul_neg, Int.sub_mul, Int.mul_sub, Int.mul_assoc] at hlin ⊢
    omega
  have hu12 : u12 = u12' := by
    by_cases hlt : u12 < u12'
    · have : 2 * (s3 - s1) * (u12 - u12') ≤ -(2 * (s3 - s1)) := by
        have hle : u12 - u12' ≤ -1 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * (s3 - s1) by omega)
        simp only [Int.mul_neg, Int.mul_one] at hm
        exact hm
      omega
    · by_cases hgt : u12' < u12
      · have : 2 * (s3 - s1) ≤ 2 * (s3 - s1) * (u12 - u12') := by
          have hge : 1 ≤ u12 - u12' := by omega
          have hm := Int.mul_le_mul_of_nonneg_left hge (show 0 ≤ 2 * (s3 - s1) by omega)
          simp only [Int.mul_one] at hm
          exact hm
        omega
      · omega
  rw [hu12] at hkey hsum
  simp only [Int.sub_self, Int.mul_zero] at hkey
  exact ⟨hu12, by omega, by omega⟩
