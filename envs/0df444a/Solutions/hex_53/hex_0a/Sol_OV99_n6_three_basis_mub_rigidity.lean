-- Prove2me | solution 1 for OV99.n6_three_basis_mub_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:59:11.444147+00:00
-- url     : https://prove2.me/submissions/93bae478-0d15-422b-9924-40aea68b7146

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_a9.hex_93.Thm_OV99_n6_three_basis_amgm_bound
import Theorems.hex_57.hex_cd.Thm_OV99_sq_nonneg

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (x y z d : Int) (hd : 0 < d)
    (hx : -d ≤ x ∧ x ≤ d) (hy : -d ≤ y ∧ y ≤ d) (hz : -d ≤ z ∧ z ≤ d)
    (heq : 11 * d * (x * x + y * y + z * z) - 9 * (x * y * z) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hlb := n6_three_basis_amgm_bound x y z d hx hy hz
  have hx2 := sq_nonneg x; have hy2 := sq_nonneg y; have hz2 := sq_nonneg z
  have hsum0 : x * x + y * y + z * z = 0 := by
    rcases Int.lt_or_eq_of_le (show 0 ≤ x * x + y * y + z * z by omega) with hpos | hzero
    · have := Int.mul_pos (show 0 < 8 * d by omega) hpos; omega
    · exact hzero.symm
  have sqz : ∀ a : Int, a * a = 0 → a = 0 := by
    intro a ha
    rcases Int.lt_trichotomy a 0 with hlt | rfl | hgt
    · have := Int.mul_pos_of_neg_of_neg hlt hlt; omega
    · rfl
    · have := Int.mul_pos hgt hgt; omega
  exact ⟨sqz x (by omega), sqz y (by omega), sqz z (by omega)⟩
