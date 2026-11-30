-- Prove2me | solution 1 for Nikodym.LowerBound.totalDegree_Z_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:46.302946+00:00
-- url     : https://prove2.me/submissions/c1fb9aaf-7c0c-4ed2-899b-bf1f39e868fc

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Theorems.hex_f5.hex_fe.Thm_Nikodym_LowerBound_Z_eq_sum

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hdeg : ∀ i, (g i).natDegree = q) (i : Fin d) :
    (Z g i).totalDegree ≤ q := by
  rw [Z_eq_sum hdeg i]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [mem_range] at hk
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  omega
end Nikodym.LowerBound
