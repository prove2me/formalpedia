-- Prove2me | solution 1 for GlobalTheory.MixedDiscriminant.alt_sum_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:42.9318+00:00
-- url     : https://prove2.me/submissions/4cd0c27b-670d-4170-9af3-688e95cebaa1

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}
namespace GlobalTheory.MixedDiscriminant
theorem _root_.solution (N : Matrix (Fin n) (Fin n) ℂ) (p : Equiv.Perm (Fin n)) :
    ∑ t : Equiv.Perm (Fin n), ((Equiv.Perm.sign t : ℤ) : ℂ) * ∏ k, N (t (p k)) k =
      (N.submatrix id p.symm).det := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Equiv.prod_comp p (fun i => N.submatrix id p.symm (t i) i)]
  simp
end GlobalTheory.MixedDiscriminant
