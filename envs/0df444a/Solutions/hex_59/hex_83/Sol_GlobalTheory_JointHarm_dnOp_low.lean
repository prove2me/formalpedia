-- Prove2me | solution 1 for GlobalTheory.JointHarm.dnOp_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:49.134461+00:00
-- url     : https://prove2.me/submissions/910147fd-cbab-4a47-9840-fef4db263cbf

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Theorems.hex_8e.hex_ef.Thm_GlobalTheory_JointHarm_dnOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (hd : d < 2) (P : Pol p q r s)
    (hP : P.IsHomogeneous d) : dnOp M P = 0 := by
  rw [dnOp_apply]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
  split_ifs
  · rfl
  · have h : (pderiv l' P).IsHomogeneous 0 := by
      have := hP.pderiv (i := l')
      rwa [show d - 1 = 0 by omega] at this
    rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 h), pderiv_C,
      smul_zero]
end GlobalTheory.JointHarm
