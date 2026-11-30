-- Prove2me | solution 1 for GlobalTheory.JointHarm.inner_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:21:40.201389+00:00
-- url     : https://prove2.me/submissions/16b96b5a-bdcd-4736-87a6-c3ecda21a8e3

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Theorems.hex_6f.hex_4e.Thm_GlobalTheory_JointHarm_inner_X_mul
import Theorems.hex_10.hex_28.Thm_GlobalTheory_JointHarm_inner_pderiv
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
namespace GlobalTheory.JointHarm
theorem _root_.solution (h : IsFockIP ι) (u v : σ) (P Q : MvPolynomial σ ℂ) :
    inner ℂ (ι (polar ℂ u v P)) (ι Q) = inner ℂ (ι P) (ι (polar ℂ v u Q)) := by
  rw [polar_apply, polar_apply, inner_X_mul h, inner_pderiv h]
end GlobalTheory.JointHarm
