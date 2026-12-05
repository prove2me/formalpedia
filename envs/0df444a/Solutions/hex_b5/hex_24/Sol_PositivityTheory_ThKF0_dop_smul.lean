-- Prove2me | solution 1 for PositivityTheory.ThKF0.dop_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:32:45.386376+00:00
-- url     : https://prove2.me/submissions/e20f2d9c-481e-4032-8bb9-8f9440223e73

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
import Definitions.hex_8f.hex_6e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsGaussBox
import Theorems.hex_bc.hex_6c.Thm_PositivityTheory_ThKF0_Lib_op_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt Lib
variable {A κ κ₀ κ₁ : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Fintype κ] [Fintype κ₀] [Fintype κ₁] (ε : κ ≃ κ₀ ⊕ κ₁)
theorem solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V) (L : V →L[ℝ] ℝ) (c : ℂ) (f : 𝓢(V, ℂ)) :
    dop a L (c • f) = c • dop a L f := by
  ext x
  have h1 := op_apply a L (c • f) x
  have h2 := op_apply a L f x
  rw [LineDeriv.lineDerivOp_smul] at h1
  change op a L (c • f) x = c * op a L f x
  rw [h1, h2]
  change c * _ + _ * (_ * (c * _)) = _
  ring
