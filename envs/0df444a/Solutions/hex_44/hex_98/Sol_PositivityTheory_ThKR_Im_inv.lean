-- Prove2me | solution 1 for PositivityTheory.ThKR.Im.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:49:34.260377+00:00
-- url     : https://prove2.me/submissions/d3d071a1-b735-4c70-8a05-1d943fd8f71a

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.RealWeil PositivityTheory.RL.Up
variable {l : Type} [Fintype l]
variable [DecidableEq l]
namespace PositivityTheory.ThKR
namespace Im
theorem _root_.solution {s s' : Matrix (l ⊕ l) (l ⊕ l) ℝ} {U : (Sch l →L[ℂ] Sch l)ˣ} (h : Im s U.1) (hs : s * s' = 1) :
    Im s' U⁻¹.1 := by
  have e : ∀ f, U.1 (U⁻¹.1 f) = f := fun f => by rw [← ContinuousLinearMap.mul_apply, Units.mul_inv]; rfl
  have e' : ∀ f, U⁻¹.1 (U.1 f) = f := fun f => by rw [← ContinuousLinearMap.mul_apply, Units.inv_mul]; rfl
  refine ⟨fun f => by rw [← h.1, e], fun w f => ?_⟩
  have := h.2 (s' *ᵥ w) (U⁻¹.1 f)
  rw [mulVec_mulVec, hs, one_mulVec, e] at this
  rw [← this, e']
end Im
end PositivityTheory.ThKR
