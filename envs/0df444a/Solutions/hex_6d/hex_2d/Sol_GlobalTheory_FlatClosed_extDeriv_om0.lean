-- Prove2me | solution 1 for GlobalTheory.FlatClosed.extDeriv_om0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:46.268544+00:00
-- url     : https://prove2.me/submissions/af97b395-78d1-4160-8116-02b093ee981d

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Theorems.hex_f2.hex_d1.Thm_GlobalTheory_FlatClosed_contDiffAt_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatClosed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
namespace GlobalTheory.FlatClosed
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap B τ → ∀ P ∈ cov B g, extDeriv (om0 τ) P = 0 := by
  intro g E _ _ _ B τ hτ P hP
  have e : om0 τ = fun Q => ((fun _ : Fl g => symp g) (flat τ Q)).compContinuousLinearMap
      (fderiv ℝ (flat τ) Q) := rfl
  rw [e, extDeriv_pullback (differentiableAt_const _) (contDiffAt_flat hτ hP)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)]
  have h0 : extDeriv (fun _ : Fl g => symp g) (flat τ P) = 0 := by
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [h0]
  ext v
  simp
end GlobalTheory.FlatClosed
