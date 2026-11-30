-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBox.exists_schwartz_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:04:58.462872+00:00
-- url     : https://prove2.me/submissions/cfa70f2b-8273-42df-8b0e-fdf8d8e6607c

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct ContDiff Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBox
variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
namespace GlobalTheory.CompanionTheory.ThetaBox
theorem _root_.solution {κ κ' : Type} [Fintype κ] [Fintype κ'] (f : SchwartzMap (κ → A) ℂ)
    (g : SchwartzMap (κ' → A) ℂ) :
    ∃ h : SchwartzMap (κ ⊕ κ' → A) ℂ, ∀ x, h x = f (x ∘ Sum.inl) * g (x ∘ Sum.inr) := by
  let P : (κ ⊕ κ' → A) →L[ℝ] (κ → A) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inl j)
  let Q : (κ ⊕ κ' → A) →L[ℝ] (κ' → A) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j)
  have hPQ : ∀ x, ‖x‖ ≤ max ‖P x‖ ‖Q x‖ := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
    rcases i with j | j
    · exact (norm_le_pi_norm (P x) j).trans (le_max_left _ _)
    · exact (norm_le_pi_norm (Q x) j).trans (le_max_right _ _)
  exact ⟨schwartzBox f g P Q hPQ, fun x => rfl⟩
end GlobalTheory.CompanionTheory.ThetaBox
