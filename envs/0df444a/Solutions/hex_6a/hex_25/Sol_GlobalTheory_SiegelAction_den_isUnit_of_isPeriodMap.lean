-- Prove2me | solution 1 for GlobalTheory.SiegelAction.den_isUnit_of_isPeriodMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:02.272006+00:00
-- url     : https://prove2.me/submissions/ff23acef-d08e-46a0-9295-a0c3e0916435

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.SiegelAction
namespace GlobalTheory.SiegelAction
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B (fun b => moeb γ (τ b)) → ∀ b ∈ B, IsUnit (den γ (τ b)) := by
  intro E _ _ g B τ γ hP b hb
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact isUnit_of_subsingleton _
  by_contra h
  have hdet : ¬ IsUnit (den γ (τ b)).det := fun hd => h ((Matrix.isUnit_iff_isUnit_det _).2 hd)
  have hinv : (den γ (τ b))⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hdet
  have hS : GlobalTheory.IsSiegel (moeb γ (τ b)) := hP.2.2 b hb
  have h0 : moeb γ (τ b) = 0 := by simp [moeb, hinv]
  rw [h0] at hS
  have hpd := hS.2
  let i : Fin g := ⟨0, hg⟩
  have hx : (Finsupp.single i (1 : ℝ)) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have := hpd.2 hx
  simp at this
end GlobalTheory.SiegelAction
