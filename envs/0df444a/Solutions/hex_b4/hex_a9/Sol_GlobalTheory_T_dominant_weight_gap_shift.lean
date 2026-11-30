-- Prove2me | solution 1 for GlobalTheory.T.dominant_weight_gap_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:32:13.218313+00:00
-- url     : https://prove2.me/submissions/8e9b04fc-0dae-4836-ac01-5da9bb403059

import Mathlib
import Definitions.hex_aa.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShift
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Theorems.hex_e3.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_WtShift_sub_small_dominant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (nu : Wt Ψ N) (c₀ : ℝ), 1 ≤ j → j < N → 0 < c₀ → ∃ θ₀ > (0 : ℝ), θ₀ ≤ 1 ∧ ∀ (lam : Wt Ψ N) (θ : ℝ), ‖lam‖ ≤ 1 → 0 < θ → θ ≤ θ₀ → (∀ τ, θ ≤ gap j lam τ) → CompactGapsGE j c₀ lam → Dominant (lam - θ ^ 2 • nu) ∧ ‖lam - θ ^ 2 • nu‖ ≤ 2 ∧ ∀ τ, θ / 2 ≤ gap j (lam - θ ^ 2 • nu) τ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.WtShift.sub_small_dominant | exact GlobalTheory.CompanionTheory.Ar.WtShift.sub_small_dominant | (intros; apply GlobalTheory.CompanionTheory.Ar.WtShift.sub_small_dominant <;> assumption)
end _root_.GlobalTheory.T
