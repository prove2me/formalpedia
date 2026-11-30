-- Prove2me | solution 1 for GlobalTheory.tsum_prod_geom_zpow_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:13:43.556745+00:00
-- url     : https://prove2.me/submissions/2f820e39-8f86-4d4b-892f-8a75559ba0b5

import Mathlib
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndex
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_summable_norm_and_tsum_prod_fintype
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_geom_zpow_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
namespace GlobalTheory
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] (a : ι → ℤ) (r : ι → ℂ), (∀ i, r i ≠ 0) → (∀ i, ‖r i‖ < 1) →
    Summable (fun k : ι → ℤ => ‖if (∀ i, a i ≤ k i) then ∏ i, r i ^ k i else 0‖) ∧
    ∑' k : ι → ℤ, (if (∀ i, a i ≤ k i) then ∏ i, r i ^ k i else 0) = ∏ i, r i ^ a i * (1 - r i)⁻¹ := by
  intro ι _ a r hr0 hr
  classical
  have hg := fun i => geom_zpow_ge (a i) (r i) (hr0 i) (hr i)
  obtain ⟨h1, h2⟩ := summable_norm_and_tsum_prod_fintype ι ℤ
    (fun i k => if a i ≤ k then r i ^ k else 0) fun i => (hg i).1
  have hprod : ∀ k : ι → ℤ, (∏ i, (if a i ≤ k i then r i ^ k i else 0)) =
      if (∀ i, a i ≤ k i) then ∏ i, r i ^ k i else 0 := by
    intro k
    split_ifs with h
    · exact Finset.prod_congr rfl fun i _ => if_pos (h i)
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_le.2 hi))
  refine ⟨by simpa only [hprod] using h1, ?_⟩
  simp only [hprod] at h2
  rw [h2]
  exact Finset.prod_congr rfl fun i _ => (hg i).2.tsum_eq
end GlobalTheory
