-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_irreducible_highest_weight_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:05:02.88141+00:00
-- url     : https://prove2.me/submissions/f001c7e5-d7e4-4565-bf95-800b86510357

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_7a.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerOrth
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
import Theorems.hex_c8.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_isKHWVec_starProjection
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_orthogonal_kStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {ε : Fin n → Bool}
  {A : Fin n → Fin n → Module.End ℂ X}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (hU : IsKUnitary ε A) {ν : Fin n → ℝ} :
    ∀ (d : ℕ) (T : Submodule ℂ X), Module.finrank ℂ T = d → FiniteDimensional ℂ T →
      IsKStableSub ε A T → ∀ w ∈ T, w ≠ 0 → IsKHWVec ε A ν w →
      ∃ W : Submodule ℂ X, W ≤ T ∧ IsKIrrHW ε A ν W := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro T hd hfd hT w hwT hw0 hw
  by_cases hirr : ∀ S' : Submodule ℂ X, S' ≤ T → IsKStableSub ε A S' → S' = ⊥ ∨ S' = T
  · exact ⟨T, le_rfl, hfd, hT, hirr, w, hwT, hw0, hw⟩
  push Not at hirr
  obtain ⟨S', hS'T, hS', hS'0, hS'ne⟩ := hirr
  have hlt : S' < T := lt_of_le_of_ne hS'T hS'ne
  have hfdS : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hS'T
  have : CompleteSpace S' := FiniteDimensional.complete ℂ S'
  have hw1 : IsKHWVec ε A ν (S'.starProjection w) := isKHWVec_starProjection hU hS' hw
  by_cases h1 : S'.starProjection w = 0
  · set T2 : Submodule ℂ X := T ⊓ S'ᗮ
    have hT2 : IsKStableSub ε A T2 := fun a b he v hv =>
      ⟨hT a b he v hv.1, orthogonal_kStable hU hS' a b he v hv.2⟩
    have hwT2 : w ∈ T2 := by
      refine ⟨hwT, ?_⟩
      have := Submodule.sub_starProjection_mem_orthogonal (K := S') w
      rwa [h1, sub_zero] at this
    have hlt2 : T2 < T := by
      refine lt_of_le_of_ne inf_le_left (fun heq => ?_)
      obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS'0
      have hsT2 : s ∈ T2 := heq ▸ hS'T hs
      have h0 : inner ℂ s s = (0 : ℂ) := Submodule.inner_right_of_mem_orthogonal hs hsT2.2
      exact hs0 (inner_self_eq_zero.1 h0)
    have hfd2 : FiniteDimensional ℂ T2 := Submodule.finiteDimensional_of_le inf_le_left
    obtain ⟨W, hW, hWi⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt2) T2 rfl hfd2 hT2 w hwT2 hw0 hw
    exact ⟨W, hW.trans inf_le_left, hWi⟩
  · obtain ⟨W, hW, hWi⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) S' rfl hfdS hS'
      _ (S'.starProjection_apply_mem w) h1 hw1
    exact ⟨W, hW.trans hS'T, hWi⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
