-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.window_subset_union_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:27.463946+00:00
-- url     : https://prove2.me/submissions/5363c28f-7f8e-4eb6-8fc5-2ad2823811c8

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_d8.hex_fc.Thm_Formalism_G0_TopsConditionalProbabilityWindows_prob_exists_le_sum
import Theorems.hex_12.hex_8c.Thm_Formalism_G0_TopsConditionalProbabilityWindows_prob_subset_eq_pow_card
import Theorems.hex_d3.hex_03.Thm_Formalism_G0_TopsConditionalProbabilityWindows_window_card
import Theorems.hex_be.hex_f9.Thm_Formalism_G0_TopsConditionalProbabilityWindows_window_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0 Formalism.G0.TopsChoiceProbabilityLemmas Formalism.G0.TopsConditionalProbabilityWindows
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (n : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (L₂ k i₀ : ℕ) (hn : 1 ≤ n) (I : Finset ℕ) :
    P ((range n).erase i₀) δ
        (fun t => ∃ i ∈ I, ∃ S ∈ powersetCard k ((window n i L₂).erase i₀), S ⊆ t) ≤
      I.card * (L₂.choose k : ℝ) * δ ^ k := by
  classical
  calc _ ≤ ∑ i ∈ I, P ((range n).erase i₀) δ
          (fun t => ∃ S ∈ powersetCard k ((window n i L₂).erase i₀), S ⊆ t) :=
        prob_exists_le_sum h0 h1 I (fun i t => ∃ S ∈ powersetCard k ((window n i L₂).erase i₀), S ⊆ t)
    _ ≤ ∑ i ∈ I, ∑ S ∈ powersetCard k ((window n i L₂).erase i₀), P ((range n).erase i₀) δ (fun t => S ⊆ t) :=
        sum_le_sum fun i _ => prob_exists_le_sum h0 h1 (powersetCard k ((window n i L₂).erase i₀)) (fun S t => S ⊆ t)
    _ = ∑ i ∈ I, ∑ S ∈ powersetCard k ((window n i L₂).erase i₀), δ ^ S.card := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro S hS
        apply prob_subset_eq_pow_card
        exact (mem_powersetCard.1 hS).1.trans (erase_subset_erase i₀ (window_subset n i L₂ hn))
    _ = ∑ i ∈ I, (((window n i L₂).erase i₀).card.choose k : ℝ) * δ ^ k := by
        apply sum_congr rfl
        intro i _
        rw [sum_congr rfl (fun S hS => by rw [(mem_powersetCard.1 hS).2]), sum_const,
          card_powersetCard, nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, (L₂.choose k : ℝ) * δ ^ k := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
        exact_mod_cast Nat.choose_le_choose k (card_erase_le.trans (window_card n i L₂))
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
end Formalism.MainNotions.G.TopChoiceBounds
