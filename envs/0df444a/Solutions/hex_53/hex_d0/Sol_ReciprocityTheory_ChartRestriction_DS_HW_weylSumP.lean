-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.weylSumP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:17.16851+00:00
-- url     : https://prove2.me/submissions/88466286-a287-4893-91c9-229ee62be3a5

import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_8c.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylRatio
import Definitions.hex_73.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_BlockSum
import Definitions.hex_5a.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylVanish
import Definitions.hex_23.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylSum
import Theorems.hex_a3.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_HW_weylSum_inj
import Theorems.hex_f5.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_weylSum_pIdx
import Theorems.hex_4d.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_weylSum_card_pIdx
import Theorems.hex_09.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_HW_blockSum_minus
import Theorems.hex_07.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_HW_blockSum_plus
import Theorems.hex_11.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_HW_weylK_add_single_sub_single
import Theorems.hex_52.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_weylK_p_vanish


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution : WeylSumPStatement := by
  intro n ε β Λ hint hΛ
  refine ⟨?_, fun p hp => weylK_p_vanish ε β Λ hint hΛ p hp⟩
  have hr : ∀ p : pIdx ε β, weylK ε (Λ + pWt ε β p) = weylK ε Λ *
      ((∏ b ∈ univ.filter (fun b => b ≠ p.1.1 ∧ ε b = ε p.1.1),
        ((Λ + rhoC ε) p.1.1 - (Λ + rhoC ε) b + 1) / ((Λ + rhoC ε) p.1.1 - (Λ + rhoC ε) b)) *
      (∏ b ∈ univ.filter (fun b => b ≠ p.1.2 ∧ ε b = ε p.1.2),
        ((Λ + rhoC ε) p.1.2 - (Λ + rhoC ε) b - 1) / ((Λ + rhoC ε) p.1.2 - (Λ + rhoC ε) b))) := by
    intro p
    have hij : ε p.1.1 ≠ ε p.1.2 := by rw [p.2.1, p.2.2]; cases β <;> decide
    rw [← mul_assoc]
    exact weylK_add_single_sub_single ε Λ hΛ p.1.1 p.1.2 hij
  rw [Finset.sum_congr rfl fun p _ => hr p, ← Finset.mul_sum, weylSum_pIdx ε β
    (fun i => ∏ b ∈ univ.filter (fun b => b ≠ i ∧ ε b = ε i),
      ((Λ + rhoC ε) i - (Λ + rhoC ε) b + 1) / ((Λ + rhoC ε) i - (Λ + rhoC ε) b))
    (fun j => ∏ b ∈ univ.filter (fun b => b ≠ j ∧ ε b = ε j),
      ((Λ + rhoC ε) j - (Λ + rhoC ε) b - 1) / ((Λ + rhoC ε) j - (Λ + rhoC ε) b)),
    blockSum_plus ε β _ (weylSum_inj hΛ β), blockSum_minus ε (!β) _ (weylSum_inj hΛ (!β)),
    weylSum_card_pIdx]
  ring
end ReciprocityTheory.ChartRestriction.DS.HW
