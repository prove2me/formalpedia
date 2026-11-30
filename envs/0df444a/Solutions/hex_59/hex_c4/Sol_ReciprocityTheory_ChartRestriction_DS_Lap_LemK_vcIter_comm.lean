-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcIter_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:46:15.628561+00:00
-- url     : https://prove2.me/submissions/d55931d1-6556-48c5-9b54-a87d01ea74fe

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_f4.hex_7f.Def_Lemmata_SmulListSum_SmulListSum
import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA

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
variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (A : Module.End ℂ U) (θ : ℕ → ℂ) (k0 : ℕ) {X : Module.End ℂ U} (hX : Commute A X) :
    ∀ i, Commute (vcIter A θ k0 i) X
  | 0 => Commute.one_left X
  | i + 1 => ((hX.sub_left ((Commute.one_left X).smul_left _)).mul_left (solution A θ k0 hX i))
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
