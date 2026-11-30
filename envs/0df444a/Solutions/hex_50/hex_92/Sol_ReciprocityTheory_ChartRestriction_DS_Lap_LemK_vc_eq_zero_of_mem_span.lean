-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vc_eq_zero_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:19:59.887503+00:00
-- url     : https://prove2.me/submissions/552f6dcc-93e2-4f8e-adaa-67420d62a62e

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_f4.hex_7f.Def_Lemmata_SmulListSum_SmulListSum
import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
import Theorems.hex_4c.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcGood_smul
import Theorems.hex_1b.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_exists_list
import Theorems.hex_bb.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_eq_zero_of_list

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
theorem _root_.solution (T : Fin n → Fin n → Module.End ℂ U) (P : (Fin n → ℝ) → Prop)
    {μ : Fin n → ℝ} (hμ : ¬ P μ) {x : U} (hx : ∀ a, T a a x = ((μ a : ℝ) : ℂ) • x)
    (hxs : x ∈ Submodule.span ℂ (vcGood T P)) : x = 0 := by
  obtain ⟨l, hl, e⟩ := vc_exists_list (fun w hw c => vcGood_smul T P hw c) hxs
  exact vc_eq_zero_of_list T P hμ l.length l rfl hl x hx e
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
