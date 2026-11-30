-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcFlag_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:46:02.148071+00:00
-- url     : https://prove2.me/submissions/263b6053-915c-4beb-8cd9-aaec41cdb278

import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
import Definitions.hex_bb.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeB
import Theorems.hex_e2.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcFlag_stable
import Theorems.hex_f4.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcFlag_gen
import Theorems.hex_d1.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_genSub_le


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
variable (T : Fin n → Fin n → Module.End ℂ U) (g : Fin n → U) (r : Fin n → ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {k l : ℕ} (h : k ≤ l) : vcFlag T g r l ≤ vcFlag T g r k :=
  vc_genSub_le T _ _ (Submodule.span_le.mpr (by
    rintro _ ⟨t, ht, rfl⟩
    exact vcFlag_gen T g r (le_trans h ht))) (vcFlag_stable T g r k)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
