-- Prove2me | solution 1 for CompanionTheory.RgDs.Hilb.hilbert_stable_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:46:26.756385+00:00
-- url     : https://prove2.me/submissions/bec851e0-3e0e-4944-bb5c-68df7360e987

import Definitions.hex_d6.hex_bc.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_StepSqInt
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_e1.hex_10.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertStableHolds
import Theorems.hex_2d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_w_ne_zero
import Theorems.hex_f5.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_closure_genSub_stable
import Theorems.hex_4e.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_casimir
import Theorems.hex_9a.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_isKIrrHW
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.RgDs.Hilb
theorem _root_.solution : StepStable := by
  intro n ε lam T Ψ hP
  have hv₀ : T.w ≠ 0 := HW.KType.w_ne_zero T
  have hσ := rreg_isURepOn ε
  have hV := datumV_isKIrrHW hP hv₀
  exact closure_genSub_stable hσ (isDerivedOn_smE hσ) hV.1 hV.2.1 (datumV_casimir hP T.w)
end CompanionTheory.RgDs.Hilb
