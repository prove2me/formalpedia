-- Prove2me | solution 1 for CompanionTheory.RgDs.Hilb.hilbert_square_integrable_of_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:56:34.980464+00:00
-- url     : https://prove2.me/submissions/cb2749bc-2cfc-466a-8457-477a9704e310

import Definitions.hex_d6.hex_bc.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_StepSqInt
import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
import Definitions.hex_0b.hex_cf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSquareIntegrableOfSignature
import Theorems.hex_42.hex_f6.Thm_CompanionTheory_RgDs_Hilb_hq_sqInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.RgDs.Hilb
theorem _root_.solution : StepSig → StepSqInt := by
  intro hS n ε lam T Ψ hP hst hF hirr
  obtain ⟨hcoe, hrep, -⟩ := hS n ε lam T Ψ hP hst
  exact hq_sqInt hP hcoe hrep hF hirr
end CompanionTheory.RgDs.Hilb
