-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:17:26.30923+00:00
-- url     : https://prove2.me/submissions/fa6250d2-5f98-4548-82e3-8f8611862be8

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
import Theorems.hex_05.hex_26.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_gX_fst
import Theorems.hex_5a.hex_e1.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_gX_inj
import Theorems.hex_4f.hex_cc.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_gX_surj
import Theorems.hex_e7.hex_aa.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_sec_id
import Theorems.hex_2f.hex_b5.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_leafCechRec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace WeightedBlowupChartPointUnits.Cb
theorem _root_.solution :
    LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWEqvR → LateralTheory.CohomologicalPurity.Thom.LeafGeo → LateralTheory.CohomologicalPurity.LeafBd → LateralTheory.CohomologicalPurity.Thom.LeafExcSp → LateralTheory.CohomologicalPurity.LeafExc → LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWTors := by
  intro _ hG _ _ _ d R _ I hI
  obtain ⟨ψ, hψ, he⟩ := leafCechRec (WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.Xs d R) _ _ (yoneda.map (gmU d R I))
    (WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.rX I hI) (WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX I hI) (WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_fst I hI)
    (WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_inj (hG.1 d R) I hI) (WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_surj I hI)
  refine ⟨@asIso _ _ _ _ ψ hψ, fun g hg => ?_⟩
  change g ≫ ψ ≫ (Arrow.mk (yoneda.map (gmU d R I))).augmentedCechNerve.hom = 𝟙 _
  rw [he]
  exact WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.sec_id I hI g hg
end WeightedBlowupChartPointUnits.Cb
