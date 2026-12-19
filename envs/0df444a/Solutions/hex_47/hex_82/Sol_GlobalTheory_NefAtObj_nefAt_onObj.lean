-- Prove2me | solution 1 for GlobalTheory.NefAtObj.nefAt_onObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T07:42:49.962101+00:00
-- url     : https://prove2.me/submissions/7fada980-11ff-49ee-b652-3dc4e1c9a2a9

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_f2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbIsModel
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedModelDominantCurveRestrictionStatement
import Definitions.hex_9d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefInducedBundleRestrictionToCurvesStatement
import Definitions.hex_e3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOnObjects
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_eb.hex_0c.Thm_GlobalTheory_ApproxModel_mb_isModel
import Theorems.hex_27.hex_62.Thm_GlobalTheory_ArInt_nefFib_of_primeField
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_7a.hex_de.Thm_GlobalTheory_T_induced_model_dominant_curve_restriction
import Theorems.hex_c7.hex_a8.Thm_GlobalTheory_T_nef_induced_bundle_restriction_to_curves
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.TrueGeo
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.NefAtObj
namespace GlobalTheory.NefAtObj
theorem _root_.solution : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → OnObj fun _ _ A _ _ _ => NefAt A := by
  intro hX hP hH D O hc hf A T H h B hB u s hu hs hdom hnef hsemi c
  obtain ⟨M, L, k, cf, hI⟩ := GlobalTheory.ApproxModel.mb_isModel hP hH D O hc A T H h B hB u s hu hs hdom hsemi c
  refine ⟨M, L, k, cf, hI, ?_⟩
  refine GlobalTheory.ArInt.nefFib_of_primeField _ _ _ L fun Z i _ _ q _ _ hZ => ?_
  by_cases hq : q ∈ FlagAr.setB O.Y B
  · exact GlobalTheory.T.induced_model_dominant_curve_restriction hP hH D O hc hf A T H h B hB u s hu hs hdom c M L k cf hI Z i q hq hZ
  · exact GlobalTheory.T.nef_induced_bundle_restriction_to_curves hX hP hH D O hc A T H h B hB u s hu hs hdom hnef c M L k cf hI Z i q hq hZ
end GlobalTheory.NefAtObj
