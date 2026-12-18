-- Prove2me | solution 1 for GlobalTheory.ChernDegree.chernDegreeComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:39:45.131963+00:00
-- url     : https://prove2.me/submissions/dd24be1a-3c5f-4af9-bfe0-6a29169fb2ca

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_9f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassEqSelfIntersectionLineBundleStatement
import Definitions.hex_e8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralOneEqMongeAmpereIntegralStatement
import Definitions.hex_7d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionDivisorEqSelfIntersectionPresentedStatement
import Definitions.hex_d4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeEqIntegralTopChernFormComplex
import Theorems.hex_eb.hex_58.Thm_GlobalTheory_T_chernIntegral_one_eq_mongeAmpereIntegral
import Theorems.hex_bd.hex_21.Thm_GlobalTheory_T_chernMass_eq_selfIntersection_lineBundle
import Theorems.hex_45.hex_0c.Thm_GlobalTheory_T_intersection_divisor_eq_selfIntersection_presented


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChernDegree
namespace GlobalTheory.ChernDegree
theorem _root_.solution : GlobalTheory.Published.ChernDegreeComplex := fun Y Δ L r hr φ hφ =>
  ⟨(GlobalTheory.T.chernIntegral_one_eq_mongeAmpereIntegral Y L φ hφ).1, by
    rw [GlobalTheory.T.chernMass_eq_selfIntersection_lineBundle Y L φ hφ, GlobalTheory.T.intersection_divisor_eq_selfIntersection_presented Y Δ L r φ.isLB hr]⟩
end GlobalTheory.ChernDegree
