-- Prove2me | solution 1 for GlobalTheory.T.chernIntegral_top_independent_of_smooth_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:10.11986+00:00
-- url     : https://prove2.me/submissions/0838034b-bd30-4788-b7f5-ea6f172d8cd5

import Mathlib
import Definitions.hex_8a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralTopIndependentOfSmoothWeight
import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_39.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralTopIndependentOfSmoothWeightStatement
import Theorems.hex_96.hex_2c.Thm_GlobalTheory_ChernMass_chernInt_one_eq
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y : Var ℂ) (L : LB Y.X) (φ ψ : Weight Y.str (RingHom.id ℂ) L), φ.IsCInf → ψ.IsCInf → Weight.chernInt φ Y.dim Set.univ (fun _ => 1) = Weight.chernInt ψ Y.dim Set.univ (fun _ => 1) := by
  first | exact @GlobalTheory.ChernMass.chernInt_one_eq | exact GlobalTheory.ChernMass.chernInt_one_eq | (intros; apply GlobalTheory.ChernMass.chernInt_one_eq <;> assumption)
end _root_.GlobalTheory.T
