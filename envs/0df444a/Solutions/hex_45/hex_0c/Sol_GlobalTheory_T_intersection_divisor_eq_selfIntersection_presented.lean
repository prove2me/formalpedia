-- Prove2me | solution 1 for GlobalTheory.T.intersection_divisor_eq_selfIntersection_presented
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:40.360818+00:00
-- url     : https://prove2.me/submissions/fef003ef-a5be-4bf3-8394-8b54dd26c1a7

import Mathlib
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionDivisorEqSelfIntersectionPresented
import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionDivisorEqSelfIntersectionPresentedStatement
import Theorems.hex_64.hex_76.Thm_GlobalTheory_ChernDegree_inter_const_eq_topSelf_of_presents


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
theorem _root_.solution : ∀ (Y : Var ℂ) (Δ : Y.Dv) (L : LB Y.X) (r : L.ι → Y.Fnˣ), L.IsLB → Presents Δ L r → Y.inter (fun _ => Δ) = topSelfIntersection ℂ L Y.dim := by
  first | exact @GlobalTheory.ChernDegree.inter_const_eq_topSelf_of_presents | exact GlobalTheory.ChernDegree.inter_const_eq_topSelf_of_presents | (intros; apply GlobalTheory.ChernDegree.inter_const_eq_topSelf_of_presents <;> assumption)
end _root_.GlobalTheory.T
