-- Prove2me | solution 1 for GlobalTheory.T.twist_ample_globally_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:52:52.054045+00:00
-- url     : https://prove2.me/submissions/a778690d-08f5-4070-be57-6b69883bbc96

import Mathlib
import Definitions.hex_c8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAmpleGloballyGenerated
import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_cb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAmpleGloballyGeneratedStatement
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_71.hex_79.Thm_GlobalTheory_ProjVar_exists_generating_secs_tens_lbPow_O1
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens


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
theorem _root_.solution : ∀ (Y : Var ℂ) (L : LB Y.X), L.IsLB → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ (n : ℕ) (u : Fin n → (CechPic.tens L (lbPow ((ProjSpace.O1 ℂ Y.N).pull Y.ι) m)).Sec), ⨆ i, nonzeroLocus (u i) = ⊤ := by
  first | exact @GlobalTheory.ProjVar.exists_generating_secs_tens_lbPow_O1 | exact GlobalTheory.ProjVar.exists_generating_secs_tens_lbPow_O1 | (intros; apply GlobalTheory.ProjVar.exists_generating_secs_tens_lbPow_O1 <;> assumption)
end _root_.GlobalTheory.T
