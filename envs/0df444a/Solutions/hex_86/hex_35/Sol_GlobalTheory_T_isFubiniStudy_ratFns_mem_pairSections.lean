-- Prove2me | solution 1 for GlobalTheory.T.isFubiniStudy_ratFns_mem_pairSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:07.92925+00:00
-- url     : https://prove2.me/submissions/595b0a4f-8684-4ca1-8425-d8bd2a99d74c

import Mathlib
import Definitions.hex_60.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFubiniStudyRatFnsMemPairSections
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_f9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFubiniStudyRatFnsMemPairSectionsStatement
import Theorems.hex_77.hex_6c.Thm_GlobalTheory_HSNef_isFS_mem_pair
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k), ∀ (M : HermLB p) (J : Type) [Fintype J] (f : J → X.functionField) (w : J → ℝ), IsFS M f w → ∃ P : Pair p, P.L = M ∧ ∀ j, f j ∈ P.H 1 0 := by
  first | exact @GlobalTheory.HSNef.isFS_mem_pair | exact GlobalTheory.HSNef.isFS_mem_pair | (intros; apply GlobalTheory.HSNef.isFS_mem_pair <;> assumption)
end _root_.GlobalTheory.T
