-- Prove2me | solution 1 for GlobalTheory.T.hermPairSections_good_shiftSecondBundleNormPair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:22:22.417077+00:00
-- url     : https://prove2.me/submissions/baae2a3f-9eb5-4b95-a259-512107a20eb0

import Mathlib
import Definitions.hex_f8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairSectionsGoodShiftSecondBundleNormPair
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_78.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairSectionsGoodShiftSecondBundleNormPairStatement
import Theorems.hex_ad.hex_68.Thm_GlobalTheory_HSNef_good_shiftA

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
theorem solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D → ∀ (P : Pair p) (b : ℕ) (s t : X.functionField) (u : ℝ), 0 ≤ u → P.Good D b s t → (shiftA P u).Good D b s t := by
  first | exact @GlobalTheory.HSNef.good_shiftA | exact GlobalTheory.HSNef.good_shiftA | (intros; apply GlobalTheory.HSNef.good_shiftA <;> assumption)
