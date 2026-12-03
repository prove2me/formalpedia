-- Prove2me | solution 1 for GlobalTheory.TorusAlg.isTangent_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:27:44.328631+00:00
-- url     : https://prove2.me/submissions/5e1a7fe1-edee-4df5-b2a6-8fbe92e6510c

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Theorems.hex_7f.hex_6b.Thm_GlobalTheory_TorusAlg_unit_hom_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.TorusAlg
open ReciprocityTheory.PTheta
open Out Out.Inh
namespace GlobalTheory.TorusAlg
theorem _root_.solution (v : epsR ℂ ⟶ (zeroPolAV (Sp ℂ)).A) : IsTangent v := by
  have h1 : v.left = (epsR ℂ).hom := unit_hom_left v
  have h2 : η[(zeroPolAV (Sp ℂ)).A].left = 𝟙 (Sp ℂ) := unit_hom_left (X := 𝟙_ _) _
  rw [IsTangent, h1, h2]
  change spMap _ ≫ spMap _ = _
  rw [← Spec.map_comp]
  refine Eq.trans ?_ (Spec.map_id (CommRingCat.of ℂ))
  congr 1
end GlobalTheory.TorusAlg
