-- Prove2me | solution 1 for GlobalTheory.T.etale_of_formallyUnramified_standardSmooth_same_relDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:48:47.79397+00:00
-- url     : https://prove2.me/submissions/9e5171ba-da5b-4870-bfaf-bb69b65a354f

import Mathlib
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFormallyUnramifiedStandardSmoothSameRelDi
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFormallyUnramifiedStandardSmoothSameRelDiStatement
import Theorems.hex_d5.hex_7a.Thm_GlobalTheory_etale_of_formallyUnramified_of_relDim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (g : ℕ), Algebra.IsStandardSmoothOfRelativeDimension g A B → Algebra.IsStandardSmoothOfRelativeDimension g A C → Algebra.FormallyUnramified B C → Algebra.Etale B C := by
  first | exact @GlobalTheory.etale_of_formallyUnramified_of_relDim | exact GlobalTheory.etale_of_formallyUnramified_of_relDim | (intros; apply GlobalTheory.etale_of_formallyUnramified_of_relDim <;> assumption)
end _root_.GlobalTheory.T
