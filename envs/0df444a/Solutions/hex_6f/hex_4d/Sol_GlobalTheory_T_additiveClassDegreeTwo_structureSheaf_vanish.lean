-- Prove2me | solution 1 for GlobalTheory.T.additiveClassDegreeTwo_structureSheaf_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:54:51.039483+00:00
-- url     : https://prove2.me/submissions/b99a18cd-84c1-4745-a60c-723d3b744bb6

import Mathlib
import Definitions.hex_16.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveClassDegreeTwoStructureSheafVanish
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveClassDegreeTwoStructureSheafVanishStatement
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup
import Theorems.hex_ca.hex_f7.Thm_GlobalTheory_Obs_primitiveStructureSheafDegTwoVanish_of_cup_iso
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → (Module.Finite R (HO1 A.hom) ∧ Module.Projective R (HO1 A.hom) ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk (HO1 A.hom) p = g) ∧ ∃ e : ⋀[R]^2 (HO1 A.hom) ≃ₗ[R] GlobalTheory.CatCoh.H2 (OAff A.hom), ∀ a b, e (exteriorPower.ιMulti R 2 ![a, b]) = GlobalTheory.CatCoh.cup (OAff A.hom) a b) → PrimitiveStructureSheafDegTwoVanish := by
  first | exact @GlobalTheory.Obs.primitiveStructureSheafDegTwoVanish_of_cup_iso | exact GlobalTheory.Obs.primitiveStructureSheafDegTwoVanish_of_cup_iso | (intros; apply GlobalTheory.Obs.primitiveStructureSheafDegTwoVanish_of_cup_iso <;> assumption)
end _root_.GlobalTheory.T
