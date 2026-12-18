-- Prove2me | solution 1 for GlobalTheory.T.primitive_h1_structure_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:08:19.42337+00:00
-- url     : https://prove2.me/submissions/111072e1-5b1d-4a0f-87a5-f19932fae24a

import Mathlib
import Definitions.hex_1c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveH1StructureAbelian
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_28.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveH1StructureAbelianStatement
import Theorems.hex_9a.hex_5c.Thm_GlobalTheory_AbCoh_primO1_of_isAbelianScheme


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → StructureSheafH1Primitive A := by
  first | exact @GlobalTheory.AbCoh.primO1_of_isAbelianScheme | exact GlobalTheory.AbCoh.primO1_of_isAbelianScheme | (intros; apply GlobalTheory.AbCoh.primO1_of_isAbelianScheme <;> assumption)
end _root_.GlobalTheory.T
