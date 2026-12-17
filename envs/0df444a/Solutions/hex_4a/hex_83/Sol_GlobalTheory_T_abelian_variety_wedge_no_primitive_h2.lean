-- Prove2me | solution 1 for GlobalTheory.T.abelian_variety_wedge_no_primitive_h2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:19.513644+00:00
-- url     : https://prove2.me/submissions/7653320d-d00e-44a6-85b4-8d5ebb8317b9

import Mathlib
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyWedgeNoPrimitiveH2
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_24.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyWedgeNoPrimitiveH2Statement
import Theorems.hex_5a.hex_2a.Thm_GlobalTheory_AbCoh_wedgeO_noPrimO2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Sp K)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → GlobalTheory.AbCoh.WedgeO (OAff A.hom) ∧ GlobalTheory.AbCoh.NoPrimitiveStructureSheafH2 A := by
  first | exact @GlobalTheory.AbCoh.wedgeO_noPrimO2 | exact GlobalTheory.AbCoh.wedgeO_noPrimO2 | (intros; apply GlobalTheory.AbCoh.wedgeO_noPrimO2 <;> assumption)
end _root_.GlobalTheory.T
