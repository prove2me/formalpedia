-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.Test.torusModel_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:17:49.231254+00:00
-- url     : https://prove2.me/submissions/49ff44d0-ee47-481c-b55b-c48e1edd5012

import Mathlib
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_84.hex_ae.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieMultIffExistsFrame
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e8.hex_87.Thm_GlobalTheory_Diag_epsVec_comp_diagMap
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.Test
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {R : Type} [CommRing R] {O : Type} [CommRing O]
variable {G : Over S} [GrpObj G] {x : Sp R ⟶ S} {V : Type} [AddCommGroup V] [Module R V]
namespace GlobalTheory.CompanionTheory.Ar.Fl.Test
theorem _root_.solution (x : Sp R ⟶ S) :
    (torusModel x O).IsActOf (GlobalTheory.Diag.diagAct S O O).act (regAct O R) :=
  fun _ c => (GlobalTheory.Diag.epsVec_comp_diagMap c _).symm
end GlobalTheory.CompanionTheory.Ar.Fl.Test
