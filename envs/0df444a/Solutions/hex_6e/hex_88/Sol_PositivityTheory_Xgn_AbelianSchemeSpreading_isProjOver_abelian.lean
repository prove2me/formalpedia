-- Prove2me | solution 1 for PositivityTheory.Xgn.AbelianSchemeSpreading.isProjOver_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:23:28.944597+00:00
-- url     : https://prove2.me/submissions/166bf6ea-d7ef-4d19-b080-194cf0a50b9f

import Mathlib
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRelAmpleOfIsProjBy
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSpreadsOutFromGenericFibreProper
import Definitions.hex_1a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianSchemeAway
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OActSpreadFromDenseFibresAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_b4.hex_ab.Def_Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_ExistsSabExtension
import Definitions.hex_ef.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AbelianSchemeSpreadsOverLocalization
import Theorems.hex_f1.hex_24.Thm_PositivityTheory_Xgn_AbelianSchemeSpreading_exists_ample_of_finite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_f2.hex_47.Thm_GlobalTheory_ProjFinite_exists_finite_isProjBy
import Theorems.hex_46.hex_c7.Thm_GlobalTheory_ProjSpace_isProjBy_iff_isProjOver
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_b1.hex_ac.Thm_GlobalTheory_exists_isAmpleLB_of_isProjOver
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.AbelianSchemeSpreading
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.FlatNorm TopologicalSpace GlobalTheory.LB GlobalTheory.LBGerm
namespace PositivityTheory.Xgn.AbelianSchemeSpreading
theorem _root_.solution (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] (hA : IsAbelianScheme A) :
    IsProjOver A.hom := by
  obtain ⟨L, _, _, _, h⟩ := GlobalTheory.ProjFinite.exists_finite_isProjBy K A hA
  obtain ⟨M, hM⟩ := exists_isAmpleLB_of_isProjOver ((ProjSpace.isProjBy_iff_isProjOver _).1 h)
  have := hA.proper
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : Nonempty (Sp L) := inferInstanceAs (Nonempty (PrimeSpectrum L))
  have h₁ : Flat (spMap (algebraMap K L)) := inferInstance
  have h₂ : Surjective (spMap (algebraMap K L)) := inferInstance
  have h₃ : IsFinite (spMap (algebraMap K L)) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  obtain ⟨N, hN⟩ := exists_ample_of_finite (pullback.fst A.hom (spMap (algebraMap K L))) hM
  exact hN.isProjOver A.hom
end PositivityTheory.Xgn.AbelianSchemeSpreading
