-- Prove2me | solution 1 for GlobalTheory.Ex.OneGen.pl_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:41:42.790733+00:00
-- url     : https://prove2.me/submissions/4d87c7c7-1c3d-41c7-89d8-d685a3e76c31

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_70.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExtendedArcUAdicUniformisationOfArcData
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniversalSectionBasisPolarisedFibreStatement
import Definitions.hex_4a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNzOfPolAtStatement
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyUniformisationTraitInAbelianLocusStatement
import Definitions.hex_20.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeneratingSectionFiniteExtNormalDomainIsBasisStatement
import Definitions.hex_42.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalAdjoinAlgebraicStatement
import Definitions.hex_37.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationOverFiniteDvrExtensionStatement
import Definitions.hex_78.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtensStatement
import Definitions.hex_59.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsAtUniformisedTraitStatement
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraits
import Theorems.hex_59.hex_11.Thm_GlobalTheory_Ex_OneGen_sp_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_13.Thm_GlobalTheory_VVRank_pullM_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.ThetaPtMove GlobalTheory.ConstFam
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.OneGen
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : LB G.left}
variable {K K' K'' : Type} [CommRing K] [CommRing K'] [CommRing K''] {x : Sp K ⟶ S} {x' : Sp K' ⟶ S} {x'' : Sp K'' ⟶ S}
namespace GlobalTheory.Ex.OneGen
theorem _root_.solution (hL : L.IsLB) (i : K →+* K') (j : K' →+* K'') (k : K →+* K'') (e : j.comp i = k) (h : spMap i ≫ x = x')
    (h' : spMap j ≫ x' = x'') (h'' : spMap k ≫ x = x'') (s : SecM G L ((1 : ℕ) : ℤ) (Over.mk x)) :
    pl j h' (pl i h s) = pl k h'' s := by
  subst e
  refine (VVRank.pullM_comp G hL _ _ _ s).trans (congrArg (fun q => VVRank.pullM G L _ q s) ?_)
  exact Over.OverMorphism.ext (sp_comp i j).symm
end GlobalTheory.Ex.OneGen
