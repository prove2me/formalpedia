-- Prove2me | solution 1 for GlobalTheory.AlphaPair.NonDeg.of_perf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:39.769571+00:00
-- url     : https://prove2.me/submissions/058e30e2-12b0-463a-87b2-73d5521b6e12

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushHomBijective
import Definitions.hex_72.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationTriplesCompleteDVRTorsion
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_88.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueFrameSer
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_f9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOneStatement
import Definitions.hex_aa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqOneOfTangentVectorEqOneStatement
import Definitions.hex_11.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootTorusPointNilpotentAugmentedExtStatement
import Definitions.hex_6e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPHomomorphismCubicalWeilTrivialRationalTorsStatement
import Definitions.hex_77.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubicalWeilTrivialOfLocalArtinianPointsStatement
import Definitions.hex_58.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIsTorusExtensionOnPointsModIdealStatement
import Definitions.hex_c6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AbelianPartProjectionRespectsOrthogonalityStatement
import Definitions.hex_4c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtensionSplitSpecialFibrePointStatement
import Definitions.hex_ab.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsTorusExtensionPointsPullbackFieldPointStatement
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralFramedPointModelPolarisedGenericFibreStatement
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFormalChartPointNilpotentCoordinatesStatement
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalChartPointsOverFieldPointStatement
import Definitions.hex_2a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FramePartialLawsNilpotentCoordinatesStatement
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirectionStatement
import Definitions.hex_8a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsAlgClosedResidueFieldValuedFieldStatement
import Definitions.hex_3c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsRingHomValuationRingOfEmbOKStatement
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DegenerateDirectionOfNotNondegenerateStatement
import Definitions.hex_f8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionNondegenerateModMaximalIdealIntegralC
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_AlphaPair_eps_pow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_46.hex_03.Thm_GlobalTheory_AlphaPair_IsAlpha_pow_eq_one
import Theorems.hex_72.hex_7c.Thm_GlobalTheory_AlphaPair_cubWeil_mul_right
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_AlphaPair_hom_comp
import Theorems.hex_5c.hex_dd.Thm_GlobalTheory_AlphaPair_hom_id
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_4b.hex_0b.Thm_GlobalTheory_T_alphaP_homomorphism_cubicalWeil_trivial_rational_torsion
import Theorems.hex_c7.hex_ee.Thm_GlobalTheory_T_cubicalWeil_trivial_of_localArtinian_points
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_32.hex_95.Thm_GlobalTheory_UU_CubWeil_pow_eq_one
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_27.hex_16.Thm_GlobalTheory_ZV_TorsBasis_pow_eq_one
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair
variable {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {S S' : Scheme.{0}} {s : Sp Ω ⟶ S} {s' : Sp Ω ⟶ S'}
  {G : Over S} [GrpObj G] {B : Over S'} [GrpObj B] {X : Type} [AddCommGroup X] {τ : PtHom s s' G B} {io : TorHom s G X}
variable [IsCommMonObj G] [IsCommMonObj B] {L : RigLB G} {c : CubicalStr G L} {M : RigLB B} {c' : CubicalStr B M}
namespace GlobalTheory.AlphaPair
namespace NonDeg
theorem _root_.solution [IsAlgClosed Ω] (hf : IsFinite ((𝟙 G) ^ p : G ⟶ G).left) (hP : Perf p G c) :
    NonDeg p s G c := by
  intro g hg ho
  have hp := (Fact.out : p.Prime).ne_zero
  have : Module.Finite Ω (DualNumber Ω) := inferInstanceAs (Module.Finite Ω (Ω × Ω))
  refine hP _ _ (hg.pow_eq_one hp eps_pow) (GlobalTheory.T.cubicalWeil_trivial_of_localArtinian_points Ω S s G L c p hf (DualNumber Ω) _ (hg.pow_eq_one hp eps_pow)
    fun A _ _ π hπ f y hy => ?_)
  have he : f DualNumber.eps ^ 2 = 0 := by rw [← map_pow, pow_two, DualNumber.eps_mul_eps, map_zero]
  have hx : (homAt s π ≫ y) ^ p = 1 := by rw [← MonObj.comp_pow, hy, MonObj.comp_one]
  have k₁ := GlobalTheory.T.alphaP_homomorphism_cubicalWeil_trivial_rational_torsion Ω p S s G L c g hg _ hx A _ (pow_p_of_sq he)
  have k₂ := ho A π hπ _ he (y * (homAt s (Algebra.ofId Ω A) ≫ homAt s π ≫ y)⁻¹)
    (by rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc (homAt s π), hom_comp,
      Subsingleton.elim (π.comp (Algebra.ofId Ω A)) (AlgHom.id Ω Ω), hom_id, Category.id_comp, mul_inv_cancel])
    (by rw [mul_pow, inv_pow, hy, k₁.2.1, inv_one, _root_.mul_one])
  have k := cubWeil_mul_right k₂ k₁
  rwa [inv_mul_cancel_right, hg.1 _ A f _ eps_pow] at k
end NonDeg
end GlobalTheory.AlphaPair
