-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.TorsValue.integral_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T02:06:12.845487+00:00
-- url     : https://prove2.me/submissions/39d1d3f8-1e45-4943-9203-5b8d7cf5f729

import Mathlib
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtens
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermsSeparationAlgebraicallyClosed
import Theorems.hex_b4.hex_4d.Thm_GlobalTheory_Poinc_Sep_TorsValue_cH_gen
import Theorems.hex_33.hex_ca.Thm_GlobalTheory_Poinc_Sep_TorsValue_exists_integral_frame
import Theorems.hex_7c.hex_4c.Thm_GlobalTheory_Poinc_Sep_TorsValue_exists_integral_value
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_cf.hex_26.Thm_Formalism_L2_NCov_exists_pt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CubeFib_CubeSer_isUnit
import Theorems.hex_f3.hex_76.Thm_GlobalTheory_Ex_FamVal_exists_pt
import Theorems.hex_99.hex_2c.Thm_GlobalTheory_Ex_GtValues_exists_pt
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_GeneratorLaw_exists_pt
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_c8.hex_42.Thm_GlobalTheory_HolGen_exists_pt
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_af.hex_69.Thm_GlobalTheory_PeriodBalance_cst_eq
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_b4.hex_e3.Thm_GlobalTheory_PrimSec_cst_eq
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_36.hex_30.Thm_GlobalTheory_SS_StrictLaw_exists_pt
import Theorems.hex_a0.hex_db.Thm_GlobalTheory_SaturatedSections_cst_eq
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_74.hex_7d.Thm_GlobalTheory_SectionKernel_cst_eq
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_TorRef_exists_pt
import Theorems.hex_cd.hex_11.Thm_GlobalTheory_TorusNil_exists_pt
import Theorems.hex_0d.hex_f5.Thm_GlobalTheory_UT_CoefBasic_cstH_inj
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_39.hex_6e.Thm_GlobalTheory_UT_CoefBasic_exists_pt
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_ed.hex_ca.Thm_GlobalTheory_ZH_CrdIso_exists_pt
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b2.hex_58.Thm_GlobalTheory_ZH_PowSec_exists_pt
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_83.hex_16.Thm_GlobalTheory_ZH_SecCoord_exists_pt
import Theorems.hex_01.hex_0e.Thm_GlobalTheory_ZH_TestMap_exists_pt
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_00.hex_9f.Thm_P2M_GlobalTheory_FamSpan_exists_good__4ec0b6819754
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_93.hex_f0.Thm_P2M_GlobalTheory_RigidLinearisation_exists_good__42b2c5dc4024
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_23.hex_11.Thm_P2M_GlobalTheory_UT_CoefBasic_exists_good__0c0484e460d1
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.TorsValue
open GlobalTheory.UT GlobalTheory.UT.SymFrame GlobalTheory.FieldBaseChange GlobalTheory.TorRef
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}
namespace GlobalTheory.Poinc.Sep.TorsValue
theorem _root_.solution [IsLocalRing V] [IsNoetherianRing V] [IsIntegrallyClosed V] {N : ℕ} (hN : 1 ≤ N)
    (θ : SecOver D.P.A.hom (LB.LinComb D.P.L (D.famφB 0) (DegPre.famε 1)))
    (hθ : ∀ th : Fam D (FractionRing V) 1, ∃ l : FractionRing V,
      famProj D (FractionRing V) 1 0 th = l • ThetaOne.termF D (FractionRing V) 1 0 θ)
    {X C : Type} [AddCommGroup X] (e : X ≃+ D.X) (Tm : X → C → V) (hT : IsThetaTerms D N e Tm) :
    ∃ (b : C → (𝟙_ (Over (Sp V)) ⟶ D.P.A)) (a₁ : V),
      (∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ Sp V) (p : Over.mk x ⟶ D.P.A), p ^ N = 1 →
        ∃ c, p = toUnit _ ≫ b c) ∧
      ∀ c, ∃ (t : LB.Gen (LB.LinComb D.P.L ![(η[D.P.A]).left, (b c).left] (DegPre.lineε 1))) (u : V),
        (∀ κ : LB.Gen (kapLB D (𝟙 D.P.A ^ N) (N ^ 2) 1), Normd κ → ∀ (T : Over (Spec (CommRingCat.of V))) (z : T.left) (J),
          Good D.P.L z J → (cH (toUnit T).left z u * (val t (toUnit T).left z J).val) ^ (N ^ 2) *
            (val κ (toUnit T ≫ b c).left z J).val = 1) ∧
        ∀ (T : Over (Spec (CommRingCat.of V))) (z : T.left) (J), Good D.P.L z J →
          sval θ (toUnit T ≫ b c).left z J * (cH (toUnit T).left z u * (val t (toUnit T).left z J).val) =
            cH (toUnit T).left z (Tm 0 c * a₁) * (rigV D T.hom z J).val := by
  obtain ⟨th, g, b, w, h₁, h₂, h₃, h₄, h₅, c₁, h₆⟩ := hT
  obtain ⟨l, hl⟩ := hθ th
  choose t u ht hu hκ using fun c => exists_integral_frame hN (g c) (b c) (h₁ c) (h₂ c) (w c) (h₄ c)
  choose a ha using fun c => exists_integral_value θ (b c) (t c) (ht c)
  have gen : ∀ c, algebraMap V (FractionRing V) (Tm 0 c) = l * algebraMap V (FractionRing V) (u c * a c) := fun c => by
    obtain ⟨y⟩ := CoefBasic.exists_pt (R := V) (F := FractionRing V)
    obtain ⟨I, hI⟩ := CoefBasic.exists_good' D.P.isLB y
    have e₀ := h₅ 0 c
    rw [map_zero] at e₀
    have e₁ := e₀ y I hI
    have e₂ : sval (th.s 0) (lift (𝟙 (TF (R := V) (FractionRing V))) (g c).b).left y I =
        CoefBasic.cstH y l * sval θ (toUnit _ ≫ b c).left y I := by
      refine (congrArg (fun s : FamTerm D (FractionRing V) 1 0 => sval s _ y I) hl).trans
        ((sval_smul' hI _ l _).trans (congrArg₂ (· * ·) ?_ ((sval_pullOver _ _ θ _ hI).trans ?_)))
      · rw [famBase, ← Over.comp_left, lift_fst]
        exact CoefBasic.cst_eq y l
      · rw [← Over.comp_left, lift_snd, h₁]
    have e₃ := ha c _ y I hI
    rw [e₂, val_corr hI (g c).s_zero, val_one, Units.val_one, _root_.mul_one, hu c y I hI, pow_one, CoefBasic.cst_eq,
      CoefBasic.cst_eq] at e₁
    rw [cH_gen] at e₃
    apply CoefBasic.cstH_inj y
    apply (rigV D (TF (R := V) (FractionRing V)).hom y I).isUnit.mul_right_cancel
    rw [e₁, map_mul, map_mul, map_mul]
    linear_combination (CoefBasic.cstH y l * CoefBasic.cstH y (algebraMap V (FractionRing V) (u c))) * e₃
  refine ⟨b, u c₁ * a c₁, h₃, fun c => ⟨t c, u c, hκ c, fun T z J hJ => ?_⟩⟩
  have r : Tm 0 c * (u c₁ * a c₁) = u c * a c := IsFractionRing.injective V (FractionRing V) (by
    have g₁ := gen c₁
    rw [h₆, map_one] at g₁
    rw [map_mul, gen c]
    linear_combination (- algebraMap V (FractionRing V) (u c * a c)) * g₁)
  rw [r, map_mul]
  linear_combination (cH (toUnit T).left z (u c)) * ha c T z J hJ
end GlobalTheory.Poinc.Sep.TorsValue
