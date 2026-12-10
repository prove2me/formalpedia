-- Prove2me | solution 1 for GlobalTheory.MBLow.TranslBound.norm_psi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:48:06.153452+00:00
-- url     : https://prove2.me/submissions/b6fd8934-344b-40e6-8403-617879f47ffc

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_23.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrVal
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_45.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GsScalJFK
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyTermTranslateBoundFunctionalEquation
import Theorems.hex_12.hex_87.Thm_GlobalTheory_MBLow_TranslBound_gs_const
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_MBLow_TranslBound_toStk_vF
import Theorems.hex_da.hex_9f.Thm_GlobalTheory_MBLow_TranslBound_norm_hasVal
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_b3.hex_ff.Thm_GlobalTheory_AmpleSpan_gs_const
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_04.hex_ee.Thm_GlobalTheory_Ex_FamVal_toStk_vF
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_8f.hex_08.Thm_GlobalTheory_Ex_GtValues_toStk_vF
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_Ex_IntVal_norm_vF
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_cf.hex_bc.Thm_GlobalTheory_Ex_UnitNorm_norm_vF
import Theorems.hex_52.hex_c1.Thm_GlobalTheory_FitMatch_toStk_vF
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5f.hex_b9.Thm_GlobalTheory_IntegralJets_gs_const
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_e7.hex_c6.Thm_GlobalTheory_ThetaInValues_toStk_vF
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_a8.hex_0e.Thm_GlobalTheory_ValuesTorsion_norm_vF
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_56.hex_f2.Thm_P2M_GlobalTheory_ZH_TwSec___eq_b4188f5c84f4
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_exists_val_genHasVal
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_H1_LocalResidues_gs_const
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.TranslBound
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing GlobalTheory.FormalValue
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {C : Type} [NormedField C] [Algebra (FractionRing V) C]
namespace GlobalTheory.MBLow.TranslBound
theorem _root_.solution {D : DegPre V} {N : NumD C} {ν : NumOf D C N} {S : ValuationSubring C}
    (hC : ∀ r : V, ‖toF V C r‖ ≤ 1) (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1) (hI : ν.Integral S) (g : V →+* S)
    (hg : spMap S.subtype ≫ spMap g = (TF (R := V) C).hom) {Q : D.X → ℤ} (hQ : IsQ D ϖ Q) (χ : N.X) :
    ‖(N.ψ χ : C)‖ = ‖toF V C ϖ‖ ^ Q (ν.eX χ) := by
  have hrig : ‖vF (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig (TF (R := V) C).hom ν.J‖ = 1 :=
    IntVal.norm_vF hS hI _ _ (spMap g) hg fun _ =>
      (congrArg ((TF (R := V) C).hom ≫ ·) (Over.w η[D.P.A])).trans (Category.comp_id _)
  obtain ⟨e, c, -, hc, hv⟩ := exists_val_genHasVal (hQ (ν.eX χ))
  have z : Sp C := cpt C
  have E : vF (D.psi (ν.eX χ)) (jFK (R := V) C) ν.J =
      algebraMap (FractionRing V) C c * vF e (jFK (R := V) C ≫ jK V) ν.J := by
    apply (toStkA z).injective
    rw [map_mul, toStk_vF ν.good, toStk_vF ν.good, ← gs_const]
    exact hv _ _ z ν.J fun ψ => ν.good ψ (Set.mem_univ z)
  have he : ‖vF e (jFK (R := V) C ≫ jK V) ν.J‖ = 1 :=
    IntVal.norm_vF hS hI _ _ (spMap g) hg fun _ =>
      (congrArg ((TF (R := V) C).hom ≫ ·) (Over.w (D.c (ν.eX χ)))).trans (Category.comp_id _)
  rw [ν.ψ_eq, norm_mul, hrig, E, norm_mul, he, norm_hasVal hC hc, _root_.mul_one, _root_.mul_one]
end GlobalTheory.MBLow.TranslBound
