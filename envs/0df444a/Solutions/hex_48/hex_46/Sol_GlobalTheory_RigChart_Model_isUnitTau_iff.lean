-- Prove2me | solution 1 for GlobalTheory.RigChart.Model.isUnitTau_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:36:07.935605+00:00
-- url     : https://prove2.me/submissions/bddf9f75-0f58-4e73-b390-290739dd1733

import Mathlib
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_51.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PsiWeightZeroLinearCombination
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsConstAlongConeZero
import Theorems.hex_6d.hex_6b.Thm_GlobalTheory_RigChart_Model_val_const
import Theorems.hex_75.hex_aa.Thm_GlobalTheory_RigChart_Model_pullTop_id
import Theorems.hex_04.hex_bf.Thm_GlobalTheory_RigChart_Model_good_triv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_4d.hex_97.Thm_GlobalTheory_CommutatorPairing_val_const
import Theorems.hex_33.hex_12.Thm_GlobalTheory_Cris_SqExt_val_const
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_90.hex_b9.Thm_GlobalTheory_Ex_Specialise_unitOn_bijective
import Theorems.hex_ae.hex_a3.Thm_GlobalTheory_ExtendLineBundle_unit_ext
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_33.hex_cd.Thm_GlobalTheory_FlagMod_FlagCover_val_mul
import Theorems.hex_75.hex_56.Thm_GlobalTheory_FormTorsion_unitOn_inj
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_06.hex_62.Thm_GlobalTheory_HeckePoint_unitOn_bijective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a3.hex_0e.Thm_GlobalTheory_JetSer_FBOf_val_const
import Theorems.hex_8b.hex_5c.Thm_GlobalTheory_LinDescent_FunctionsAreInvariants_unit_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_bb.hex_2c.Thm_GlobalTheory_SiegelOfPolarised_unitOn_inj
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_7e.hex_b1.Thm_GlobalTheory_ToricData_pullTop_unitOn
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_9b.hex_0f.Thm_GlobalTheory_TorsRootParam_unitOn_inj
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_TorsionZero_val_const
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_e5.hex_83.Thm_GlobalTheory_UT_TorusWeight_val_const
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_38.hex_6c.Thm_GlobalTheory_WeilMul_val_const
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_8c.hex_9c.Thm_ReciprocityTheory_AnForm_R_val_const
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_a5.hex_a3.Thm_ReciprocityTheory_L2DbarEstimates_I_polar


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
open GlobalTheory.Toroidal GlobalTheory.ToricData
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigChart GlobalTheory.RigChart.Model
variable {R : Type} [CommRing R] [IsDomain R] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (q : X → (FractionRing R)ˣ) {m : ℕ} (t : Fin m → R) (gam : Fin m → LinearMap.BilinForm ℤ X)
namespace GlobalTheory.RigChart.Model
theorem _root_.solution (y z : X) (τ₀) :
    IsUnitTau (toricPre R X q) t gam y z τ₀ ↔ ∃ u : Rˣ, IsConst τ₀ (unitOn u) ∧
      (polar q y z : FractionRing R) = (∏ i, algebraMap R (FractionRing R) (t i) ^ gam i y z) * algebraMap R _ u := by
  have key : ∀ (u : Rˣ) (e : (FractionRing R)ˣ), IsConst τ₀ (unitOn u) → ∀ z J,
      gm (𝟙 (TK R).left) z ⊤ (unitOn e) * val τ₀ (toUnit (TK R)).left z J =
      gm (𝟙 (TK R).left) z ⊤ (unitOn (e * Units.map (algebraMap R (FractionRing R)).toMonoidHom u)) := by
    intro u e hu z J
    rw [unitOn_mul, map_mul, ← pullTop_unitOn]
    exact congrArg _ (val_const hu _ z J)
  have key2 : ∀ x J, val ((toricPre R X q).tau y z) (𝟙 _) x J = gm (𝟙 (TK R).left) x ⊤ (unitOn (polar q y z)) := by
    intro x J
    exact (val_const (tau_isConst q y z) _ x J).trans (congrArg _ (pullTop_id _))
  constructor
  · rintro ⟨-, e, he, h⟩
    obtain ⟨a, ha⟩ := exists_isConst τ₀
    obtain ⟨u, rfl⟩ := unitOn_bijective.2 a
    refine ⟨u, ha, ?_⟩
    have : unitOn (polar q y z) = unitOn (e * Units.map (algebraMap R (FractionRing R)).toMonoidHom u) :=
      unit_ext fun x _ => (key2 x _).symm.trans ((h x _ (good_triv x)).trans (key u e ha x _))
    rw [unitOn_inj.1 this, Units.val_mul, he]
    rfl
  · rintro ⟨u, hu, hq⟩
    refine ⟨?_, polar q y z * (Units.map (algebraMap R (FractionRing R)).toMonoidHom u)⁻¹, ?_, fun x J _ => ?_⟩
    · rw [gen_eq_of_isConst hu (cg_isConst _ _ _)]; exact cg_isGen _ _ _
    · rw [Units.val_mul, hq, _root_.mul_assoc]
      have : algebraMap R (FractionRing R) u * ((Units.map (algebraMap R (FractionRing R)).toMonoidHom u)⁻¹ : (FractionRing R)ˣ) = 1 :=
        (Units.map (algebraMap R (FractionRing R)).toMonoidHom u).mul_inv
      rw [this, _root_.mul_one]
      rfl
    · rw [key u _ hu, key2, inv_mul_cancel_right]
end GlobalTheory.RigChart.Model
