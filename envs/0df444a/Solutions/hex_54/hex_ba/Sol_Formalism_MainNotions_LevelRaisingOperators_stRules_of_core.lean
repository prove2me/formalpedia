-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.stRules_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:47:01.72931+00:00
-- url     : https://prove2.me/submissions/66b574a5-7670-4d51-9759-c74a8d8eea98

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_4d.hex_4b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_neg
import Theorems.hex_ca.hex_6b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_of_good
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_ad.hex_3a.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_eq
import Theorems.hex_55.hex_21.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_const
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_10.hex_15.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_Dr
import Theorems.hex_ab.hex_d0.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_Drb
import Theorems.hex_9c.hex_a2.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_Dri
import Theorems.hex_16.hex_1a.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_Drbi
import Theorems.hex_ae.hex_e1.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_GG
import Theorems.hex_55.hex_13.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_GGi
import Theorems.hex_dd.hex_e1.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_multiplier_coordinate
import Theorems.hex_88.hex_c9.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_zi
import Theorems.hex_3b.hex_b3.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_zb
import Theorems.hex_94.hex_7e.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_zbi
import Theorems.hex_ff.hex_e0.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_Ahat
import Theorems.hex_4f.hex_a4.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_AhatV
import Theorems.hex_4b.hex_69.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_level_raising_represented
import Theorems.hex_73.hex_8f.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_R0V
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_4d.hex_c9.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_neg
import Theorems.hex_be.hex_c3.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_comm_fe
import Theorems.hex_73.hex_95.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_mul_Gs
import Theorems.hex_89.hex_7d.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_fns_fn
import Theorems.hex_ef.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_ruleG
import Theorems.hex_1f.hex_0d.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_nab_fe
import Theorems.hex_ef.hex_97.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_nabs_fe
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_e8.hex_aa.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_neg
import Theorems.hex_c1.hex_53.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_mulE
import Theorems.hex_64.hex_57.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_Ahat
import Theorems.hex_1b.hex_bb.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_AhatV
import Theorems.hex_7e.hex_db.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_coefficient_function_level_raising
import Theorems.hex_d7.hex_69.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_R0V
import Theorems.hex_ba.hex_65.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_AH_of
import Theorems.hex_75.hex_3a.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_HO_of
import Theorems.hex_9f.hex_81.Thm_Formalism_MainNotions_LevelRaisingOperators_RulesHyp_opEq
import Theorems.hex_71.hex_f2.Thm_Formalism_FourierDecayAlt_P_intertwinerConjugation
import Theorems.hex_48.hex_ab.Thm_Formalism_FourierDecayAlt_P_inverseCommutators
import Theorems.hex_ba.hex_bd.Thm_Formalism_FourierDecayAlt_P_shiftConjugation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Base E} {r : ℕ}
open Formalism.FourierDecayAlt.R
namespace Formalism.MainNotions.LevelRaisingOperators
theorem _root_.solution (C : Ctx B r) (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E)
    (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) (H : RulesHyp C h SS) :
    Formalism.MainNotions.S.UnitaryLevelOperators.stRules C h SS := by
  let S := H.setup
  have rA : ∀ Y, Rep S.U (Ahat (E := E) r Y) (S.lev.Ahat Y) := S.rep_Ahat
  have rR : ∀ Y, Rep S.U (R0 r B.T B.T' h Y) (S.lev.R0 Y) := S.level_raising_represented
  have rAv : ∀ Y, Rep S.U (AhatV (E := E) r Y) (S.lev.Ahatv Y) := S.rep_AhatV
  have rRv : ∀ Y, Rep S.U (weightedMirrorLevelOperator r B.T B.T' (C.fstar h) Y) (S.lev.R0v Y) := S.rep_R0V
  have rG : ∀ s : ℂ, Rep S.U (mulF (E := E) (fun x => Gfn B.T B.T' x ^ s)) (S.Gs s) :=
    fun s => (S.mul_Gs s).rep (fun _ _ => rfl)
  have mD : IsMul S.lev.D (Dr1 (r := r)) := S.mul_Dr.mul S.multiplier_coordinate
  have mDi : IsMul S.lev.Di (fun x => (zOf x)⁻¹ * (Dr x)⁻¹) := S.mul_zi.mul S.mul_Dri
  have mDb : IsMul S.lev.Db (fun x => star (Dr x) * star (zOf x)) := S.mul_Drb.mul S.mul_zb
  have mDbi : IsMul S.lev.Dbi (fun x => (star (zOf x))⁻¹ * (star (Dr x))⁻¹) := S.mul_zbi.mul S.mul_Drbi
  have mG : IsMul S.lev.G (fun x => Dr x * star (Dr x) * GG B.T B.T' x) := (S.mul_Dr.mul S.mul_Drb).mul S.mul_GG
  have rD : Rep S.U (mulF (E := E) (Dr1 (r := r))) S.lev.D := mD.rep (fun _ _ => rfl)
  have rDi : Rep S.U (mulF (E := E) (fun x => (Dr1 (r := r) x)⁻¹)) S.lev.Di :=
    mDi.rep (fun x _ => by simp only [Dr1]; rw [mul_inv_rev])
  have rDb : Rep S.U (mulF (E := E) (fun x => star (Dr1 (r := r) x))) S.lev.Db :=
    mDb.rep (fun x _ => by simp only [Dr1, star_mul'])
  have rDbi : Rep S.U (mulF (E := E) (fun x => (star (Dr1 (r := r) x))⁻¹)) S.lev.Dbi :=
    mDbi.rep (fun x _ => by simp only [Dr1, star_mul']; rw [mul_inv_rev])
  have rzi : Rep S.U (mulF (E := E) (fun x => (zOf (r := r) x)⁻¹)) S.lev.ζi := S.mul_zi.rep (fun _ _ => rfl)
  have rzbi : Rep S.U (mulF (E := E) (fun x => (star (zOf (r := r) x))⁻¹)) S.lev.ζbi :=
    S.mul_zbi.rep (fun _ _ => rfl)
  unfold Formalism.MainNotions.S.UnitaryLevelOperators.stRules
  intro A R Av Rv Gp Dm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro s Y
    obtain ⟨g1, g2, g3, g4⟩ := S.ruleG s Y
    exact ⟨H.opEq ((rG (-s)).comp ((rA Y).comp (rG s))) (rA (Y + s)) ((mul_assoc _ _ _).symm.trans g1),
      H.opEq ((rG (-s)).comp ((rR Y).comp (rG s))) (rR (Y + s)) ((mul_assoc _ _ _).symm.trans g2),
      H.opEq ((rG (-s)).comp ((rAv Y).comp (rG s))) (rAv (Y - s)) ((mul_assoc _ _ _).symm.trans g3),
      H.opEq ((rG (-s)).comp ((rRv Y).comp (rG s))) (rRv (Y - s)) ((mul_assoc _ _ _).symm.trans g4)⟩
  ·
    intro Y
    obtain ⟨d1, d2, d3, d4, -, -⟩ := Formalism.FourierDecayAlt.P.shiftConjugation S.Rg r S.lev Y
    refine ⟨H.opEq (rDi.comp ((rA Y).comp rD)) (rA (Y + 1)) ((mul_assoc _ _ _).symm.trans d1),
      H.opEq (rDi.comp ((rR Y).comp rD)) ((rR (Y + 1)).add
        ((((IsMul.const S.lev.TT).mul (S.mul_Drb.mul mDi)).rep (fun x _ => ?_)).comp (rA (Y + 1))))
        ((mul_assoc _ _ _).symm.trans (d2.trans (by simp only [mul_assoc]))),
      H.opEq (rDbi.comp ((rAv Y).comp rDb)) (rAv (Y - 1)) ((mul_assoc _ _ _).symm.trans d3),
      H.opEq (rDbi.comp ((rRv Y).comp rDb)) ((rRv (Y - 1)).sub
        ((((IsMul.const S.lev.TT).mul (S.mul_Dr.mul mDbi)).rep (fun x _ => ?_)).comp (rAv (Y - 1))))
        ((mul_assoc _ _ _).symm.trans (d4.trans (by simp only [mul_assoc])))⟩
    · show ((B.T * B.T' : ℝ) : ℂ) * star (Dr x) / Dr1 x = ((B.T * B.T' : ℝ) : ℂ) * (star (Dr x) * ((zOf x)⁻¹ * (Dr x)⁻¹))
      simp only [Dr1]; rw [div_eq_mul_inv, mul_inv_rev, mul_assoc]
    · show ((B.T * B.T' : ℝ) : ℂ) * Dr x / star (Dr1 x) = ((B.T * B.T' : ℝ) : ℂ) * (Dr x * ((star (zOf x))⁻¹ * (star (Dr x))⁻¹))
      simp only [Dr1, star_mul']; rw [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  ·
    intro f hf Y
    have hA := S.AH_of hf
    exact ⟨fun φ hφ x hx => ((S.cf_Ahat hA Y).comm φ (H.cls_sm φ hφ) x hx).symm,
      fun φ hφ x hx => ((S.coefficient_function_level_raising hA Y).comm φ (H.cls_sm φ hφ) x hx).symm⟩
  ·
    intro f hf Y
    have hA := S.HO_of hf
    exact ⟨fun φ hφ x hx => ((S.cf_AhatV hA Y).comm φ (H.cls_sm φ hφ) x hx).symm,
      fun φ hφ x hx => ((S.cf_R0V hA Y).comm φ (H.cls_sm φ hφ) x hx).symm⟩
  ·
    intro l Y Sn Sa
    have fnsS : ∀ {e : (Fin (r + 1) → ℂ) → E →L[ℂ] E}, ContDiffOn ℝ ∞ e C.Dom →
        ∀ x ∈ S.lev.fns, x * fe S.U e = fe S.U e * x := by
      intro e he x hx
      obtain ⟨f, hf, rfl⟩ := S.fns_fn hx
      exact fn_fe_comm hf he
    have n1 := S.nab_fe (H.SS_sm l) (S.mul_zb.mul S.mul_GGi).neg (H.nab_SS l)
    have n2 := S.nabs_fe (H.SS_sm l) (S.multiplier_coordinate.mul S.mul_GGi).neg (H.nabs_SS l)
    have n3 := S.nab_fe (H.SSs_sm l) (S.mul_zb.mul S.mul_GGi) (H.nab_SSs l)
    have n4 := S.nabs_fe (H.SSs_sm l) (S.multiplier_coordinate.mul S.mul_GGi) (H.nabs_SSs l)
    rw [neg_mul, ← sub_eq_add_neg] at n1 n2
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := Formalism.FourierDecayAlt.P.intertwinerConjugation S.Rg r S.lev
      (fe S.U (SS l)) (fe S.U (C.fstar (SS l)))
      (fnsS (H.SS_sm l)) (fun a => (S.euler_commute_mul_of_fderiv_eq_zero (H.SS_sm l) (H.SS_c l) a).eq) (fun a => (S.Pb_fe (H.SS_sm l) (H.SS_c l) a).eq)
      n1 n2
      (fnsS (H.SSs_sm l)) (fun a => (S.euler_commute_mul_of_fderiv_eq_zero (H.SSs_sm l) (H.SSs_c l) a).eq)
      (fun a => (S.Pb_fe (H.SSs_sm l) (H.SSs_c l) a).eq) n3 n4 Y
    have rSn : Rep S.U (SSnat (E := E) (SS l)) (S.lev.Drb * S.lev.Dri * fe S.U (SS l)) :=
      ((S.mul_Drb.mul S.mul_Dri).rep (fun x _ => div_eq_mul_inv _ _)).comp (Rep.of_good (good_mulE (H.SS_sm l)))
    have rSa : Rep S.U (mulF (E := E) (fun x => Dr x / star (Dr x)) ∘ mulE (C.fstar (SS l)))
        (fe S.U (C.fstar (SS l)) * (S.lev.Dr * S.lev.Drbi)) :=
      (((S.mul_Dr.mul S.mul_Drbi).rep (fun x _ => div_eq_mul_inv _ _)).comp
        (Rep.of_good (good_mulE (H.SSs_sm l)))).cast ((S.mul_Dr.mul S.mul_Drbi).comm_fe (H.SSs_sm l))
    exact ⟨⟨H.opEq ((rA Y).comp rSn) (rSn.comp (rA (Y - 1))) s1, H.opEq ((rR Y).comp rSn) (rSn.comp (rR (Y - 1))) s2,
        H.opEq ((rAv Y).comp rSn) (rSn.comp (rAv (Y - 1))) s3, H.opEq ((rRv Y).comp rSn) (rSn.comp (rRv (Y - 1))) s4⟩,
      ⟨H.opEq ((rA Y).comp rSa) (rSa.comp (rA (Y + 1))) s5, H.opEq ((rR Y).comp rSa) (rSa.comp (rR (Y + 1))) s6,
        H.opEq ((rAv Y).comp rSa) (rSa.comp (rAv (Y + 1))) s7, H.opEq ((rRv Y).comp rSa) (rSa.comp (rRv (Y + 1))) s8⟩⟩
  ·
    intro Y zi zbi
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := Formalism.FourierDecayAlt.P.inverseCommutators S.Rg r S.lev Y
    refine ⟨H.opEq (rzbi.comp (rA Y)) ((rA Y).comp rzbi) i1, H.opEq (rzbi.comp (rR Y)) ((rR Y).comp rzbi) i2,
      H.opEq (rzbi.comp (rAv Y)) ((rAv Y).comp rzbi) i3,
      H.opEq (((rRv Y).comp rzbi).sub (rzbi.comp (rRv Y)))
        ((((mG.mul mDbi).mul mDbi).rep (fun x _ => ?_)).comp (rAv Y)).neg i4,
      H.opEq (rzi.comp (rA Y)) ((rA Y).comp rzi) i5, H.opEq (rzi.comp (rAv Y)) ((rAv Y).comp rzi) i6,
      H.opEq (rzi.comp (rRv Y)) ((rRv Y).comp rzi) i7,
      H.opEq (((rR Y).comp rzi).sub (rzi.comp (rR Y)))
        ((((mG.mul mDi).mul mDi).rep (fun x _ => ?_)).comp (rA Y)) i8⟩
    · simp only [Gfn, Dr1, star_mul']
      rw [← Complex.mul_conj, div_eq_mul_inv, pow_two, mul_inv_rev, mul_inv_rev]
      simp only [Complex.star_def]; ring
    · simp only [Gfn, Dr1]
      rw [← Complex.mul_conj, div_eq_mul_inv, pow_two, mul_inv_rev, mul_inv_rev]
      simp only [Complex.star_def]; ring
end Formalism.MainNotions.LevelRaisingOperators
