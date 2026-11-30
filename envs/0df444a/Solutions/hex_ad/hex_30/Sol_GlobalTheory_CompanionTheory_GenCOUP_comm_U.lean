-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.comm_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:17:58.589237+00:00
-- url     : https://prove2.me/submissions/c9a5df5b-1291-417a-9eda-4052d2699f55

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_9b.hex_d1.Thm_GlobalTheory_CompanionTheory_GenCOUP_quad_ann
import Theorems.hex_59.hex_db.Thm_GlobalTheory_CompanionTheory_GenCOUP_lift_comm_ann
import Theorems.hex_5c.hex_16.Thm_GlobalTheory_CompanionTheory_GenCOUP_lift_mul
import Theorems.hex_b9.hex_2e.Thm_GlobalTheory_CompanionTheory_GenCOUP_lift_sub
import Theorems.hex_8d.hex_2e.Thm_GlobalTheory_CompanionTheory_GenCOUP_lift_comm_AU
import Theorems.hex_bf.hex_ed.Thm_GlobalTheory_CompanionTheory_GenCOUP_lift_comm_TU
import Theorems.hex_a2.hex_be.Thm_GlobalTheory_CompanionTheory_GenCOUP_AU_comm_TU
import Theorems.hex_43.hex_f6.Thm_GlobalTheory_CompanionTheory_GenCOUP_gl_ad
import Theorems.hex_fa.hex_76.Thm_GlobalTheory_CompanionTheory_GenCOUP_cU_uI
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_73.hex_34.Thm_CompanionTheory_D_LK_Car_ann_ann
import Theorems.hex_57.hex_5c.Thm_CompanionTheory_D_LK_Car_ann_cre
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_25.hex_69.Thm_Formalism_FourierDecayAlt_Q_VMonicMonicShiftEvaluation_term
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_d0.Thm_GlobalTheory_CompanionTheory_ChainCAR_ann_ann
import Theorems.hex_10.hex_eb.Thm_GlobalTheory_CompanionTheory_ChainCAR_ann_cre
import Theorems.hex_27.hex_2d.Thm_GlobalTheory_CompanionTheory_DSICKoszul_lift_mul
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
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
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) {p q : Fin n} (hpq : lev p = lev q)
    {E : Fin n → Fin n → Module.End ℂ V} (hE : GlRel E) :
    Commute ((lift n (E p q) : Module.End ℂ (Cn n V)) + AU V lev p q) (LU lev E + TU V lev) := by
  set X : Module.End ℂ (Cn n V) := lift n (E p q) with hX
  set A := AU V lev p q with hA
  set T := TU V lev with hT
  set L : Pos n → Module.End ℂ (Cn n V) := fun i => lift n (E i.1.1 i.1.2) with hL
  have term : ∀ i, (X + A) * (L i * ann i) - (L i * ann i) * (X + A) =
      (X * L i - L i * X) * ann i - L i * ∑ l, cU lev p q l i • ann l := by
    intro i
    have h1 : X * ann i = ann i * X := (lift_comm_ann _ i).eq
    have h2 : A * L i = L i * A := (lift_comm_AU _ lev p q).symm.eq
    have h3 := quad_ann (fun i : Pos n => (ann i : Module.End ℂ (Cn n V))) cre (fun i j => ann_ann i j)
      (fun i j => ann_cre i j) (cU lev p q) i
    have h3' : A * ann i - ann i * A = - ∑ l, cU lev p q l i • ann l := h3
    have e : (X + A) * (L i * ann i) - (L i * ann i) * (X + A) = (X * L i - L i * X) * ann i +
        L i * (A * ann i - ann i * A) + L i * (X * ann i - ann i * X) + (A * L i - L i * A) * ann i := by
      noncomm_ring
    rw [e, h1, h2, h3']
    noncomm_ring
  have c3 : (X + A) * LU lev E - LU lev E * (X + A) = 0 := by
    have e : (X + A) * LU lev E - LU lev E * (X + A) =
        ∑ i, uI lev i • ((X + A) * (L i * ann i) - (L i * ann i) * (X + A)) := by
      simp only [LU, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]
      rfl
    rw [e]
    simp only [term, smul_sub, Finset.sum_sub_distrib]
    have s1 : ∀ i, uI lev i • ((X * L i - L i * X) * ann i) = ∑ k, cU lev p q i k • (L k * ann i) := by
      intro i
      by_cases hi : inU lev i
      · have : X * L i - L i * X = lift n (E p q * E i.1.1 i.1.2 - E i.1.1 i.1.2 * E p q) := by
          rw [lift_sub, lift_mul, lift_mul]
        rw [this, gl_ad hlev hpq hE i hi]
        simp only [uI, if_pos hi, one_smul]
        have : (lift n (∑ k, cU lev p q i k • E k.1.1 k.1.2) : Module.End ℂ (Cn n V)) =
            ∑ k, cU lev p q i k • L k := by
          refine LinearMap.ext fun y => funext fun B => ?_
          simp [hL, LinearMap.sum_apply, Finset.sum_apply]
        rw [this, Finset.sum_mul]
        simp only [smul_mul_assoc]
      · simp [uI, cU, hi]
    simp only [s1]
    rw [sub_eq_zero]
    simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [cU_uI hpq]
  have c1 : (X + A) * T = T * (X + A) :=
    ((lift_comm_TU _ lev).add_left (AU_comm_TU hlev hpq)).eq
  have : (X + A) * (LU lev E + T) = (LU lev E + T) * (X + A) := by
    rw [mul_add, add_mul (LU lev E) T, c1, sub_eq_zero.1 c3]
  exact this
end GlobalTheory.CompanionTheory.GenCOUP
