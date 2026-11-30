-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.cubic_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:52.485318+00:00
-- url     : https://prove2.me/submissions/4406dd82-098a-4e45-ad82-365666a920aa

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_9b.hex_d1.Thm_GlobalTheory_CompanionTheory_GenCOUP_quad_ann
import Theorems.hex_b6.hex_5b.Thm_GlobalTheory_CompanionTheory_GenCOUP_quad_cre
import Theorems.hex_6c.hex_a4.Thm_GlobalTheory_CompanionTheory_GenCOUP_triple_comm
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_4d.hex_3f.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_sum_eq_zero
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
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
variable {R : Type} [Ring R] [Algebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution (a b : ι → R) (haa : ∀ i j, a i * a j + a j * a i = 0)
    (hbb : ∀ i j, b i * b j + b j * b i = 0)
    (hab : ∀ i j, a i * b j + b j * a i = if i = j then 1 else 0) (c : ι → ι → ℂ) (t : ι → ι → ι → ℂ)
    (h : ∀ I J κ, ∑ k, t I J k * c k κ = ∑ j, t I j κ * c J j + ∑ i, t i J κ * c I i) :
    Commute (∑ i, ∑ k, c i k • (b k * a i)) (∑ i, ∑ j, ∑ k, t i j k • (b k * a j * a i)) := by
  set A := ∑ i, ∑ k, c i k • (b k * a i) with hA
  have h1 : ∀ m, A * a m = a m * A - ∑ l, c l m • a l := fun m => by
    have := quad_ann a b haa hab c m
    rw [← hA] at this
    rw [sub_eq_add_neg, ← this]; abel
  have h2 : ∀ m, A * b m = b m * A + ∑ k, c m k • b k := fun m => by
    have := quad_cre a b hbb hab c m
    rw [← hA] at this
    rw [← this]; abel
  have tr : ∀ i j k, A * (b k * a j * a i) - (b k * a j * a i) * A =
      (∑ k', c k k' • (b k' * a j * a i)) - (∑ l, c l j • (b k * a l * a i)) - ∑ l, c l i • (b k * a j * a l) := by
    intro i j k
    rw [triple_comm A _ _ _ _ _ _ (h2 k) (h1 j) (h1 i)]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  let F : ι → ι → ι → R := fun i j k => b k * a j * a i
  have S1 : ∑ i, ∑ j, ∑ k, t i j k • (∑ k', c k k' • F i j k') =
      ∑ i, ∑ j, ∑ k, (∑ k', t i j k' * c k' k) • F i j k := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have S2 : ∑ i, ∑ j, ∑ k, t i j k • (∑ l, c l j • F i l k) =
      ∑ i, ∑ j, ∑ k, (∑ j', t i j' k * c j j') • F i j k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm))
  have S3 : ∑ i, ∑ j, ∑ k, t i j k • (∑ l, c l i • F l j k) =
      ∑ i, ∑ j, ∑ k, (∑ i', t i' j k * c i i') • F i j k := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans
      Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)))
  have main : A * (∑ i, ∑ j, ∑ k, t i j k • (b k * a j * a i)) - (∑ i, ∑ j, ∑ k, t i j k • (b k * a j * a i)) * A = 0 := by
    have e : A * (∑ i, ∑ j, ∑ k, t i j k • (b k * a j * a i)) - (∑ i, ∑ j, ∑ k, t i j k • (b k * a j * a i)) * A =
        ∑ i, ∑ j, ∑ k, t i j k • (A * (b k * a j * a i) - (b k * a j * a i) * A) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]
    rw [e]
    simp only [tr, smul_sub, Finset.sum_sub_distrib]
    have S1' := S1; have S2' := S2; have S3' := S3
    simp only [F] at S1' S2' S3'
    rw [S1', S2', S3', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← sub_smul, ← sub_smul, h]
    simp
  exact sub_eq_zero.1 main
end GlobalTheory.CompanionTheory.GenCOUP
