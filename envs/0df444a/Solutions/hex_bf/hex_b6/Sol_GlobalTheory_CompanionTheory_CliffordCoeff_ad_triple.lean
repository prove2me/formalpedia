-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CliffordCoeff.ad_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:48.657875+00:00
-- url     : https://prove2.me/submissions/36de35d1-3423-4e51-8157-7116d3ea6bff

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Theorems.hex_6b.hex_7e.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_mul
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CliffordCoeff
variable {R : Type} [Ring R]
variable {n : ℕ} {τ : Fin n → Fin n → Prop} [DecidableRel τ] {c d L : Fin n → Fin n → R}
  {p q : Fin n}
namespace GlobalTheory.CompanionTheory.CliffordCoeff
theorem _root_.solution (A : R)
    (hAd : ∀ a e, A * d a e - d a e * A
      = (if q = a then d p e else 0) - (if p = e then d a q else 0))
    (hAc : ∀ a b, A * c a b - c a b * A
      = (if q = b then c a p else 0) - (if p = a then c q b else 0)) :
    A * (∑ a, ∑ b, ∑ e, d a e * c b e * c a b) - (∑ a, ∑ b, ∑ e, d a e * c b e * c a b) * A
      = 0 := by
  have step : ∀ a b e, A * (d a e * c b e * c a b) - (d a e * c b e * c a b) * A
      = (if q = a then d p e else 0) * c b e * c a b
        - (if p = e then d a q else 0) * c b e * c a b
        + d a e * (if q = e then c b p else 0) * c a b
        - d a e * (if p = b then c q e else 0) * c a b
        + d a e * c b e * (if q = b then c a p else 0)
        - d a e * c b e * (if p = a then c q b else 0) := by
    intro a b e
    rw [ad_mul, ad_mul, hAd, hAc, hAc]
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_assoc]
    abel
  have s1 : ∑ a, ∑ b, ∑ e, (if q = a then d p e else 0) * c b e * c a b
      = ∑ b, ∑ e, d p e * c b e * c q b := by
    rw [Fintype.sum_eq_single q (fun a ha => by simp [Ne.symm ha])]
    simp
  have s6 : ∑ a, ∑ b, ∑ e, d a e * c b e * (if p = a then c q b else 0)
      = ∑ b, ∑ e, d p e * c b e * c q b := by
    rw [Fintype.sum_eq_single p (fun a ha => by simp [Ne.symm ha])]
    simp
  have s2 : ∑ a, ∑ b, ∑ e, (if p = e then d a q else 0) * c b e * c a b
      = ∑ a, ∑ b, d a q * c b p * c a b := by
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  have s3 : ∑ a, ∑ b, ∑ e, d a e * (if q = e then c b p else 0) * c a b
      = ∑ a, ∑ b, d a q * c b p * c a b := by
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, mem_univ, if_true]
  have s4 : ∑ a, ∑ b, ∑ e, d a e * (if p = b then c q e else 0) * c a b
      = ∑ a, ∑ e, d a e * c q e * c a p := by
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_single p (fun b hb => by simp [Ne.symm hb])]
    simp
  have s5 : ∑ a, ∑ b, ∑ e, d a e * c b e * (if q = b then c a p else 0)
      = ∑ a, ∑ e, d a e * c q e * c a p := by
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_single q (fun b hb => by simp [Ne.symm hb])]
    simp
  have hs : A * (∑ a, ∑ b, ∑ e, d a e * c b e * c a b)
      - (∑ a, ∑ b, ∑ e, d a e * c b e * c a b) * A
      = ∑ a, ∑ b, ∑ e, (A * (d a e * c b e * c a b) - (d a e * c b e * c a b) * A) := by
    simp only [mul_sum, sum_mul, sum_sub_distrib]
  rw [hs]
  simp only [step, sum_add_distrib, sum_sub_distrib]
  rw [s1, s2, s3, s4, s5, s6]
  abel
end GlobalTheory.CompanionTheory.CliffordCoeff
