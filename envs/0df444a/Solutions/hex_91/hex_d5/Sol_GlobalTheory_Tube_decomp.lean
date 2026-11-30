-- Prove2me | solution 1 for GlobalTheory.Tube.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:32:26.458627+00:00
-- url     : https://prove2.me/submissions/5aa4fdf5-11f4-41b0-bde1-161399e4df9c

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_0d.hex_b5.Thm_GlobalTheory_Tube_nsq_neg
import Theorems.hex_90.hex_dc.Thm_GlobalTheory_Tube_dd_arg_pos
import Theorems.hex_10.hex_1f.Thm_GlobalTheory_Tube_sec_lc
import Theorems.hex_a0.hex_c4.Thm_GlobalTheory_Tube_sec_ll
import Theorems.hex_4c.hex_a9.Thm_GlobalTheory_Tube_sec_mul_neg
import Theorems.hex_83.hex_05.Thm_GlobalTheory_Tube_neg_mul_sec
import Theorems.hex_f4.hex_da.Thm_GlobalTheory_Tube_sec_mem
import Theorems.hex_5b.hex_a9.Thm_GlobalTheory_Tube_kap_mem_iff
import Theorems.hex_e9.hex_f5.Thm_GlobalTheory_Tube_nsq_mul
import Theorems.hex_de.hex_11.Thm_GlobalTheory_Tube_col_id
import Theorems.hex_9f.hex_dd.Thm_GlobalTheory_Tube_row_id
import Theorems.hex_e8.hex_a1.Thm_CCRuleCW_UH_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_69.Thm_GlobalTheory_Tube_blk_cc
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_Tube_blk_cl
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_Tube_blk_ext
import Theorems.hex_71.hex_68.Thm_GlobalTheory_Tube_blk_lc
import Theorems.hex_09.hex_aa.Thm_GlobalTheory_Tube_blk_ll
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
attribute [local simp] GlobalTheory.Tube.blk_cc
attribute [local simp] GlobalTheory.Tube.blk_cl
attribute [local simp] GlobalTheory.Tube.blk_lc
attribute [local simp] GlobalTheory.Tube.blk_ll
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
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution (hη : η = 1 ∨ η = -1) {g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hg : g ∈ UH (Hd k η))
    (h : nsq (row g) < 1) : top η g ∈ UH (1 : Matrix (Fin k) (Fin k) ℂ) ∧ ‖ph g‖ = 1 ∧ nsq (bet g) = nsq (row g) ∧
      g = kap (top η g) (ph g) * sec η (bet g) := by
  have h1 := row_id hη hg
  have h2 := dd_arg_pos hη h
  have h3 : ‖g (Fin.last k) (Fin.last k)‖ ≠ 0 := fun e => by rw [e] at h1; linarith
  have h3' : (‖g (Fin.last k) (Fin.last k)‖ : ℂ) ≠ 0 := by exact_mod_cast h3
  have hp : ‖ph g‖ = 1 := by simp only [ph, norm_div, Complex.norm_real, norm_norm]; exact div_self h3
  have hp' : ph g * conj (ph g) = 1 := by rw [Complex.mul_conj', hp]; simp
  have hb : nsq (bet g) = nsq (row g) := nsq_mul (by simpa using hp) _
  have hb1 : nsq (bet g) < 1 := hb ▸ h
  have hd : dd η (bet g) = ‖g (Fin.last k) (Fin.last k)‖ := by
    rw [dd, hb, ← h1, Real.sqrt_sq (norm_nonneg _)]
  have hrow : ∀ j, g (Fin.last k) j = ph g * sec η (bet g) (Fin.last k) j := fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [sec_ll, hd, ph]; field_simp
    · rw [sec_lc, bet, ← mul_assoc, hp', one_mul]; rfl
  have hm : g * sec η (-bet g) ∈ UH (Hd k η) :=
    CCRuleCW.UH_mul _ _ _ hg (sec_mem hη (by rwa [nsq_neg]))
  have hl : ∀ j, (g * sec η (-bet g)) (Fin.last k) j = ph g * (1 : Matrix _ _ ℂ) (Fin.last k) j := fun j => by
    rw [← sec_mul_neg hη hb1]
    simp only [Matrix.mul_apply, hrow, Finset.mul_sum, mul_assoc]
  have hc := col_id hm (Fin.last k)
  rw [hl] at hc
  simp only [Matrix.one_apply_eq, mul_one, hp, one_pow, if_true, add_eq_right] at hc
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hc
  have e : g * sec η (-bet g) = kap (top η g) (ph g) := by
    refine blk_ext (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_
    · simp only [kap, blk_cc]; rfl
    · simpa [kap] using hc i (Finset.mem_univ i)
    · rw [hl]; simp [kap, (Fin.castSucc_ne_last _).symm]
    · rw [hl]; simp [kap]
  refine ⟨(kap_mem_iff hη _ hp).1 (e ▸ hm), hp, hb, ?_⟩
  rw [← e, Matrix.mul_assoc, neg_mul_sec hη hb1, Matrix.mul_one]
end GlobalTheory.Tube
