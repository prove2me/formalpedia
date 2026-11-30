-- Prove2me | solution 1 for GlobalTheory.BiextInhab.exists_isBe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:01:44.727266+00:00
-- url     : https://prove2.me/submissions/97e4dde3-7b86-456e-ae9b-0e5aa4f77c35

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_3d.hex_ce.Thm_GlobalTheory_BiextInhab_inWf_algebraMap
import Theorems.hex_00.hex_33.Thm_GlobalTheory_BiextInhab_integralW_expMv
import Theorems.hex_1a.hex_76.Thm_GlobalTheory_BiextInhab_exists_isInv
import Theorems.hex_4b.hex_80.Thm_GlobalTheory_BiextInhab_val_sub_two_mod
import Theorems.hex_d2.hex_a5.Thm_GlobalTheory_BiextInhab_even_val_sub_two
import Theorems.hex_7e.hex_14.Thm_GlobalTheory_BiextInhab_pow_pow_congr
import Theorems.hex_23.hex_71.Thm_GlobalTheory_BiextInhab_subst_beOf
import Theorems.hex_4c.hex_8d.Thm_GlobalTheory_BiextInhab_rescale_beOf
import Theorems.hex_f3.hex_12.Thm_GlobalTheory_BiextInhab_parDeg_ne_zero
import Theorems.hex_df.hex_f4.Thm_GlobalTheory_BiextInhab_parDeg_add
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_5d.hex_9b.Thm_Formalism_FG_SolveVAux_low_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open GlobalTheory.ThStr Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BiextInhab
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d], 5 ≤ l → Even d →
    ∃ be : MvPowerSeries (ZMod d) ℂ_[l], be ≠ 0 ∧ IsBe d be := by
  intro l hl d _ h5 hd
  obtain ⟨h, hh⟩ := exists_isInv (l := l) (d := d)
  have hM : 2 ≤ l ^ d - 1 := by
    have := Nat.pow_le_pow_right hl.out.pos (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
    rw [pow_one] at this
    omega
  refine ⟨beOf (l ^ d - 1) fun s => map (algebraMap ℚ_[l] ℂ_[l]) (h s), ?_, ?_, ?_, ?_, ?_⟩
  · refine mul_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero (hh.ne_zero hl.out 0) (hh.ne_zero hl.out 1)))
    intro h0
    have := congrArg constantCoeff h0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
    omega
  · intro n
    have e : (beOf (l ^ d - 1) fun s => map (algebraMap ℚ_[l] ℂ_[l]) (h s)) =
        map (algebraMap ℚ_[l] ℂ_[l]) ((l : MvPowerSeries (ZMod d) ℚ_[l]) * (h 0 * h 1) ^ (l ^ d - 1)) := by
      simp [beOf]
    rw [e, coeff_map]
    exact inWf_algebraMap _
  · intro u hu
    rw [rescale_beOf hh]
    · have : ∀ s : ZMod d, (if Even s.val then u ^ (l ^ s.val) else (u ^ (l ^ s.val))⁻¹) ^ (l ^ d - 1) = 1 := by
        intro s
        split_ifs
        · rw [pow_right_comm, hu, one_pow]
        · rw [inv_pow, pow_right_comm, hu, one_pow, inv_one]
      rw [this, this, one_mul, one_smul]
    · intro s
      have := pow_pow_congr hu (val_sub_two_mod s)
      rw [pow_add, pow_mul] at this
      simp only [even_val_sub_two hd]
      split_ifs
      · exact this
      · rw [inv_pow, this]
  · intro n hn
    refine ⟨parDeg_ne_zero hd hh (by omega) _ hn, parDeg_ne_zero hd hh (by omega) _ hn, ?_⟩
    rintro ⟨h1, h2⟩
    have h3 := parDeg_add n
    have h4 := low_mul (low_zero (l : MvPowerSeries (ZMod d) ℂ_[l]))
      (low_mul (low_pow ((low_one_iff _).2 (hh.1 0)) (l ^ d - 1)) (low_pow ((low_one_iff _).2 (hh.1 1)) (l ^ d - 1)))
    rw [← mul_pow] at h4
    exact hn (h4 n (by omega))
  · intro par
    have hp : ∀ (x y : ℕ) (s : ZMod d), (if decide (Even (s - 2).val) = par then x else y) =
        if decide (Even s.val) = par then x else y := fun x y s => by simp only [even_val_sub_two hd]
    obtain ⟨G₁, h1, e1⟩ := subst_beOf hh (l ^ d - 1) (fun _ => 1) (fun s => if decide (Even s.val) = par then 1 else 0)
      (fun _ => rfl) (hp 1 0) (Z := fun s : ZMod d => if decide (Even s.val) = par then
      (laAt (fun r => (false, r)) s + laAt (fun r => (true, r)) s : MvPowerSeries (Bool × ZMod d) ℂ_[l])
      else laAt (fun r => (false, r)) s) (fun s => by split_ifs <;> simp)
    obtain ⟨G₂, h2, e2⟩ := subst_beOf hh (l ^ d - 1) (fun _ => 1) (fun _ => 0)
      (fun _ => rfl) (fun _ => rfl)
      (Z := fun s : ZMod d => (laAt (fun r => (false, r)) s : MvPowerSeries (Bool × ZMod d) ℂ_[l])) (fun s => by simp)
    obtain ⟨G₃, h3, e3⟩ := subst_beOf hh (l ^ d - 1) (fun s => if decide (Even s.val) = par then 0 else 1)
      (fun s => if decide (Even s.val) = par then 1 else 0)
      (hp 0 1) (hp 1 0) (Z := fun s : ZMod d => if decide (Even s.val) = par then
      (laAt (fun r => (true, r)) s : MvPowerSeries (Bool × ZMod d) ℂ_[l]) else laAt (fun r => (false, r)) s)
      (fun s => by split_ifs <;> simp)
    rw [cobdry, e1, e2, e3, ← mul_sub, ← mul_sub]
    exact integralW_expMv (Subring.sub_mem _ (Subring.sub_mem _ h1 h2) h3)
end GlobalTheory.BiextInhab
