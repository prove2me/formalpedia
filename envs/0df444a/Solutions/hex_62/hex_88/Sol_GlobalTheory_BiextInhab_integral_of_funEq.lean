-- Prove2me | solution 1 for GlobalTheory.BiextInhab.integral_of_funEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:31:07.464141+00:00
-- url     : https://prove2.me/submissions/dace8ad4-8b0c-4689-92c7-ee8c1e7dd4f5

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_d0.hex_1b.Thm_GlobalTheory_BiextInhab_funEq_subst
import Theorems.hex_f7.hex_44.Thm_Formalism_FG_SolveVAux_degree_eq_one
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_d1.hex_c1.Thm_Formalism_FG_SolveVAux_low_subst_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Formalism.G
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ} {τ : Type}
variable [NeZero d]
namespace GlobalTheory.BiextInhab
theorem _root_.solution {T : ZMod d → MvPowerSeries τ ℚ_[l]} (hT0 : ∀ i, constantCoeff (T i) = 0)
    (hT : ∀ j, IntegralMv (subst T (laK ℚ_[l] l d j) -
      (l : ℚ_[l])⁻¹ • expand (l ^ 2) (pow_ne_zero 2 hl.out.ne_zero) (subst T (laK ℚ_[l] l d (j - 2))))) (j : ZMod d) :
    IntegralMv (T j) := by
  classical
  have hq : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.out.ne_zero
  have hq1 : 1 < l ^ 2 := Nat.one_lt_pow two_ne_zero hl.out.one_lt
  have hf := laK_idMod2 (K := ℚ_[l]) (d := d) hl.out
  suffices H : ∀ (k : ℕ) (j : ZMod d) (n : τ →₀ ℕ), n.degree = k → ‖coeff n (T j)‖ ≤ 1 from fun n => H _ j n rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j n hn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [(Finsupp.degree_eq_zero_iff n).1 hn, coeff_zero_eq_constantCoeff_apply, hT0]
      simp
    let P : ZMod d → MvPowerSeries τ ℚ_[l] := fun i m => if m.degree < k then coeff m (T i) else 0
    have hPc : ∀ i m, coeff m (P i) = if m.degree < k then coeff m (T i) else 0 := fun _ _ => rfl
    have hP0 : ∀ i, constantCoeff (P i) = 0 := fun i => by
      rw [← coeff_zero_eq_constantCoeff_apply, hPc, coeff_zero_eq_constantCoeff_apply, hT0, ite_self]
    have hP : ∀ i, IntegralMv (P i) := fun i m => by
      rw [hPc]
      split_ifs with h
      · exact ih _ h i m rfl
      · simp
    have hlow : ∀ i, Low k (T i - P i) := fun i m hm => by rw [map_sub, hPc, if_pos hm, sub_self]
    have hTs := hasSubst_of_constantCoeff_zero hT0
    have hPs := hasSubst_of_constantCoeff_zero hP0
    have hg : ∀ i, Low 2 (laK ℚ_[l] l d i - X i) := by
      intro i m hm
      rw [map_sub]
      rcases Nat.eq_zero_or_pos m.degree with h0 | h0
      · rw [(Finsupp.degree_eq_zero_iff m).1 h0, coeff_zero_eq_constantCoeff_apply, hf.1]
        simp
      · obtain ⟨a, rfl⟩ := degree_eq_one m (by omega)
        rw [hf.2, coeff_X]
        simp [Finsupp.single_left_inj]
    have hD : ∀ i, Low (k + 1) (subst T (laK ℚ_[l] l d i) - subst P (laK ℚ_[l] l d i) - (T i - P i)) := by
      intro i
      have := low_subst_sub (fun i => (low_one_iff _).2 (hT0 i)) (fun i => (low_one_iff _).2 (hP0 i)) hlow (hg i)
      rw [subst_sub hTs, subst_sub hPs, subst_X hTs, subst_X hPs] at this
      convert this using 1
      ring
    have hD' : ∀ i, Low k (subst T (laK ℚ_[l] l d i) - subst P (laK ℚ_[l] l d i)) := fun i => by
      simpa using low_add (low_mono (Nat.le_succ k) (hD i)) (hlow i)
    have hE : coeff n (expand (l ^ 2) hq
        (subst T (laK ℚ_[l] l d (j - 2)) - subst P (laK ℚ_[l] l d (j - 2)))) = 0 := by
      by_cases hd : ∀ i, l ^ 2 ∣ n i
      · obtain ⟨m, rfl⟩ : ∃ m : τ →₀ ℕ, (l ^ 2) • m = n := ⟨n.mapRange (fun a => a / l ^ 2) (by simp),
          by ext i; simp [Nat.mul_div_cancel' (hd i)]⟩
        rw [coeff_expand_smul]
        refine hD' _ m ?_
        rw [map_nsmul, smul_eq_mul] at hn
        nlinarith
      · push Not at hd
        obtain ⟨i, hi⟩ := hd
        exact coeff_expand_of_not_dvd _ _ _ hi
    have h1 := hD j n (by omega)
    have h2 := hT j n
    have h3 := funEq_subst hP0 hP j n
    have h4 : coeff n (P j) = 0 := by rw [hPc, if_neg (by omega)]
    simp only [map_sub, map_smul, smul_eq_mul] at h1 h2 h3 hE
    rw [h4] at h1
    have h5 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 ((norm_neg _).trans_le h3))
    refine le_of_eq_of_le (congrArg norm ?_) h5
    linear_combination (-1 : ℚ_[l]) * h1 + (l : ℚ_[l])⁻¹ * hE
end GlobalTheory.BiextInhab
