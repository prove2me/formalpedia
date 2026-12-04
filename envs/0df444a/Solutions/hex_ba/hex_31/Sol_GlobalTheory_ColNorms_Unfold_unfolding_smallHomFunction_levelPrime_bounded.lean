-- Prove2me | solution 1 for GlobalTheory.ColNorms.Unfold.unfolding_smallHomFunction_levelPrime_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:50:39.963583+00:00
-- url     : https://prove2.me/submissions/0a613115-da8a-49c8-8067-06fcd41ef4c4

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFourth
import Definitions.hex_f4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecondStatement
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
import Definitions.hex_b1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFifth
import Theorems.hex_ce.hex_46.Thm_GlobalTheory_ColNorms_Unfold_card_vals_le
import Theorems.hex_55.hex_83.Thm_GlobalTheory_ColNorms_Unfold_intAt_zpow_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
import Theorems.hex_2d.hex_2b.Thm_GlobalTheory_LastSteps_mem_homS_sclLat
import Theorems.hex_05.hex_f5.Thm_GlobalTheory_PadicUnfold_Dv_mul
import Theorems.hex_f2.hex_09.Thm_GlobalTheory_PadicUnfold_Period_chArg_smul_extZero
import Theorems.hex_ec.hex_53.Thm_GlobalTheory_PadicUnfold_Period_extZero_single
import Theorems.hex_c5.hex_e9.Thm_GlobalTheory_PadicUnfold_Period_periodXX1_add_smul
import Theorems.hex_d6.hex_d4.Thm_GlobalTheory_PadicUnfold_chArg_add
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_PadicUnfold_chArg_eq
import Theorems.hex_fc.hex_e1.Thm_GlobalTheory_PadicUnfold_linearMap_unfolding_apply_single
import Theorems.hex_63.hex_90.Thm_GlobalTheory_TopStep_intAt_neg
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.Unfold
open GlobalTheory.TopStep GlobalTheory.LastSteps GlobalTheory.PadicUnfold GlobalTheory.PadicUnfold.Period
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.ColNorms.Unfold
theorem _root_.solution (hq : (Formalism.L2.Col.qOf P).Prime) {n' c' n c : ℕ} (hc : c' = c + 1) (A B : ℕ) (psi : E → K)
    (hpsi : ∀ a, IntAt P ((Formalism.L2.Col.qOf P : E) * a) → psi a ^ Formalism.L2.Col.qOf P = 1)
    (Φ : Loc.SF E K (n' + c') (n + c))
    (hΦ : LocSmall (Formalism.L2.Col.qOf P) (LocE.lamY P (Formalism.L2.Col.qOf P) n' c' fun i => i + 1)
      (LocE.lamY P (Formalism.L2.Col.qOf P) n c fun i => i + 1) Φ 1) :
    LocSmall (Formalism.L2.Col.qOf P) (stdAt E n' P) (stdAt E n P)
      (Loc.E1 psi (LocE.valsQ E (Formalism.L2.Col.qOf P) A B) (((Formalism.L2.Col.qOf P : K) ^ B)⁻¹) Φ)
      ((Formalism.L2.Col.qOf P : ℝ) ^ (c' * ((n + c) * (n' + c')))) := by
  classical
  subst hc
  have hent : ∀ y, Φ y ≠ 0 → ∀ (l : Fin (n + c)) (l' : Fin (n' + (c + 1))), IntAt P (y (Pi.single l' 1) l *
      (Formalism.L2.Col.qOf P : E) ^ (LocE.scE n' (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) l.1)) :=
    fun y hy => mem_homS_sclLat.1 (hΦ.1 y hy)
  refine ⟨fun x hx y hy => ?_, fun x z hz => ?_, fun σ x => ?_⟩
  · obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
    refine mem_stdAt.2 fun l => ?_
    rw [apply_eq_sum]
    refine intAt_sum _ fun j _ => (mem_stdAt.1 hy j).mul ?_
    have h := hent _ (left_ne_zero_of_mul ht) (Fin.castAdd c l) (Fin.castAdd (c + 1) j)
    have hj := j.2
    rw [linearMap_unfolding_apply_single, dif_neg (by unfold Loc.IsFree; simp only [Fin.val_castAdd]; omega), dif_pos (by simp),
      dif_pos (by simp)] at h
    simpa [LocE.scE] using h
  · unfold Loc.E1
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [periodXX1_add_smul, chArg_add, chArg_smul_extZero, add_zero, hΦ.2.1]
    refine mem_homS_sclLat.2 fun l l' => ?_
    rw [extZero_single]
    split_ifs with hs hl
    · simpa [LocE.scE, hs, hl] using mem_stdAt.1 (hz _ (single_mem_stdAt ⟨l'.1, hs⟩)) ⟨l.1, hl⟩
    · simpa using intAt_zero
    · simpa using intAt_zero
  · set q := Formalism.L2.Col.qOf P with hqdef
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
    set F := Fintype.card (Loc.FC n' (c + 1) n c) with hF
    have hFle : F ≤ (n + c) * (n' + (c + 1)) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp
    set V := (LocE.valsQ E q A B).filter fun a => IntAt P ((q : E) ^ (c + 1) * a) with hV
    have hsum : ∑ t ∈ Fintype.piFinset fun _ : Loc.FC n' (c + 1) n c => LocE.valsQ E q A B,
        Φ (Loc.xx1 x t) * psi (-Loc.chArg (Loc.xx1 x t)) = ∑ t ∈ Fintype.piFinset fun _ : Loc.FC n' (c + 1) n c => V,
        Φ (Loc.xx1 x t) * psi (-Loc.chArg (Loc.xx1 x t)) := by
      symm
      refine Finset.sum_subset (Fintype.piFinset_subset _ _ fun _ => Finset.filter_subset _ _) fun t ht hn => ?_
      by_contra h0
      refine hn (Fintype.mem_piFinset.2 fun p => Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 ht p, ?_⟩)
      have h := hent _ (left_ne_zero_of_mul h0) p.1.1 p.1.2
      rw [linearMap_unfolding_apply_single, dif_pos p.2] at h
      have h' := intAt_zpow_mono (v := ((c + 1 : ℕ) : ℤ)) (by
        have := p.1.2.2
        unfold LocE.scE
        split_ifs <;> push_cast <;> omega) h
      rwa [zpow_natCast, mul_comm] at h'
    have hterm : ∀ y, ‖σ (Φ y * psi (-Loc.chArg y))‖ ≤ 1 := by
      intro y
      by_cases h0 : Φ y = 0
      · simp [h0]
      have h1 : IntAt P ((q : E) * -Loc.chArg y) := by
        rw [mul_neg, chArg_eq, Finset.mul_sum]
        refine intAt_neg (intAt_sum _ fun i _ => ?_)
        have h := hent y h0 ⟨n + i.1, by omega⟩ ⟨n' + i.1 + 1, by omega⟩
        have h' := intAt_zpow_mono (v := 1) (by
          unfold LocE.scE
          dsimp only
          rw [if_neg (by omega), if_neg (by omega)]
          omega) h
        rwa [zpow_one, mul_comm] at h'
      have h2 : ‖σ (psi (-Loc.chArg y))‖ ^ q = 1 := by rw [← norm_pow, ← map_pow, hpsi _ h1, map_one, norm_one]
      rw [map_mul, norm_mul, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne_zero).1 h2, mul_one]
      exact hΦ.2.2 σ y
    unfold Loc.E1
    rw [hsum, map_mul, norm_mul, map_pow, map_inv₀, map_pow, map_natCast, norm_pow, norm_inv, norm_pow, Complex.norm_natCast,
      map_sum]
    have hb : ‖∑ t ∈ Fintype.piFinset fun _ : Loc.FC n' (c + 1) n c => V,
        σ (Φ (Loc.xx1 x t) * psi (-Loc.chArg (Loc.xx1 x t)))‖ ≤ ((q : ℝ) ^ (B + (c + 1))) ^ F := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun t _ => hterm _).trans ?_)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      have hc : V.card ≤ q ^ (B + (c + 1)) := card_vals_le hq A B (c + 1)
      exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    rw [← mul_pow, pow_add, inv_mul_cancel_left₀ (by positivity), ← pow_mul]
    exact pow_le_pow_right₀ hq1 (Nat.mul_le_mul_left _ hFle)
end GlobalTheory.ColNorms.Unfold
