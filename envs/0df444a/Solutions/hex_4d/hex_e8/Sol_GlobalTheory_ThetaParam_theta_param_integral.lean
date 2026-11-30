-- Prove2me | solution 1 for GlobalTheory.ThetaParam.theta_param_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:53.986553+00:00
-- url     : https://prove2.me/submissions/86c24211-0d0d-4c04-9044-b853794a3263

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
import Theorems.hex_cc.hex_d4.Thm_GlobalTheory_ThetaParam_integral_mul
import Theorems.hex_7a.hex_b4.Thm_GlobalTheory_ThetaParam_integral_C
import Theorems.hex_7a.hex_ad.Thm_GlobalTheory_ThetaParam_integral_X
import Theorems.hex_0b.hex_80.Thm_GlobalTheory_ThetaParam_integral_zero
import Theorems.hex_1b.hex_21.Thm_GlobalTheory_ThetaParam_integral_of_simeq
import Theorems.hex_46.hex_11.Thm_GlobalTheory_ThetaParam_lamC_mul
import Theorems.hex_45.hex_d4.Thm_GlobalTheory_ThetaParam_lamC_one
import Theorems.hex_36.hex_42.Thm_GlobalTheory_ThetaParam_root_mem
import Theorems.hex_05.hex_d4.Thm_GlobalTheory_ThetaParam_norm_lamC_root
import Theorems.hex_28.hex_c2.Thm_GlobalTheory_ThetaParam_norm_lamC_inv
import Theorems.hex_ec.hex_fa.Thm_GlobalTheory_ThetaParam_constantCoeff_atU
import Theorems.hex_6f.hex_c4.Thm_GlobalTheory_ThetaParam_atU_const_mul
import Theorems.hex_79.hex_39.Thm_GlobalTheory_ThetaParam_atU_zero
import Theorems.hex_dc.hex_1e.Thm_GlobalTheory_ThetaParam_atU_sg
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_ThetaParam_constantCoeff_ePhi1
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_ThetaParam_thetaTranslation_comp_eq_cocycle_mul
import Theorems.hex_e6.hex_bb.Thm_GlobalTheory_ThetaParam_thetaTranslation_const_mul
import Theorems.hex_1e.hex_9a.Thm_GlobalTheory_ThetaParam_thetaTranslation_zero
import Theorems.hex_27.hex_6a.Thm_GlobalTheory_ThetaParam_cocy_ne_zero
import Theorems.hex_03.hex_87.Thm_GlobalTheory_ThetaParam_cocy_root
import Theorems.hex_70.hex_cb.Thm_GlobalTheory_ThetaParam_root_mul
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_50.hex_30.Thm_GlobalTheory_IsKroneckerChar_ne_one
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaParam
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ThetaParam
theorem _root_.solution : ∀ (D : D7), Inp D → ∀ (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p), GL3Theta.At D cc δ g → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D g.abelian₂ t0 → (p ≠ 2 → IntegralMv ((ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹ * g.atU (GL3Theta.th0 g.abelian₂ t0)) ∧ ∀ (y : ℂ) (N : ℕ), Nat.Coprime N p → (N : ℂ) * y ∈ g.abelian₂ → IntegralMv ((ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹ * g.atU (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0)))) ∧ ((p = 2 ∨ jacobiSym (-(D.host.d : ℤ)) p = 1) → IntegralMv (g.atU (GL3Theta.th0 g.abelian₂ t0)) ∧ ∀ (y : ℂ) (N : ℕ), Nat.Coprime N p → (N : ℂ) * y ∈ g.abelian₂ → IntegralMv (g.atU (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0)))) := by
  intro D hI p hp cc δ g hAt t0 hT
  have hCrv : Crv D cc δ := ⟨hAt.1, hAt.2.2.1⟩
  have hL : g.abelian₂ = lamOf D cc δ := hAt.2.2.2.1
  have hOk := hAt.2.2.2.2
  obtain ⟨⟨-, hd, hodd, hq⟩, -⟩ :=
    GlobalTheory.OddTheta.sgStar_laws g.abelian₂ (hL ▸ (GlobalTheory.CurveLattice.lattice_of_curve D hI.g1 cc δ hCrv).1)
  have halg : ∀ x, InRationalLattice g.abelian₂ x → ∀ n, coef1 (U1 g.abelian₂ x (sgStar g.abelian₂)) n ∈ Qbar :=
    hL ▸ (hI.use1 cc δ hCrv).1
  have halg0 : ∀ n, coef1 (GL3Theta.th0 g.abelian₂ t0) n ∈ Qbar := by
    have := (hI.use1 cc δ hCrv).2.1
    rw [← hL] at this
    exact this t0 hT
  have hs0 : sgStar g.abelian₂ 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linear_combination this / 2
  have hne : ∃ z, sgStar g.abelian₂ z ≠ 0 := by
    by_contra h
    push Not at h
    rw [show sgStar g.abelian₂ = fun _ => 0 from funext h] at hd
    simp at hd
  have hN0 : ∀ N : ℕ, Nat.Coprime N p → 0 < N := by
    intro N hN
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd (Nat.coprime_zero_left p |>.1 hN) hp.out.ne_one
    · exact h
  have h2 : ((2 : ℕ) : ℂ) * t0 ∈ g.abelian₂ := by simpa using hT.1
  by_cases hc : U1 g.abelian₂ t0 (sgStar g.abelian₂) 0 = 0
  · have e : GL3Theta.th0 g.abelian₂ t0 = fun _ => 0 := by
      funext z
      simp [GL3Theta.th0, hc]
    have e2 : ∀ y, U1 g.abelian₂ y (fun _ => 0) = fun _ => 0 := by
      intro y
      funext z
      simp [U1]
    simp only [e, e2, atU_zero, mul_zero]
    exact ⟨fun _ => ⟨integral_zero, fun _ _ _ _ => integral_zero⟩,
      fun _ => ⟨integral_zero, fun _ _ _ _ => integral_zero⟩⟩
  have ht : t0 ∉ g.abelian₂ := fun h => hc (by rw [hq t0 h, hs0, mul_zero])
  set c := U1 g.abelian₂ t0 (sgStar g.abelian₂) 0 with hcdef
  have hcQ : c ∈ Qbar := by
    have := halg t0 ⟨2, two_pos, h2⟩ 0
    simpa [coef1] using this
  have hth : GL3Theta.th0 g.abelian₂ t0 = fun z => c⁻¹ * U1 g.abelian₂ t0 (sgStar g.abelian₂) z := by
    funext z
    rw [GL3Theta.th0, div_eq_inv_mul]
  have hU : ∀ y, U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0) =
      fun z => (c⁻¹ * cocy g.abelian₂ y t0) * U1 g.abelian₂ (y + t0) (sgStar g.abelian₂) z := by
    intro y
    rw [hth, thetaTranslation_const_mul]
    funext z
    rw [thetaTranslation_comp_eq_cocycle_mul, mul_assoc]
  have he := constantCoeff_ePhi1 g hOk.2.1 hd
  have hinv : (ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹ * ePhi1 g.lam g.abelian₂ g.C g.wq = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [he]; exact one_ne_zero)
  have key : p ≠ 2 → ∀ (y : ℂ) (N : ℕ), Nat.Coprime N p → (N : ℂ) * y ∈ g.abelian₂ →
      IntegralMv ((ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹ * g.atU (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0))) := by
    intro hp2 y N hN hy
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).2 hp2.symm
    have hcn : ‖lamC g.lam c‖ = 1 := by
      have := (hI.transl p cc δ g hAt t0 ⟨ht, 2, two_pos, hcop, h2⟩).2
      rwa [constantCoeff_atU] at this
    have hm : 0 < N * 2 * 2 := by have := hN0 N hN; positivity
    have hr := cocy_root hne hq hy h2
    have hsum : ((N * 2 : ℕ) : ℂ) * (y + t0) ∈ g.abelian₂ := by
      have := add_mem (nsmul_mem hy 2) (nsmul_mem h2 N)
      convert this using 1
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have hN2 : 0 < N * 2 := by have := hN0 N hN; positivity
    rw [hU, atU_const_mul g (mul_mem (inv_mem hcQ) (root_mem hm hr)) (halg _ ⟨_, hN2, hsum⟩),
      mul_left_comm]
    refine integral_mul (integral_C ?_) ?_
    · rw [lamC_mul _ (inv_mem hcQ) (root_mem hm hr), norm_mul, norm_lamC_inv _ hcQ hcn,
        norm_lamC_root _ hm hr, one_mul]
    · by_cases hyt : y + t0 ∈ g.abelian₂
      · have hsa : ∀ n, coef1 (sgStar g.abelian₂) n ∈ Qbar := by
          have := halg 0 ⟨1, one_pos, by simp⟩
          rwa [thetaTranslation_zero] at this
        have hsg : (if (y + t0) / 2 ∈ g.abelian₂ then (1 : ℂ) else -1) ^ 2 = 1 := by
          split_ifs <;> simp
        have hu : ‖((g.C.u : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 :=
          (hI.model p g.lam cc δ hAt.1 hAt.2.1 hAt.2.2.1).2.2 g.C (hL ▸ hOk.1)
        rw [show U1 g.abelian₂ (y + t0) (sgStar g.abelian₂) = _ from funext (hq _ hyt),
          atU_const_mul g (root_mem two_pos hsg) hsa, atU_sg g hs0, mul_left_comm,
          mul_left_comm (ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹, hinv, mul_one]
        refine integral_mul (integral_C (norm_lamC_root _ two_pos hsg).le)
          (integral_mul (integral_C ?_) integral_X)
        rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
      · exact (hI.transl p cc δ g hAt _ ⟨hyt, N * 2, hN2, Nat.Coprime.mul_left hN hcop, hsum⟩).1
  have key2 : (p = 2 ∨ jacobiSym (-(D.host.d : ℤ)) p = 1) → ∀ (y : ℂ) (N : ℕ), Nat.Coprime N p →
      (N : ℂ) * y ∈ g.abelian₂ → IntegralMv (g.atU (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0))) := by
    intro hsp y N hN hy
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨h1, h3⟩ := hI.two cc δ g hAt t0 hT
      by_cases hyL : y ∈ g.abelian₂
      · have h0 : IntegralMv (g.atU (GL3Theta.th0 g.abelian₂ t0)) := by
          refine integral_of_simeq _ ?_ h1
          rw [constantCoeff_atU, GL3Theta.th0, div_self hc, lamC_one]
        have hy1 : ((1 : ℕ) : ℂ) * y ∈ g.abelian₂ := by simpa using hyL
        have hsg : (if y / 2 ∈ g.abelian₂ then (1 : ℂ) else -1) ^ 2 = 1 := by
          split_ifs <;> simp
        have hr1 := cocy_root hne hq hy1 h2
        have hr2 : (cocy g.abelian₂ t0 y)⁻¹ ^ (2 * 1 * 2) = 1 := by
          rw [inv_pow, cocy_root hne hq h2 hy1, inv_one]
        have hr := root_mul (root_mul hr1 hr2) hsg
        have e : U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0) = fun z =>
            (cocy g.abelian₂ y t0 * (cocy g.abelian₂ t0 y)⁻¹ * (if y / 2 ∈ g.abelian₂ then (1 : ℂ) else -1)) *
              GL3Theta.th0 g.abelian₂ t0 z := by
          rw [hU, hth]
          funext z
          have e1 := thetaTranslation_comp_eq_cocycle_mul g.abelian₂ t0 y (sgStar g.abelian₂) z
          rw [show U1 g.abelian₂ y (sgStar g.abelian₂) = _ from funext (hq _ hyL), thetaTranslation_const_mul,
            add_comm t0] at e1
          have e0 := mul_inv_cancel₀ (cocy_ne_zero g.abelian₂ t0 y)
          simp only at e1 ⊢
          linear_combination (-(c⁻¹ * cocy g.abelian₂ y t0 * (cocy g.abelian₂ t0 y)⁻¹)) * e1 -
            (c⁻¹ * cocy g.abelian₂ y t0 * U1 g.abelian₂ (y + t0) (sgStar g.abelian₂) z) * e0
        rw [e, atU_const_mul g (root_mem (by norm_num) hr) halg0]
        exact integral_mul (integral_C (norm_lamC_root _ (by norm_num) hr).le) h0
      · exact (h3 y ⟨hyL, N, hN0 N hN, hN, hy⟩).1
    · have h1 := (hI.split p cc δ g hAt hp2 (hsp.resolve_left hp2)).2
      have e : (g.phAt (GL3Theta.Xv ()) : MvPowerSeries Unit ℂ_[p]) = g.ph := X_subst g.ph
      rw [e] at h1
      have h3 := integral_mul (integral_of_simeq _ he h1) (key hp2 y N hN hy)
      rwa [← mul_assoc, mul_comm (ePhi1 _ _ _ _), hinv, one_mul] at h3
  refine ⟨fun h => ⟨?_, key h⟩, fun h => ⟨?_, key2 h⟩⟩
  · have := key h 0 1 (Nat.coprime_one_left p) (by simp)
    rwa [thetaTranslation_zero] at this
  · have := key2 h 0 1 (Nat.coprime_one_left p) (by simp)
    rwa [thetaTranslation_zero] at this
end GlobalTheory.ThetaParam
