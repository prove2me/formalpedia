-- Prove2me | solution 2 for GlobalTheory.LawDer.MonoIter.constantCoeff_iterate_invDer_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:54.672922+00:00
-- url     : https://prove2.me/submissions/b9e12a42-bb31-4fc8-9488-f5de9614350a

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLtStatement
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawLeibnizStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
import Theorems.hex_16.hex_c3.Thm_GlobalTheory_LawDer_MonoIter_degree_tsub
import Theorems.hex_2e.hex_55.Thm_GlobalTheory_LawDer_MonoIter_invDer_monomial
import Theorems.hex_ac.hex_b9.Thm_GlobalTheory_LawDer_MonoIter_iterate_order
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_7c.hex_db.Thm_GlobalTheory_T_invariantDerivationFormalGroupLaw_isLinear
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LawDer GlobalTheory.LawDer.MonoIter
namespace GlobalTheory.LawDer.MonoIter
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ)
    (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) →
    op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ => 0) = (fun i => X i) →
    (∀ i, swap (μ i) = μ i) → ∀ (u : Fin d → R) (α : Fin d →₀ ℕ),
    constantCoeff ((invDer μ u)^[α.degree] (monomial α (1 : R))) =
      (α.degree.factorial : R) * ∏ i, u i ^ α i := by
  intro R _ d μ hc hunit hswap u
  obtain ⟨hadd, hsmul, hC⟩ := GlobalTheory.T.invariantDerivationFormalGroupLaw_isLinear R d μ hc u
  let L : Module.End R (MvPowerSeries (Fin d) R) :=
    { toFun := invDer μ u, map_add' := hadd, map_smul' := hsmul }
  have hL : ∀ (k : ℕ) (F : MvPowerSeries (Fin d) R), (invDer μ u)^[k] F = (L ^ k) F :=
    fun k F => (Module.End.pow_apply L k F).symm
  suffices h : ∀ (n : ℕ) (α : Fin d →₀ ℕ), α.degree = n →
      constantCoeff ((invDer μ u)^[n] (monomial α (1 : R))) = (n.factorial : R) * ∏ i, u i ^ α i from
    fun α => h _ α rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hα
    subst this
    simp [monomial_zero_eq_C_apply]
  | succ n ih =>
    intro α hα
    obtain ⟨G, hG, hD⟩ := invDer_monomial μ hc hunit hswap u (n + 1) α hα
    have hG0 : constantCoeff ((invDer μ u)^[n] G) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact iterate_order μ hc u n 1 G (fun β hβ => hG β (by omega)) 0 (by simp)
    have hterm : ∀ j, constantCoeff ((invDer μ u)^[n]
        (((α j : R) * u j) • monomial (α - Finsupp.single j 1) (1 : R))) =
        (α j : R) * ((n.factorial : R) * ∏ i, u i ^ α i) := by
      intro j
      rw [hL, map_smul, ← hL, smul_eq_C_mul, map_mul, constantCoeff_C]
      by_cases h0 : α j = 0
      · simp [h0]
      · have hle' : Finsupp.single j 1 ≤ α :=
          Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
        have hdeg : (α - Finsupp.single j 1).degree = n := by
          rw [degree_tsub hle', Finsupp.degree_single, hα]
          rfl
        rw [ih _ hdeg]
        have hp : ∏ i, u i ^ α i = u j * ∏ i, u i ^ (α - Finsupp.single j 1 : Fin d →₀ ℕ) i := by
          conv_lhs => rw [← tsub_add_cancel_of_le hle']
          simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
          rw [mul_comm]
          congr 1
          rw [Finset.prod_eq_single j]
          · simp
          · intro b _ hb
            simp [Finsupp.single_apply, Ne.symm hb]
          · simp
        rw [hp]
        ring
    rw [Function.iterate_succ_apply, hD, hL, map_add, map_sum, ← hL, map_add, map_sum]
    simp only [← hL]
    rw [hG0, add_zero, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul]
    have hs : (∑ j, (α j : R)) = ((n + 1 : ℕ) : R) := by
      rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum, hα]
    rw [hs, Nat.factorial_succ]
    push_cast
    ring
end GlobalTheory.LawDer.MonoIter
