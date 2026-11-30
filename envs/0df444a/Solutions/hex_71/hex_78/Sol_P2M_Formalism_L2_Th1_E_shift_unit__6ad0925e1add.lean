-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_E_shift_unit__6ad0925e1add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:19.135819+00:00
-- url     : https://prove2.me/submissions/f440477a-c71e-4a1d-8ec3-df09ba9b134b

import Definitions.hex_d0.hex_ec.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementS
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_97.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Taylor0ConstMul
import Definitions.hex_c2.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_OneLtNormXOfInKernel
import Theorems.hex_a3.hex_a8.Thm_Formalism_L2_Th1_E_Shift_norm_cc_of_unitAt
import Theorems.hex_95.hex_5e.Thm_Formalism_L2_Th1_E_Shift_tele
import Theorems.hex_47.hex_bf.Thm_Formalism_L2_Th1_E_Shift_card_kill
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_29.hex_bd.Thm_Formalism_L2_Th1_A_ZSer_log_one
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_d3.hex_a7.Thm_Formalism_L2_Th1_D_Pair_log_mul
import Theorems.hex_8d.hex_fd.Thm_Formalism_L2_Th1_E_Main_norm_natCast_of_dvd
import Theorems.hex_91.hex_b2.Thm_Formalism_L2_Th1_E_facShape
import Theorems.hex_c1.hex_fc.Thm_Formalism_L2_Th1_E_parSumTwo
import Theorems.hex_36.hex_99.Thm_Formalism_L2_Th1_E_unitAtRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Shift
namespace Formalism.L2.Th1.E
theorem _root_.solution : ShiftUnit := by
  intro K _ _ _ W hW A _ hcard S hSA hAint hSint H c hsys
  obtain ⟨hH0, hc0, hid⟩ := hsys
  obtain ⟨-, -, -, -, uC⟩ := unitAtRules K
  have hS0 : ∀ P ∈ A, P + S ≠ 0 := by
    intro P hP h
    apply hSA
    have : S = -P := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    rw [this]
    exact A.neg_mem hP
  have hfac : ∀ P ∈ A, ∀ Q ∈ A, Q ≠ 0 → UnitAt 0 (C (px W Q) - xT W (P + S)) := by
    intro P hP Q hQ hQ0
    have e1 : P + S + Q = (P + Q) + S := by abel
    have e2 : P + S - Q = (P - Q) + S := by abel
    refine (facShape K W hW (P + S) Q (hS0 P hP) hQ0 (hSint P hP).1 (hSint P hP).2
      (hAint Q hQ hQ0).1 (hAint Q hQ hQ0).2 ?_ ?_).1 ?_ ?_
    · intro _; rw [e1]; exact (hSint _ (A.add_mem hP hQ)).1
    · intro _; rw [e2]; exact (hSint _ (A.sub_mem hP hQ)).1
    · rw [e1]; exact hS0 _ (A.add_mem hP hQ)
    · rw [e2]; exact hS0 _ (A.sub_mem hP hQ)

  have hcc : ∀ P ∈ A, ∀ Q ∈ A, Q ≠ 0 → ∃ b : K, ‖b‖ = 1 ∧
      constantCoeff (H (P + Q)) * constantCoeff (H (P - Q)) =
        b * c Q ^ 2 * constantCoeff (H P) ^ 2 := by
    intro P hP Q hQ hQ0
    obtain ⟨ρ, hρ, h⟩ := hid P hP Q hQ hQ0
    refine ⟨ρ * constantCoeff (C (px W Q) - xT W (P + S)), ?_, ?_⟩
    · rw [norm_mul, hρ, norm_cc_of_unitAt (hfac P hP Q hQ hQ0), one_mul]
    · have := congrArg constantCoeff h
      rw [map_mul, map_mul, map_mul, map_pow, constantCoeff_C] at this
      rw [this]; ring
  have hne : ∀ P ∈ A, constantCoeff (H P) ≠ 0 := by
    intro P hP
    by_cases hP0 : P = 0
    · rw [hP0, hH0.1]; exact one_ne_zero
    · obtain ⟨b, hb, h⟩ := hcc 0 A.zero_mem P hP hP0
      rw [zero_add, hH0.1] at h
      intro h'
      rw [h', zero_mul] at h
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      exact mul_ne_zero (mul_ne_zero hb0 (pow_ne_zero 2 (hc0 P hP hP0))) (by simp) h.symm

  have hone : ∀ t ∈ A, OneUnit (C (constantCoeff (H t))⁻¹ * H t) := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0, hH0.1]; simpa using hH0
    · have hdvd : addOrderOf t ∣ Nat.card A := addOrderOf_dvd_of_nsmul_eq_zero (card_kill A t ht)
      have hn0 : addOrderOf t ≠ 0 := by
        intro h
        rw [h] at hdvd
        exact Nat.card_pos.ne' (Nat.eq_zero_of_zero_dvd hdvd)
      obtain ⟨n, hn⟩ : ∃ n, addOrderOf t = n + 1 := Nat.exists_eq_succ_of_ne_zero hn0
      have hnn : ‖((n + 1 : ℕ) : K)‖ = 1 := hn ▸ Main.norm_natCast_of_dvd hdvd hcard
      choose ρ hρ hρid using fun j : ℕ => hid (j • t) (A.nsmul_mem ht j) t ht ht0
      have h := tele (fun j => H (j • t))
        (fun j => C (ρ j) * (C (px W t) - xT W (j • t + S))) (c t) n hnn
        (by simpa using hH0)
        (by rw [← hn, addOrderOf_nsmul_eq_zero, zero_nsmul])
        (fun j => hne _ (A.nsmul_mem ht j))
        (fun j => uC 0 _ _ (hρ j) (hfac _ (A.nsmul_mem ht j) t ht ht0))
        (by
          intro j
          have h := hρid (j + 1)
          have e1 : (j + 1) • t + t = (j + 2) • t := by rw [← succ_nsmul]
          have e2 : (j + 1) • t - t = j • t := by rw [succ_nsmul]; abel
          rw [e1, e2] at h
          rw [h, map_mul]; ring)
      simpa using h

  have hpar := parSumTwo A (fun P => Real.log ‖constantCoeff (H (P : W.toAffine.Point))‖)
    (fun Q => Real.log ‖c (Q : W.toAffine.Point)‖) (by
      rintro ⟨P, hP⟩ ⟨Q, hQ⟩ hQ0
      have hQ0' : Q ≠ 0 := fun h => hQ0 (Subtype.ext h)
      obtain ⟨b, hb, h⟩ := hcc P hP Q hQ hQ0'
      have hl := congrArg (fun z => Real.log ‖z‖) h
      simp only [norm_mul, norm_pow, hb, one_mul] at hl
      rw [Real.log_mul (norm_ne_zero_iff.mpr (hne _ (A.add_mem hP hQ)))
          (norm_ne_zero_iff.mpr (hne _ (A.sub_mem hP hQ))),
        Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (hc0 Q hQ hQ0')))
          (pow_ne_zero _ (norm_ne_zero_iff.mpr (hne P hP))), Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub]
      linarith)
  obtain ⟨hm, hM⟩ := hpar
  refine ⟨fun Q hQ hQ0 => ?_, fun P hP => ⟨?_, hone P hP⟩⟩
  · have := hm ⟨Q, hQ⟩ (fun h => hQ0 (congrArg Subtype.val h))
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr (hc0 Q hQ hQ0)) this
  · have := hM ⟨P, hP⟩
    simp only [AddSubgroup.coe_zero, hH0.1, norm_one, Real.log_one] at this
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr (hne P hP)) this
end Formalism.L2.Th1.E
