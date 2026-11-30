-- Prove2me | solution 1 for GlobalTheory.EX.auxiliary_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:11:36.27246+00:00
-- url     : https://prove2.me/submissions/a994be9e-47ea-4662-94bc-b29184acb9da

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimesInProgressionBounded
import Theorems.hex_18.hex_2c.Thm_GlobalTheory_EX_lt_of_prime_mod_eq_one
import Theorems.hex_fe.hex_1a.Thm_GlobalTheory_EX_mod_eq_one_of_mod_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution : SmallPrimeOne → ∃ C8 : ℝ, 1 ≤ C8 ∧ ∀ N : ℕ, 30 ≤ N → ∃ p p' q0 : ℕ, p.Prime ∧ p'.Prime ∧ q0.Prime ∧ p ≠ p' ∧ q0 ≠ p ∧ q0 ≠ p' ∧ p % (15 * N) = 1 ∧ p' % (15 * N) = 1 ∧ q0 % N = 1 ∧ (p : ℝ) ≤ (N : ℝ) ^ C8 ∧ (p' : ℝ) ≤ (N : ℝ) ^ C8 ∧ (q0 : ℝ) ≤ (N : ℝ) ^ C8 := by
  rintro ⟨A, hA, hS⟩
  have hA0 : 0 ≤ A := by linarith
  refine ⟨(2 + 2 * A + (2 + 2 * A) * A) * A, by nlinarith [mul_nonneg hA0 hA0, mul_nonneg hA0 (mul_nonneg hA0 hA0)], ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have key : ∀ (M : ℕ) (e : ℝ), 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ e →
      ∃ p : ℕ, p.Prime ∧ p % M = 1 ∧ (p : ℝ) ≤ (N : ℝ) ^ (e * A) := by
    intro M e hM hMe
    obtain ⟨p, hp, hpm, hple⟩ := hS M hM
    refine ⟨p, hp, hpm, hple.trans ?_⟩
    rw [Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hMe hA0
  have h15 : ((15 * N : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    have : (30 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.rpow_two]; push_cast; nlinarith
  have hM1 : 2 ≤ 15 * N := by omega
  obtain ⟨p, hp, hpm, hple⟩ := key (15 * N) 2 hM1 h15
  have hM2 : 2 ≤ 15 * N * p := hM1.trans (Nat.le_mul_of_pos_right _ hp.pos)
  have hb2 : ((15 * N * p : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 + 2 * A) := by
    rw [Real.rpow_add hN0, Nat.cast_mul (15 * N) p]
    exact mul_le_mul h15 hple (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _)
  obtain ⟨p', hp', hpm', hple'⟩ := key (15 * N * p) _ hM2 hb2
  have hM3 : 2 ≤ 15 * N * p * p' := hM2.trans (Nat.le_mul_of_pos_right _ hp'.pos)
  have hb3 : ((15 * N * p * p' : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 + 2 * A + (2 + 2 * A) * A) := by
    rw [Real.rpow_add hN0, Nat.cast_mul (15 * N * p) p']
    exact mul_le_mul hb2 hple' (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _)
  obtain ⟨q, hq, hqm, hqle⟩ := key (15 * N * p * p') _ hM3 hb3
  have l1 : 15 * N * p < p' := lt_of_prime_mod_eq_one hp' hpm' (by omega)
  have l2 : 15 * N * p * p' < q := lt_of_prime_mod_eq_one hq hqm (by omega)
  have l3 : p ≤ 15 * N * p := Nat.le_mul_of_pos_left _ (by omega)
  have l4 : p' ≤ 15 * N * p * p' := Nat.le_mul_of_pos_left _ (by omega)
  have hAA := mul_nonneg hA0 hA0
  have hAAA := mul_nonneg hA0 hAA
  refine ⟨p, p', q, hp, hp', hq, by omega, by omega, by omega, hpm,
    mod_eq_one_of_mod_mul hpm' (by omega), ?_, ?_, ?_, hqle⟩
  · have : 15 * N * p * p' = N * (15 * p * p') := by ring
    rw [this] at hqm
    exact mod_eq_one_of_mod_mul hqm (by omega)
  · exact hple.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith))
  · exact hple'.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith))
end GlobalTheory.EX
