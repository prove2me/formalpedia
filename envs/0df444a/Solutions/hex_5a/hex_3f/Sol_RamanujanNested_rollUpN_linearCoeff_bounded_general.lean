-- Prove2me | solution 1 for RamanujanNested.rollUpN_linearCoeff_bounded_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:04:47.328527+00:00
-- url     : https://prove2.me/submissions/200b1f0c-429c-43d3-bbe6-ceef8ee776f7

module
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_98.hex_65.Def_RamanujanNested_LinearChainGeneralNthRoot
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) :
    ∀ (d : ℕ) (m N T : ℝ), 0 < m → 2 * m ≤ N → 0 ≤ T → T ≤ N + 1 →
      0 ≤ rollUpN n (linearCoeff m N) T d ∧ rollUpN n (linearCoeff m N) T d ≤ N + 1 := by
  intro d
  induction d with
  | zero =>
    intro m N T _ _ hT0 hTN
    exact ⟨hT0, hTN⟩
  | succ k ih =>
    intro m N T hm hN hT0 hTN
    have hN1 : 2 * m ≤ N + m := by linarith
    have hTN1 : T ≤ (N + m) + 1 := by linarith
    obtain ⟨hlo, hhi⟩ := ih m (N + m) T hm hN1 hT0 hTN1
    have hshift : (fun j => linearCoeff m N (j + 1)) = linearCoeff m (N + m) := by
      funext j
      unfold linearCoeff
      push_cast
      ring
    have ha1 : linearCoeff m N 1 = N - m := by
      unfold linearCoeff
      push_cast
      ring
    have ha1_nonneg : 0 ≤ linearCoeff m N 1 := by
      rw [ha1]; linarith
    have hNp1_pos : (1:ℝ) ≤ N + 1 := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := by
      have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      linarith
    rw [rollUpN_succ, hshift]
    have hradicand_le :
        1 + linearCoeff m N 1 * rollUpN n (linearCoeff m (N + m)) T k ≤ (N + 1) ^ n := by
      rw [ha1]
      have hmul : (N - m) * rollUpN n (linearCoeff m (N + m)) T k ≤ (N - m) * ((N + m) + 1) :=
        mul_le_mul_of_nonneg_left hhi (by linarith)
      have hpow : (N + 1) ^ 2 ≤ (N + 1) ^ n := pow_le_pow_right₀ hNp1_pos hn
      nlinarith [hmul, hpow, hm, hN, sq_nonneg m]
    have hradicand_nonneg :
        0 ≤ 1 + linearCoeff m N 1 * rollUpN n (linearCoeff m (N + m)) T k :=
      add_nonneg zero_le_one (mul_nonneg ha1_nonneg hlo)
    refine ⟨Real.rpow_nonneg hradicand_nonneg _, ?_⟩
    calc (1 + linearCoeff m N 1 * rollUpN n (linearCoeff m (N + m)) T k) ^ (1 / (n : ℝ))
        ≤ ((N + 1) ^ n : ℝ) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hradicand_nonneg hradicand_le (by positivity)
      _ = N + 1 := by
          rw [← Real.rpow_natCast (N + 1) n, ← Real.rpow_mul (by linarith), mul_one_div,
            div_self hn_ne, Real.rpow_one]
end RamanujanNested
