-- Prove2me | solution 1 for RamanujanNested.rollUpN_linearCoeff_bounded_tight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:15:56.483373+00:00
-- url     : https://prove2.me/submissions/48618c83-6b4f-4638-b4c7-33d931762fca

module
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_2b.hex_ad.Def_RamanujanNested_LinearChainTightNthRoot
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ
public import Theorems.hex_6a.hex_ad.Thm_RamanujanNested_tightShift_nonneg
public import Theorems.hex_4a.hex_43.Thm_RamanujanNested_tightShift_seed_le
public import Theorems.hex_97.hex_27.Thm_RamanujanNested_tightShift_sq_eq


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) :
    ∀ (d : ℕ) (m N T : ℝ), 0 < m → m ≤ 1 → 2 * m ≤ N → 0 ≤ T → T ≤ N + tightShift m →
      0 ≤ rollUpN n (linearCoeff m N) T d ∧
        rollUpN n (linearCoeff m N) T d ≤ N + tightShift m := by
  intro d
  induction d with
  | zero =>
    intro m N T _ _ _ hT0 hTN
    exact ⟨hT0, hTN⟩
  | succ k ih =>
    intro m N T hm hm1 hN hT0 hTN
    have hN1 : 2 * m ≤ N + m := by linarith
    have hTN1 : T ≤ (N + m) + tightShift m := by linarith
    obtain ⟨hlo, hhi⟩ := ih m (N + m) T hm hm1 hN1 hT0 hTN1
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
    have hs_eq := tightShift_sq_eq m
    have hs_nonneg := tightShift_nonneg hm1
    have hNs_ge1 : (1:ℝ) ≤ N + tightShift m := by
      have := tightShift_seed_le hm hm1
      linarith
    have hn_ne : (n : ℝ) ≠ 0 := by
      have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      linarith
    rw [rollUpN_succ, hshift]
    have hradicand_le :
        1 + linearCoeff m N 1 * rollUpN n (linearCoeff m (N + m)) T k ≤
          (N + tightShift m) ^ n := by
      rw [ha1]
      have hmul : (N - m) * rollUpN n (linearCoeff m (N + m)) T k ≤
          (N - m) * ((N + m) + tightShift m) :=
        mul_le_mul_of_nonneg_left hhi (by linarith)
      have hkey : (N + tightShift m) ^ 2 -
          (1 + (N - m) * ((N + m) + tightShift m)) = (tightShift m) * (N - 2 * m) := by
        linear_combination hs_eq
      have hprod_nonneg : 0 ≤ (tightShift m) * (N - 2 * m) :=
        mul_nonneg hs_nonneg (by linarith)
      have hceil_ineq2 :
          1 + (N - m) * ((N + m) + tightShift m) ≤ (N + tightShift m) ^ 2 := by
        linarith [hkey, hprod_nonneg]
      have hpow : (N + tightShift m) ^ 2 ≤ (N + tightShift m) ^ n :=
        pow_le_pow_right₀ hNs_ge1 hn
      linarith [hmul, hceil_ineq2, hpow]
    have hradicand_nonneg :
        0 ≤ 1 + linearCoeff m N 1 * rollUpN n (linearCoeff m (N + m)) T k :=
      add_nonneg zero_le_one (mul_nonneg ha1_nonneg hlo)
    refine ⟨Real.rpow_nonneg hradicand_nonneg _, ?_⟩
    calc (1 + linearCoeff m N 1 * rollUpN n (linearCoeff m (N + m)) T k) ^ (1 / (n : ℝ))
        ≤ ((N + tightShift m) ^ n : ℝ) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hradicand_nonneg hradicand_le (by positivity)
      _ = N + tightShift m := by
          rw [← Real.rpow_natCast (N + tightShift m) n, ← Real.rpow_mul (by linarith),
            mul_one_div, div_self hn_ne, Real.rpow_one]
end RamanujanNested
