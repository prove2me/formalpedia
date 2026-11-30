-- Prove2me | solution 1 for RamanujanNested.rollUpN_geomBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:35.179172+00:00
-- url     : https://prove2.me/submissions/e8fef5f7-0a8e-4ed0-abf4-8bf3a8a9e1a3

module
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_a5.hex_61.Def_RamanujanNested_PrimeChainNthRoot
public import Theorems.hex_54.hex_4f.Thm_RamanujanNested_one_le_pow_of_one_lt
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) {r A : ℝ} (hr : 1 < r) (hA : 0 ≤ A)
    (hAr : 1 ≤ A * (A - r ^ 2)) :
    ∀ (d i : ℕ) (b : ℕ → ℝ) (T : ℝ),
      (∀ k, 0 ≤ b k) → (∀ k, b k ≤ r ^ (i + k)) → 0 ≤ T → T ≤ A * r ^ i →
      0 ≤ rollUpN n b T d ∧ rollUpN n b T d ≤ A * r ^ i := by
  have hA_gt : r ^ 2 < A := by
    by_contra h
    replace h := not_lt.mp h
    have : A * (A - r ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA (by linarith)
    linarith [hAr]
  have hr2_gt1 : (1:ℝ) < r ^ 2 := by nlinarith [hr, sq_nonneg (r - 1)]
  have hA_gt1 : (1:ℝ) < A := by linarith [hA_gt, hr2_gt1]
  intro d
  induction d with
  | zero =>
    intro i b T _ _ hT0 hTle
    exact ⟨hT0, hTle⟩
  | succ k ih =>
    intro i b T hb_nonneg hb_le hT0 hTle
    have hri_pos : (0 : ℝ) < r ^ i := pow_pos (by linarith : (0 : ℝ) < r) i
    have hpow_mono : r ^ i ≤ r ^ (i + 1) := by
      rw [pow_succ]
      nlinarith [mul_pos hri_pos (show (0 : ℝ) < r - 1 by linarith)]
    have hTle' : T ≤ A * r ^ (i + 1) := by
      have hAmono : A * r ^ i ≤ A * r ^ (i + 1) := mul_le_mul_of_nonneg_left hpow_mono hA
      linarith
    have hshift_nonneg : ∀ k, 0 ≤ (fun k => b (k + 1)) k := fun k => hb_nonneg (k + 1)
    have hshift_le : ∀ k, (fun k => b (k + 1)) k ≤ r ^ (i + 1 + k) := by
      intro k
      have h := hb_le (k + 1)
      have heq : i + (k + 1) = i + 1 + k := by ring
      rwa [heq] at h
    obtain ⟨hlo, hhi⟩ := ih (i + 1) (fun k => b (k + 1)) T hshift_nonneg hshift_le hT0 hTle'
    have hb1_le : b 1 ≤ r ^ (i + 1) := hb_le 1
    have hb1_nonneg : 0 ≤ b 1 := hb_nonneg 1
    have hri1_nonneg : (0 : ℝ) ≤ r ^ (i + 1) :=
      le_of_lt (pow_pos (by linarith : (0 : ℝ) < r) (i + 1))
    have hY1 : (1 : ℝ) ≤ r ^ i * r ^ i := by
      have hri : (1 : ℝ) ≤ r ^ i := one_le_pow_of_one_lt hr i
      nlinarith [hri]
    have hrad_le2 : 1 + b 1 * rollUpN n (fun k => b (k + 1)) T k ≤ (A * r ^ i) ^ 2 := by
      have hstep1 : b 1 * rollUpN n (fun k => b (k + 1)) T k ≤ r ^ (i + 1) * (A * r ^ (i + 1)) :=
        mul_le_mul hb1_le hhi hlo hri1_nonneg
      have hRHS_eq : r ^ (i + 1) * (A * r ^ (i + 1)) = A * r ^ 2 * (r ^ i * r ^ i) := by
        have e1 : r ^ (i + 1) = r ^ i * r := pow_succ r i
        rw [e1]; ring
      have hgoalRHS_eq : (A * r ^ i) ^ 2 = A ^ 2 * (r ^ i * r ^ i) := by ring
      have hkey : (1 : ℝ) ≤ A * (A - r ^ 2) * (r ^ i * r ^ i) := by
        have hb : (0 : ℝ) ≤ A * (A - r ^ 2) := by linarith [hAr]
        nlinarith [mul_le_mul hAr hY1 (by norm_num : (0 : ℝ) ≤ 1) hb]
      have hexpand : A * (A - r ^ 2) * (r ^ i * r ^ i) =
          A ^ 2 * (r ^ i * r ^ i) - A * r ^ 2 * (r ^ i * r ^ i) := by ring
      rw [hRHS_eq] at hstep1
      rw [hgoalRHS_eq]
      linarith [hstep1, hkey, hexpand]
    have hrip_ge1 : (1:ℝ) ≤ r ^ i := one_le_pow_of_one_lt hr i
    have hAri_ge1 : (1:ℝ) ≤ A * r ^ i := by
      have h1 : (1:ℝ) * r ^ i ≤ A * r ^ i :=
        mul_le_mul_of_nonneg_right hA_gt1.le (by linarith [hrip_ge1])
      linarith [h1, hrip_ge1]
    have hpow_n : (A * r ^ i) ^ 2 ≤ (A * r ^ i) ^ n := pow_le_pow_right₀ hAri_ge1 hn
    have hrad_le : 1 + b 1 * rollUpN n (fun k => b (k + 1)) T k ≤ (A * r ^ i) ^ n := by
      linarith [hrad_le2, hpow_n]
    have hn_ne : (n : ℝ) ≠ 0 := by
      have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      linarith
    have hradicand_nonneg : 0 ≤ 1 + b 1 * rollUpN n (fun k => b (k + 1)) T k :=
      add_nonneg zero_le_one (mul_nonneg hb1_nonneg hlo)
    rw [rollUpN_succ]
    refine ⟨Real.rpow_nonneg hradicand_nonneg _, ?_⟩
    calc (1 + b 1 * rollUpN n (fun k => b (k + 1)) T k) ^ (1 / (n : ℝ))
        ≤ ((A * r ^ i) ^ n : ℝ) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hradicand_nonneg hrad_le (by positivity)
      _ = A * r ^ i := by
          rw [← Real.rpow_natCast (A * r ^ i) n, ← Real.rpow_mul (by positivity),
            mul_one_div, div_self hn_ne, Real.rpow_one]
end RamanujanNested
