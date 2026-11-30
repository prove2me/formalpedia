-- Prove2me | solution 1 for RamanujanNested.altSum_shift_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:53:41.141001+00:00
-- url     : https://prove2.me/submissions/4053b0a6-f6ba-4a50-866e-75d999752a6d

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_c3.hex_95.Thm_RamanujanNested_altSum_identity

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 2 ≤ x) :
    (1 : ℝ) ≤ (-1 : ℝ) ^ n + altSum n x := by
  have hxp1_pos : (0 : ℝ) < x + 1 := by linarith
  have hid : altSum n x * (x + 1) = x ^ n - (-1 : ℝ) ^ n := altSum_identity n x
  rcases Nat.even_or_odd n with he | ho
  · have hsign : (-1 : ℝ) ^ n = 1 := he.neg_one_pow
    have hxn_ge1 : (1 : ℝ) ≤ x ^ n := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ x) n
      rwa [one_pow] at h
    have hgoal : (0 : ℝ) * (x + 1) ≤ altSum n x * (x + 1) := by
      rw [hid, hsign]; nlinarith [hxn_ge1]
    have hres := le_of_mul_le_mul_right hgoal hxp1_pos
    rw [hsign]; linarith [hres]
  · have hsign : (-1 : ℝ) ^ n = -1 := ho.neg_one_pow
    have hn3 : 3 ≤ n := by obtain ⟨m, hm⟩ := ho; omega
    have hx3 : x ^ 3 ≤ x ^ n := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ x) hn3
    have hcube : (2 : ℝ) * x + 1 ≤ x ^ 3 := by
      have key : (0 : ℝ) ≤ (x - 2) * (x ^ 2 + 2 * x) := by
        apply mul_nonneg
        · linarith
        · nlinarith
      nlinarith [key]
    have hgoal : (2 : ℝ) * (x + 1) ≤ altSum n x * (x + 1) := by
      rw [hid, hsign]; nlinarith [hx3, hcube]
    have hres := le_of_mul_le_mul_right hgoal hxp1_pos
    rw [hsign]; linarith [hres]
end RamanujanNested
