-- Prove2me | solution 1 for RamanujanNested.chainS_satisfies_recursion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:03:29.969905+00:00
-- url     : https://prove2.me/submissions/6d97d38f-ac58-4acb-a6c5-6a56a43217c8

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_c3.hex_95.Thm_RamanujanNested_altSum_identity

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (N k : ℕ) (hN : 2 ≤ N) :
    chainClosedFormS N k =
      ((-1 : ℝ) ^ n + altSum n (chainClosedFormS N k) * chainClosedFormS N (k + 1)) ^
        (1 / (n : ℝ)) := by
  have hx_nonneg : 0 ≤ chainClosedFormS N k := by
    unfold chainClosedFormS
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hsucc : chainClosedFormS N (k + 1) = chainClosedFormS N k + 1 := by
    unfold chainClosedFormS; push_cast; ring
  rw [hsucc]
  have hid := altSum_identity n (chainClosedFormS N k)
  have hradicand : (-1 : ℝ) ^ n + altSum n (chainClosedFormS N k) * (chainClosedFormS N k + 1) =
      (chainClosedFormS N k) ^ n := by linarith [hid]
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hpow_inv : (chainClosedFormS N k ^ n : ℝ) ^ (1 / (n : ℝ)) = chainClosedFormS N k := by
    rw [← Real.rpow_natCast (chainClosedFormS N k) n, ← Real.rpow_mul hx_nonneg, mul_one_div,
      div_self hn_ne, Real.rpow_one]
  rw [hradicand, hpow_inv]
end RamanujanNested
