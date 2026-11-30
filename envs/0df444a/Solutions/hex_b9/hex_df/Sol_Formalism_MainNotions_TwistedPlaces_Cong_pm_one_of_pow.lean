-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.pm_one_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:09:34.013362+00:00
-- url     : https://prove2.me/submissions/37ca831a-21a8-4c1e-ae2a-31117c627dd6

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_47.hex_bc.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong
namespace Formalism.MainNotions.TwistedPlaces.Cong
theorem _root_.solution (K l o : ℕ) (hl : Odd l) (ho : 0 < o)
    (h : (l : ZMod (2 ^ K)) ^ o = 1 ∨ (l : ZMod (2 ^ K)) ^ o = -1) :
    l % 2 ^ (K - padicValNat 2 o) = 1 ∨ l % 2 ^ (K - padicValNat 2 o) = 2 ^ (K - padicValNat 2 o) - 1 := by
  have hlz : Odd (l : ℤ) := by exact_mod_cast hl
  have hint : (2:ℤ) ^ K ∣ (l:ℤ) ^ o - 1 ∨ (2:ℤ) ^ K ∣ (l:ℤ) ^ o + 1 := by
    rcases h with h | h
    · left
      have h0 : (((l:ℤ) ^ o - 1 : ℤ) : ZMod (2 ^ K)) = 0 := by push_cast; rw [h]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ K)).mp h0
      exact_mod_cast this
    · right
      have h0 : (((l:ℤ) ^ o + 1 : ℤ) : ZMod (2 ^ K)) = 0 := by push_cast; rw [h]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ K)).mp h0
      exact_mod_cast this
  have key := pm_int K (l:ℤ) hlz o ho hint
  generalize K - padicValNat 2 o = s at key ⊢
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; right; simp [Nat.mod_one]
  have hN : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hl1 : 1 ≤ l := hl.pos
  rcases key with h1 | h1
  · left
    have h2 : 2 ^ s ∣ l - 1 := by
      have : ((2 ^ s : ℕ) : ℤ) ∣ ((l - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hl1]; push_cast; exact h1
      exact Int.natCast_dvd_natCast.mp this
    have h3 := (Nat.modEq_iff_dvd' hl1).mpr h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega)] at h3
    exact h3.symm
  · right
    have h2 : 2 ^ s ∣ l + 1 := by exact_mod_cast h1
    have hr := Nat.mod_lt l (by omega : 0 < 2 ^ s)
    have h3 : (l % 2 ^ s + 1) % 2 ^ s = 0 := by
      rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd h2
    generalize l % 2 ^ s = r at hr h3 ⊢
    generalize 2 ^ s = N at hr h3 hN ⊢
    by_contra hne
    have hlt : r + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt] at h3
    omega
end Formalism.MainNotions.TwistedPlaces.Cong
