-- Prove2me | solution 1 for Formalism.ExponentWindows.pred_of_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:48:48.9358+00:00
-- url     : https://prove2.me/submissions/8dabd950-8621-477b-8dfc-2839d6d67259

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Theorems.hex_19.hex_43.Thm_Formalism_ExponentWindows_range_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution [NeZero n] (hj : 1 ≤ j) (b : ZMod n) (x : ℕ → ℕ) (hx0 : x 0 = 0)
    (hstep : ∀ m, x m + j ≤ x (m + 1) ∧ x (m + 1) ≤ x m + 3 * j + 1) (M : ℕ)
    (hM : ∀ m, x (m + M) = x m + n) (S : Finset (ZMod n))
    (hS : ∀ c, c ∈ S ↔ ∃ m, c = b + (x m : ZMod n)) (c : ZMod n) (hc : c ∈ S) :
    ∃ d : ℕ, j ≤ d ∧ d ≤ 3 * j + 1 ∧ c - (d : ZMod n) ∈ S ∧
      ∀ k : ℕ, 1 ≤ k → k < d → c - (k : ZMod n) ∉ S := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmono : StrictMono x := strictMono_nat_of_lt_succ (fun m => by have := (hstep m).1; omega)
  obtain ⟨m, rfl⟩ := (hS c).mp hc
  have hMpos : M ≠ 0 := by
    intro h; have := hM 0; simp only [h, add_zero] at this; omega
  obtain ⟨p, hp⟩ : ∃ p, m + M = p + 1 := ⟨m + M - 1, by omega⟩
  have hcast : (x m : ZMod n) = (x (p + 1) : ZMod n) := by
    rw [← hp, hM]; push_cast; simp
  have hle : x p ≤ x (p + 1) := (hstep p).1.trans' (Nat.le_add_right _ _)
  refine ⟨x (p + 1) - x p, by have := (hstep p).1; omega, by have := (hstep p).2; omega, ?_, ?_⟩
  · rw [hS]
    refine ⟨p, ?_⟩
    rw [hcast, Nat.cast_sub hle]; ring
  · intro k hk1 hk2 hk
    obtain ⟨m'', hm''⟩ := (hS _).mp hk
    have hkle : k ≤ x (p + 1) := by omega
    have h1 : ((x (p + 1) - k : ℕ) : ZMod n) = (x m'' : ZMod n) := by
      rw [Nat.cast_sub hkle, ← hcast]
      linear_combination hm''
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    have h2 : ∃ m3, x m3 = (x m'') % n := (range_mod x hmono hx0 M hM _).mp ⟨m'', rfl⟩
    rw [← h1] at h2
    obtain ⟨m3, hm3⟩ := (range_mod x hmono hx0 M hM _).mpr h2
    have h3 : x p < x m3 := by omega
    have h4 : x m3 < x (p + 1) := by omega
    rw [hmono.lt_iff_lt] at h3 h4
    omega
end Formalism.ExponentWindows
