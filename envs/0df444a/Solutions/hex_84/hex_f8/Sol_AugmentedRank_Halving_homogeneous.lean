-- Prove2me | solution 1 for AugmentedRank.Halving.homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:52.930699+00:00
-- url     : https://prove2.me/submissions/d0ff17f6-f0ca-4672-8a5c-3395f5f9d301

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

section
open Finset

namespace AugmentedRank

variable {n : ℕ}

variable (E : Finset (Finset (Fin n)))

variable {E}

lemma PowMem.nsmul {t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) (m : ℕ) :
    PowMem E (m * t) (m • a) := by
  induction m with
  | zero => simpa using powMem_zero (E := E) 0
  | succ m ih => simpa [Nat.succ_mul, add_smul] using ih.add h

end AugmentedRank
end

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}
theorem solution (hH : Halving E) {a : Fin n → ℕ} {m N : ℕ} (_hN : 0 < N)
    (h₁ : PowMem E m a) (h₂ : PowMem E (N * m + 1) (N • a)) : PowMem E (m + 1) a := by
  have key : ∀ e : ℕ, PowMem E (2 ^ e * m + 1) (2 ^ e • a) → PowMem E (m + 1) a := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      intro h
      apply ih
      apply hH
      have h1 : 2 * (2 ^ e * m) + 1 = 2 ^ (e + 1) * m + 1 := by ring
      have h2 : (2 • (2 ^ e • a)) = 2 ^ (e + 1) • a := by rw [smul_smul]; ring_nf
      rw [h1, h2]; exact h
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ N = N + d := ⟨2 ^ N - N, by have := Nat.lt_two_pow_self (n := N); omega⟩
  apply key N
  have := h₂.add (h₁.nsmul d)
  rw [hd, add_smul]
  convert this using 1
  ring
