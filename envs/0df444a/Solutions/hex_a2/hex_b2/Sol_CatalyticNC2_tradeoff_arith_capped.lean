-- Prove2me | solution 1 for CatalyticNC2.tradeoff_arith_capped
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:25:35.008222+00:00
-- url     : https://prove2.me/submissions/924ea081-d976-45dc-91ff-385c627ebab6

import Mathlib

/-- Arithmetic for the *capped* branch `b = D` of the catalytic tradeoff.

The main tradeoff assumes `1 ≤ b ≤ D`. When `D < ⌊log₂ n⌋` the instantiation
takes `b := D`; then there is exactly one slab, `L = (D + b - 1)/b = 1`, and the
two logarithmic quantities entering the tradeoff bounds satisfy
`log₂(D+2) ≤ log₂(⌊log₂ n⌋) + 2` (looser than `log₂(D+2) ≤ log₂ b + 2` because
`D < ⌊log₂ n⌋`, and sufficient) and `log₂(D+1+n) ≤ log₂ n + 1`. The hypotheses
also force `a ≥ 1`, hence `1 ≤ a·D`. The uncapped branch `b = ⌊log₂ n⌋` is the
companion theorem `CatalyticNC2.tradeoff_arith` (Proved).

Scope: parameter arithmetic only; no complexity statement is proved. The lemma
is non-vacuous for every `a ≥ 1` (witness `n = 8`, `D = 1`) and vacuous at
`a = 0`; it excludes `D = 0`, an edge case the tradeoff cannot take with
`b ≥ 1` and which needs a separate argument. -/
theorem solution (a n D : ℕ) (hn : 8 ≤ n) (hD : D ≤ a * Nat.log 2 n ^ 2)
    (hD1 : 1 ≤ D) (hDb : D < Nat.log 2 n) :
    let b := D
    let L := (D + b - 1) / b
    L = 1 ∧ Nat.log 2 (b + 2) ≤ Nat.log 2 (Nat.log 2 n) + 2 ∧
      1 ≤ a * b ∧ Nat.log 2 (b + 1 + n) ≤ Nat.log 2 n + 1 := by
  dsimp only
  have hb3 : 3 ≤ Nat.log 2 n := by
    have h : 2 ^ 3 ≤ n := by simpa using hn
    exact Nat.le_log_of_pow_le (by norm_num) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- L = 1
    show (D + D - 1) / D = 1
    have hD0 : 0 < D := hD1
    have hge : 1 ≤ (D + D - 1) / D := by
      rw [Nat.le_div_iff_mul_le hD0]
      omega
    have hlt : (D + D - 1) / D < 2 := by
      rw [Nat.div_lt_iff_lt_mul hD0]
      omega
    omega
  · -- log₂ (D + 2) ≤ lam + 2
    have hDb2 : D + 2 ≤ Nat.log 2 n + 1 := by omega
    have hle : D + 2 ≤ Nat.log 2 n * 2 := by omega
    have hmono : Nat.log 2 (D + 2) ≤ Nat.log 2 (Nat.log 2 n * 2) :=
      Nat.log_mono_right hle
    have h2 : Nat.log 2 (Nat.log 2 n * 2) = Nat.log 2 (Nat.log 2 n) + 1 :=
      Nat.log_mul_base (by norm_num) (by omega)
    omega
  · -- 1 ≤ a * D
    have ha : 1 ≤ a := by
      by_contra h
      have h0 : a = 0 := by omega
      rw [h0] at hD
      simp at hD
      omega
    have : 1 * 1 ≤ a * D := Nat.mul_le_mul ha hD1
    simpa using this
  · -- log₂ (D + 1 + n) ≤ b + 1
    have hb_lt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    have hle : D + 1 + n ≤ n * 2 := by omega
    have hmono : Nat.log 2 (D + 1 + n) ≤ Nat.log 2 (n * 2) :=
      Nat.log_mono_right hle
    have h2 : Nat.log 2 (n * 2) = Nat.log 2 n + 1 :=
      Nat.log_mul_base (by norm_num) (by omega)
    omega