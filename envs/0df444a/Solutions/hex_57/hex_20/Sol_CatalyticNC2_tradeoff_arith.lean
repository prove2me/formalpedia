-- Prove2me | solution 1 for CatalyticNC2.tradeoff_arith
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:12:05.232765+00:00
-- url     : https://prove2.me/submissions/ce88e6bf-71cb-45ee-86d6-4108607a9555

import Mathlib

/-- Arithmetic for the uncapped slab width `b = ⌊log₂ n⌋` in the catalytic
tradeoff (the `b = Θ(log n)` choice behind Theorem 2 of
"NC2 is in Almost Catalytic Logspace").

For parameters `(a, n, D)` with `n ≥ 8` and `D ≤ a·b²`, let
`b = ⌊log₂ n⌋`, `L = ⌈D/b⌉ = (D + b - 1)/b`, and `lam = ⌊log₂ b⌋`. Then:
`3 ≤ b ≤ n`, `lam ≥ 1`, `L ≤ a·b`, `log₂(b + 2) ≤ lam + 2`, and
`log₂(b + 1 + n) ≤ b + 1` — the last because `unary b` has length `b + 1`
and `encode` has length `n`.

Scope. This is the arithmetic for the *uncapped* branch `b = ⌊log₂ n⌋`; the
main tradeoff additionally requires `1 ≤ b ≤ D`, so `D < b` needs a separate
branch (e.g. `b := D`), and the input-format simulator and the exact
catalytic-tape-length matching are separate obligations. The lemma supplies
only the `b`/`L`/`lam` arithmetic and proves no complexity statement. -/
theorem solution (a n D : ℕ) (hn : 8 ≤ n) (hD : D ≤ a * Nat.log 2 n ^ 2) :
    let b := Nat.log 2 n
    let L := (D + b - 1) / b
    let lam := Nat.log 2 b
    3 ≤ b ∧ b ≤ n ∧ 1 ≤ lam ∧ L ≤ a * b ∧
      Nat.log 2 (b + 2) ≤ lam + 2 ∧ Nat.log 2 (b + 1 + n) ≤ b + 1 := by
  dsimp only
  have hb3 : 3 ≤ Nat.log 2 n := by
    have h : 2 ^ 3 ≤ n := by simpa using hn
    exact Nat.le_log_of_pow_le (by norm_num) h
  have hb0 : 0 < Nat.log 2 n := by omega
  have hbn : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  refine ⟨hb3, hbn, ?_, ?_, ?_, ?_⟩
  · -- 1 ≤ lam
    have h : 2 ^ 1 ≤ Nat.log 2 n := by omega
    exact Nat.le_log_of_pow_le (by norm_num) h
  · -- L ≤ a * b
    have hX : D + Nat.log 2 n - 1 < (a * Nat.log 2 n + 1) * Nat.log 2 n := by
      rw [Nat.add_sub_assoc (by omega : 1 ≤ Nat.log 2 n)]
      have hp : a * Nat.log 2 n ^ 2 = a * Nat.log 2 n * Nat.log 2 n := by ring
      rw [hp] at hD
      have expand : (a * Nat.log 2 n + 1) * Nat.log 2 n =
          a * Nat.log 2 n * Nat.log 2 n + Nat.log 2 n := by ring
      rw [expand]
      omega
    have := (Nat.div_lt_iff_lt_mul hb0).mpr hX
    omega
  · -- log₂ (b + 2) ≤ lam + 2
    have hb2 : Nat.log 2 n + 2 ≤ Nat.log 2 n * 4 := by omega
    have hmono : Nat.log 2 (Nat.log 2 n + 2) ≤ Nat.log 2 (Nat.log 2 n * 4) :=
      Nat.log_mono_right hb2
    have h4 : Nat.log 2 (Nat.log 2 n * 4) = Nat.log 2 (Nat.log 2 n) + 2 := by
      have e : Nat.log 2 n * 4 = Nat.log 2 n * 2 * 2 := by ring
      rw [e, Nat.log_mul_base (by norm_num) (by omega),
        Nat.log_mul_base (by norm_num) (by omega)]
    omega
  · -- log₂ (b + 1 + n) ≤ b + 1
    have hb_lt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    have hle : Nat.log 2 n + 1 + n ≤ n * 2 := by omega
    have hmono : Nat.log 2 (Nat.log 2 n + 1 + n) ≤ Nat.log 2 (n * 2) :=
      Nat.log_mono_right hle
    have h2 : Nat.log 2 (n * 2) = Nat.log 2 n + 1 :=
      Nat.log_mul_base (by norm_num) (by omega)
    omega