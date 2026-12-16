-- Prove2me | solution 1 for Gambini2026.increment_of_eventual
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T03:07:31.457159+00:00
-- url     : https://prove2.me/submissions/b9d2126b-4f84-48b2-88f2-a6bdd4e1cfd1

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gambini2026

/-- `eS j r` is the `r`-th elementary symmetric value of `0, 1, …, j - 1`
(the coefficient of `t^r` in `∏_{i<j} (1 + i t)`). -/
theorem increment_of_eventual_arch
    (H : ∀ (p : ℕ) [Fact p.Prime] (k a n : ℕ), 2 ≤ k → 1 ≤ a → 1 ≤ n → ¬ p ∣ a → k < p ^ n →
      Dp p k + padicValRat p (ck k) < n →
      (padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) : ℤ) =
        rk k * n + padicValRat p (ck k))
    (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ a n : ℕ, 1 ≤ a → ¬ p ∣ a → n₀ ≤ n →
      padicValNat p (Nat.stirlingFirst (a * p ^ (n + 1)) (a * p ^ (n + 1) - k)) =
        padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) + rk k := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨k + 1 + (Dp p k + padicValRat p (ck k)).toNat, fun a n ha hpa hn => ?_⟩
  have hX := Int.self_le_toNat (Dp p k + padicValRat p (ck k))
  have hkn : k < p ^ n :=
    lt_of_lt_of_le (Nat.lt_pow_self hp) (Nat.pow_le_pow_right (by omega) (by omega))
  have hkn' : k < p ^ (n + 1) :=
    lt_of_lt_of_le hkn (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 := H p k a n hk ha (by omega) hpa hkn (by omega)
  have h2 := H p k a (n + 1) hk ha (by omega) hpa hkn' (by push_cast; omega)
  have : (padicValNat p (Nat.stirlingFirst (a * p ^ (n + 1)) (a * p ^ (n + 1) - k)) : ℤ) =
      padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) + rk k := by
    rw [h1, h2]; push_cast; ring
  exact_mod_cast this


end Gambini2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gambini2026 in
theorem solution
    (H : ∀ (p : ℕ) [Fact p.Prime] (k a n : ℕ), 2 ≤ k → 1 ≤ a → 1 ≤ n → ¬ p ∣ a → k < p ^ n →
      Dp p k + padicValRat p (ck k) < n →
      (padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) : ℤ) =
        rk k * n + padicValRat p (ck k))
    (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ a n : ℕ, 1 ≤ a → ¬ p ∣ a → n₀ ≤ n →
      padicValNat p (Nat.stirlingFirst (a * p ^ (n + 1)) (a * p ^ (n + 1) - k)) =
        padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) + rk k := by
  apply Gambini2026.increment_of_eventual_arch <;> assumption
