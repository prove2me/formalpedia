-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a202349
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:00.445888+00:00
-- url     : https://prove2.me/submissions/2a31d18c-34c7-4bd5-996f-8260ff561538

import Mathlib
import Definitions.hex_86.hex_2d.Def_Sublemma_Rem_oeis_a202349

set_option autoImplicit false

open Problem

-- Charlie Neder's argument as formalized by @ishaanko: 6 a(n) = 7 * 2^(n+1) + e(n), e of period 6.

namespace OMA.A202349Proof

open Problem

def e (n : ℕ) : ℤ :=
  match n % 6 with
  | 0 => -8
  | 1 => -10
  | 2 => -2
  | 3 => 8
  | 4 => 10
  | _ => 2

theorem tab (n : ℕ) : e (n + 3) = 3 * e (n + 2) - 3 * e (n + 1) + 2 * e n ∧
    |e n| ≤ 10 ∧ |e (n + 1) - e n| ≤ 10 ∧ |e (n + 2) - 2 * e (n + 1) + e n| ≤ 10 ∧
    e n ≠ e (n + 1) - e n ∧ e n ≠ e (n + 2) - 2 * e (n + 1) + e n ∧
    e (n + 1) - e n ≠ e (n + 2) - 2 * e (n + 1) + e n := by
  simp only [e, show (n + 1) % 6 = (n % 6 + 1) % 6 by omega,
    show (n + 2) % 6 = (n % 6 + 2) % 6 by omega, show (n + 3) % 6 = (n % 6 + 3) % 6 by omega]
  have := Nat.mod_lt n (show 6 > 0 by norm_num)
  interval_cases n % 6 <;> decide

theorem closed (n : ℕ) : 6 * a n = 7 * 2 ^ (n + 1) + e n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ | 1, _ | 2, _ => rfl
    | n + 3, ih =>
      simp only [a, (tab n).1]
      linear_combination 3 * ih (n + 2) (by omega) - 3 * ih (n + 1) (by omega) + 2 * ih n (by omega)

theorem sep (X Y u v : ℕ → ℤ) (hX : ∀ n, 6 * X n = 7 * 2 ^ (n + 1) + u n)
    (hY : ∀ n, 6 * Y n = 7 * 2 ^ (n + 1) + v n) (hu : ∀ n, |u n| ≤ 10) (hv : ∀ n, |v n| ≤ 10)
    (huv : ∀ n, u n ≠ v n) (h01 : X 0 ≠ Y 1) (h10 : X 1 ≠ Y 0) (i j : ℕ) : X i ≠ Y j := by
  intro h
  have := hX i; have := hY j; have := abs_le.1 (hu i); have := abs_le.1 (hv j)
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show i + 2 ≤ j + 1 by omega)
    rcases i with _ | i
    · rcases j with _ | _ | j
      · omega
      · exact h01 h
      · have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show 3 ≤ j + 3 by omega)
        norm_num at *; linarith
    · have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show 2 ≤ i + 2 by omega)
      rw [pow_succ _ (i + 1 + 1)] at *
      linarith
  · exact huv i (by linarith)
  · have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show j + 2 ≤ i + 1 by omega)
    rcases j with _ | j
    · rcases i with _ | _ | i
      · omega
      · exact h10 h
      · have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show 3 ≤ i + 3 by omega)
        norm_num at *; linarith
    · have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show 2 ≤ j + 2 by omega)
      rw [pow_succ _ (j + 1 + 1)] at *
      linarith

end OMA.A202349Proof

open OMA.A202349Proof Problem in
theorem solution : (∀ n, d3 n = a n) ∧
    ∀ i j : ℕ, a i ≠ d1 j ∧ a i ≠ d2 j ∧ d1 i ≠ d2 j := by
  have c1 n : 6 * d1 n = 7 * 2 ^ (n + 1) + (e (n + 1) - e n) := by
    unfold d1; linear_combination closed (n + 1) - closed n
  have c2 n : 6 * d2 n = 7 * 2 ^ (n + 1) + (e (n + 2) - 2 * e (n + 1) + e n) := by
    unfold d2 d1; linear_combination closed (n + 2) - 2 * closed (n + 1) + closed n
  refine ⟨fun n => by simp only [d3, d2, d1, a]; ring, fun i j => ⟨?_, ?_, ?_⟩⟩
  · exact sep _ _ _ _ closed c1 (fun n => (tab n).2.1) (fun n => (tab n).2.2.1)
      (fun n => (tab n).2.2.2.2.1) (by decide) (by decide) i j
  · exact sep _ _ _ _ closed c2 (fun n => (tab n).2.1) (fun n => (tab n).2.2.2.1)
      (fun n => (tab n).2.2.2.2.2.1) (by decide) (by decide) i j
  · exact sep _ _ _ _ c1 c2 (fun n => (tab n).2.2.1) (fun n => (tab n).2.2.2.1)
      (fun n => (tab n).2.2.2.2.2.2) (by decide) (by decide) i j
