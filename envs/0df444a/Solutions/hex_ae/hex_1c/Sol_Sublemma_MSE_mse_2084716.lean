-- Prove2me | solution 1 for Sublemma.MSE.mse_2084716
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:55.047694+00:00
-- url     : https://prove2.me/submissions/cf69bd9c-6f86-494e-bc20-5d4ec5ffc837

import Mathlib
import Definitions.hex_2e.hex_f6.Def_Sublemma_Rem_mse_2084716

set_option autoImplicit false

open Problem

open Problem

private theorem a_formula (n : ℕ) :
    aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) /
      ((3*n+2).factorial : ℚ) := by
  induction n with
  | zero => norm_num [aTerm, Nat.factorial]
  | succ n ih =>
    rw [aTerm, ih, Nat.factorial_succ n,
      show 2*(n+1) = (2*n+1)+1 by omega,
      Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n),
      show 3*(n+1)+2 = (((3*n+2)+1)+1)+1 by omega,
      Nat.factorial_succ (((3*n+2)+1)+1), Nat.factorial_succ ((3*n+2)+1),
      Nat.factorial_succ (3*n+2)]
    push_cast
    have hf : 0 < ((3*n+2).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
    field_simp (disch := positivity)
    ring

private theorem b_relation (n : ℕ) : bTerm n = (2*(n : ℚ)+1) * aTerm n := by
  induction n with
  | zero => norm_num [aTerm, bTerm]
  | succ n ih =>
    rw [aTerm, bTerm, ih]
    push_cast
    have h₁ : 0 < (n : ℚ)+4/3 := by positivity
    have h₂ : 0 < (n : ℚ)+5/3 := by positivity
    field_simp (disch := positivity)
    ring

theorem solution : ∀ n : ℕ,
    aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) /
      ((3*n+2).factorial : ℚ) ∧
    bTerm n = 3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ)) := by
  intro n
  refine ⟨a_formula n, ?_⟩
  rw [b_relation, a_formula]
  have hc := Nat.choose_mul_factorial_mul_factorial (show n+1 ≤ 3*(n+1) by omega)
  rw [show 3*(n+1)-(n+1) = (2*n+1)+1 by omega,
    show 3*(n+1) = (3*n+2)+1 by omega,
    Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n),
    Nat.factorial_succ n, Nat.factorial_succ (3*n+2)] at hc
  have hf (j : ℕ) : 0 < (j.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  have hchoose : 0 < (Nat.choose (3*(n+1)) (n+1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show n+1 ≤ 3*(n+1) by omega)
  have hq := congrArg (fun a : ℕ => (a : ℚ)) hc
  push_cast at hq ⊢
  field_simp (disch := positivity)
  rw [← show 3*(n+1) = 3*n+2+1 by omega] at hq
  apply mul_left_cancel₀ (a := (n : ℚ)+1) (by positivity)
  linear_combination hq
