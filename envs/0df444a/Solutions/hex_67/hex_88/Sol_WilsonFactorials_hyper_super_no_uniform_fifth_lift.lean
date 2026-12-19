-- Prove2me | solution 1 for WilsonFactorials.hyper_super_no_uniform_fifth_lift
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T15:18:15.211184+00:00
-- url     : https://prove2.me/submissions/0efe01f6-3d8c-49c2-8119-7cfc213a563d

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials
import Mathlib.Tactic.NormNum.Prime

private def hprod : ℕ → ℕ
  | 0 => 1
  | n+1 => hprod n * (n+1)^(n+1)

private theorem hprod_eq (n : ℕ) : WilsonFactorials.hyperFactorial n = hprod n := by
  unfold WilsonFactorials.hyperFactorial
  rw [← Finset.Ico_add_one_right_eq_Icc]
  induction n with
  | zero => simp [hprod]
  | succ n ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n+1), ih, hprod]

theorem solution :
    let D := fun p : ℕ =>
      let H := WilsonFactorials.hyperFactorial (p - 1)
      let S := Nat.superFactorial (p - 1)
      let W := ((p - 1).factorial + 1) / p
      let T := 2+4*(p : ℤ)^2-8*(p : ℤ)^3-((H : ℤ)^4 + (S : ℤ)^4)
      T - (p : ℤ)^2*(4*(W : ℤ)+2*p*(W : ℤ)^2)
    (¬ ∀ p : ℕ, p.Prime → 3 < p → D p ≡ 0 [ZMOD (p : ℤ)^5]) ∧
    D 5 ≡ 0 [ZMOD (5 : ℤ)^4] ∧ D 5 % (5 : ℤ)^5 = 1875 ∧
    Nat.Prime 11 ∧ D 11 ≡ 0 [ZMOD (11 : ℤ)^5] := by
  intro D
  have r5 : D 5 % (5 : ℤ)^5 = 1875 := by
    unfold D
    simp only [hprod_eq]
    decide +kernel
  refine ⟨?_, ?_, r5, by norm_num, ?_⟩
  · intro h
    have e := h 5 (by norm_num) (by decide)
    change D 5 % (5 : ℤ)^5 = (0 : ℤ) % (5 : ℤ)^5 at e
    rw [r5] at e
    exact (by decide : (1875 : ℤ) ≠ 0 % (5 : ℤ)^5) e
  · unfold D
    simp only [hprod_eq]
    decide +kernel
  · unfold D
    simp only [hprod_eq]
    decide +kernel
