-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.polynomial_time_lengths_have_uniform_resource_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:13:18.956788+00:00
-- url     : https://prove2.me/submissions/7fb76e6b-3072-4e92-85c0-65173ad0ecd4

import Theorems.hex_51.hex_a6.Thm_StudentTeacher976_Adaptivity_uniform_word_output_polynomial_bound

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.PolyTimeLengthBounds
open QAdvFew.PoQOracle

private theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

theorem bounds (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ∃ B : Polynomial ℕ, ∀ n,r n ≤ B.eval n ∧ resource r n ≤ B.eval n := by
  obtain ⟨p,hp⟩ := uniform_word_output_polynomial_bound hr
  refine ⟨p.comp (Polynomial.X+1),?_⟩
  intro n
  have hraw := hp (List.replicate n true)
  have heff := hp (List.replicate (max 1 n) true)
  simp only [List.length_replicate] at hraw heff
  simp only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact ⟨hraw.trans (eval_mono p (by omega)),heff.trans (eval_mono p (by omega))⟩
end StudentTeacher976.Adaptivity.PolyTimeLengthBounds
end

section
open StudentTeacher976.Adaptivity
theorem solution (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ∃ B : Polynomial ℕ, ∀ n,r n ≤ B.eval n ∧ resource r n ≤ B.eval n := PolyTimeLengthBounds.bounds r hr
end
