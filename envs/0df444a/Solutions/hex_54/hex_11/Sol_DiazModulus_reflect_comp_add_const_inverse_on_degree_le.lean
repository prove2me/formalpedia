-- Prove2me | solution 1 for DiazModulus.reflect_comp_add_const_inverse_on_degree_le
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:24.303232+00:00
-- url     : https://prove2.me/submissions/07e75000-352f-4c69-8c79-16d535880cdd

import Mathlib

open Polynomial

namespace DiazModulus

theorem reflect_comp_add_const_inverse_on_degree_le_aux_comp {k : Type*} [Field k] (t : k) (f : k[X]) :
    (f.comp (X + C t)).comp (X - C t) = f := by
  rw [comp_assoc]
  simp

theorem reflect_comp_add_const_inverse_on_degree_le_aux_comp' {k : Type*} [Field k] (t : k) (f : k[X]) :
    (f.comp (X - C t)).comp (X + C t) = f := by
  rw [comp_assoc]
  simp

/-- `T_a` and `S_a g = (reflect a g)(X − t)` are inverse bijections of `P_a`. -/
theorem reflect_comp_add_const_inverse_on_degree_le {k : Type*} [Field k] (t : k) (a : ℕ) :
    (∀ f : k[X], f.natDegree ≤ a →
      (Polynomial.reflect a (f.comp (X + C t))).natDegree ≤ a ∧
      (Polynomial.reflect a (Polynomial.reflect a (f.comp (X + C t)))).comp (X - C t) = f) ∧
    (∀ g : k[X], g.natDegree ≤ a →
      ((Polynomial.reflect a g).comp (X - C t)).natDegree ≤ a ∧
      Polynomial.reflect a (((Polynomial.reflect a g).comp (X - C t)).comp (X + C t)) = g) := by
  refine ⟨fun f hf => ⟨?_, ?_⟩, fun g hg => ⟨?_, ?_⟩⟩
  · have : (f.comp (X + C t)).natDegree ≤ a := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hf
    exact natDegree_reflect_le.trans (max_le le_rfl this)
  · rw [reflect_reflect, reflect_comp_add_const_inverse_on_degree_le_aux_comp]
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]
    exact natDegree_reflect_le.trans (max_le le_rfl hg)
  · rw [reflect_comp_add_const_inverse_on_degree_le_aux_comp', reflect_reflect]

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (t : k) (a : ℕ) :
    (∀ f : k[X], f.natDegree ≤ a →
      (Polynomial.reflect a (f.comp (X + C t))).natDegree ≤ a ∧
      (Polynomial.reflect a (Polynomial.reflect a (f.comp (X + C t)))).comp (X - C t) = f) ∧
    (∀ g : k[X], g.natDegree ≤ a →
      ((Polynomial.reflect a g).comp (X - C t)).natDegree ≤ a ∧
      Polynomial.reflect a (((Polynomial.reflect a g).comp (X - C t)).comp (X + C t)) = g) :=
  DiazModulus.reflect_comp_add_const_inverse_on_degree_le t a
