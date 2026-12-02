-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_prod_ne_zero_d6a029f26a68
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:17.778468+00:00
-- url     : https://prove2.me/submissions/96452f2d-aabc-4398-8ed2-eda312959499

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Insert
set_option autoImplicit false
open MvPolynomial

theorem solution {ι : Type*} {k : ℕ} (F : Finset ι)
    (p : ι → MvPolynomial (Fin k) ℂ → Prop)
    (h : ∀ i ∈ F, ∃ P, P ≠ 0 ∧ p i P) :
    ∃ Δ : MvPolynomial (Fin k) ℂ, Δ ≠ 0 ∧
      ∀ y, eval y Δ ≠ 0 → ∀ i ∈ F, ∃ P, p i P ∧ eval y P ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, ?_⟩
    intro y hy i hi
    exact (Finset.notMem_empty i hi).elim
  | @insert i F hi ih =>
    obtain ⟨P, hP0, hP⟩ := h i (Finset.mem_insert_self i F)
    obtain ⟨Δ, hΔ0, hΔ⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨P * Δ, mul_ne_zero hP0 hΔ0, ?_⟩
    intro y hy j hj
    rw [eval_mul] at hy
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨P, hP, fun hz => hy (by rw [hz, zero_mul])⟩
    · exact hΔ y (fun hz => hy (by rw [hz, mul_zero])) j hj
