-- Prove2me | solution 2 for mo_260730_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:40.063087+00:00
-- url     : https://prove2.me/submissions/93300f16-077d-4968-935a-b46ef4870163

import Mathlib
open MvPolynomial

/-! # Generic smoothness in positive characteristic
https://mathoverflow.net/questions/260730

We disprove the proposed sufficiency of separability by an affine counterexample.
For a polynomial map A^3_k -> A^1_k given by f in characteristic p, dominance and
separability of the induced function-field extension are witnessed by a nonzero
formal partial derivative (the usual p-basis criterion).  For a smooth source, the
Jacobian criterion says that smoothness at a point is witnessed by a nonzero partial
derivative.  Thus the displayed assertion is precisely the claim that separability
would give a dense principal open of smoothness in this affine test case.  Since
every dense open of A^1 contains a dense principal open, its failure gives a genuine
counterexample to the question.
-/
/-!
# A counterexample to generic smoothness in characteristic three

The polynomial `X 0 ^ 3 + X 1 * X 2` has a nonzero partial derivative,
but every fiber contains a critical point over an algebraically closed field
of characteristic three.
-/

section

open MvPolynomial

private theorem mo260730_pderiv_cube {k : Type} [Field k] [CharP k 3]
    (i : Fin 3) (z : MvPolynomial (Fin 3) k) :
    pderiv i (z ^ 3) = 0 := by
  have h3 : (3 : MvPolynomial (Fin 3) k) = 0 := by
    have hk3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
    rw [← map_ofNat (C : k →+* MvPolynomial (Fin 3) k) 3, hk3, map_zero]
  calc
    pderiv i (z ^ 3) = 3 * z ^ 2 * pderiv i z := by
      rw [show z ^ 3 = z * z * z by ring]
      simp only [Derivation.leibniz, smul_eq_mul]
      ring
    _ = 0 := by rw [h3, zero_mul, zero_mul]

private theorem mo260730_cube_root {k : Type} [Field k] [IsAlgClosed k]
    (c : k) : ∃ a : k, a ^ 3 = c := by
  have hex : ∃ a : k, (Polynomial.X ^ 3 - Polynomial.C c).IsRoot a := by
    apply IsAlgClosed.exists_root
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : (0 : ℕ) < 3) c]
    decide
  obtain ⟨a, ha⟩ := hex
  exact ⟨a, by simpa [Polynomial.IsRoot, sub_eq_zero] using ha⟩

private theorem mo260730_counterexample (k : Type) [Field k]
    [IsAlgClosed k] [CharP k 3] :
    ∃ f : MvPolynomial (Fin 3) k,
      (∃ i, pderiv i f ≠ 0) ∧
      ∀ c : k, ∃ x : Fin 3 → k,
        eval x f = c ∧ ∀ i, eval x (pderiv i f) = 0 := by
  let f : MvPolynomial (Fin 3) k := X 0 ^ 3 + X 1 * X 2
  have hd (x : Fin 3 → k) (i : Fin 3) :
      eval x (pderiv i f) =
        x 1 * eval x (pderiv i (X 2)) +
        x 2 * eval x (pderiv i (X 1)) := by
    simp only [f, map_add, mo260730_pderiv_cube, zero_add,
      Derivation.leibniz, smul_eq_mul, map_mul, eval_X]
  refine ⟨f, ⟨1, ?_⟩, ?_⟩
  · intro hzero
    have he := hd ![0, 0, 1] 1
    rw [hzero] at he
    simp [pderiv_X] at he
  · intro c
    obtain ⟨a, ha⟩ := mo260730_cube_root c
    refine ⟨![a, 0, 0], ?_, ?_⟩
    · simpa [f] using ha
    · intro i
      rw [hd]
      simp

end

theorem solution : ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
    (f : MvPolynomial (Fin 3) k), (∃ i, pderiv i f ≠ 0) →
    ∃ g : Polynomial k, g ≠ 0 ∧ ∀ a : Fin 3 → k,
      g.eval (eval a f) ≠ 0 → ∃ i, eval a (pderiv i f) ≠ 0) := by
  classical
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let k := AlgebraicClosure (ZMod 3)
  obtain ⟨f, hf, hcrit⟩ := mo260730_counterexample k
  obtain ⟨g, hg, hsmooth⟩ := h k f hf
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset g.roots.toFinset
  have hgc : g.eval c ≠ 0 := by
    intro he
    exact hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr he))
  obtain ⟨x, hx, hdx⟩ := hcrit c
  have hne : g.eval (MvPolynomial.eval x f) ≠ 0 := by
    rw [hx]
    exact hgc
  obtain ⟨i, hi⟩ := hsmooth x hne
  exact hi (hdx i)
