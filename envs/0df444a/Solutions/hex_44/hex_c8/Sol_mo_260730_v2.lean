-- Prove2me | solution 1 for mo_260730_v2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:46:22.223745+00:00
-- url     : https://prove2.me/submissions/777dfe65-fe59-4e0b-aa2f-6956d00ab9c9

import Mathlib
set_option autoImplicit false
open MvPolynomial

namespace Mo260730

theorem main : ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
    (f : MvPolynomial (Fin 3) k), (∃ i, pderiv i f ≠ 0) →
    ∃ g : Polynomial k, g ≠ 0 ∧ ∀ a : Fin 3 → k,
      g.eval (eval a f) ≠ 0 → ∃ i, eval a (pderiv i f) ≠ 0) := by
  intro H
  let k := AlgebraicClosure (ZMod 3)
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP k 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) k).injective 3
  let f : MvPolynomial (Fin 3) k := X 0 ^ 3 + X 2 * X 1 ^ 3
  have h3 : (3 : MvPolynomial (Fin 3) k) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (MvPolynomial (Fin 3) k) 3
  have hd : ∀ i, pderiv i f = if i = 2 then X 1 ^ 3 else 0 := by
    intro i
    simp only [f, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    fin_cases i <;> simp [h3]
  have hne : ∃ i, pderiv i f ≠ 0 := by
    refine ⟨2, ?_⟩
    rw [hd]
    simpa using pow_ne_zero 3 (X_ne_zero (R := k) (1 : Fin 3))
  obtain ⟨g, hg, hall⟩ := H k f hne
  let _ : DecidableEq k := Classical.decEq _
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset g.roots.toFinset
  have hgc : g.eval c ≠ 0 := by
    intro h
    exact hc (by simpa [Polynomial.mem_roots hg] using h)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 3)
  obtain ⟨i, hi⟩ := hall ![x, 0, 0] (by
    have : eval ![x, 0, 0] f = c := by simp [f, hx]
    rwa [this])
  apply hi
  rw [hd]
  fin_cases i <;> simp

end Mo260730

theorem solution : ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
    (f : MvPolynomial (Fin 3) k), (∃ i, MvPolynomial.pderiv i f ≠ 0) →
    ∃ g : Polynomial k, g ≠ 0 ∧ ∀ a : Fin 3 → k,
      g.eval (MvPolynomial.eval a f) ≠ 0 → ∃ i, MvPolynomial.eval a (MvPolynomial.pderiv i f) ≠ 0) :=
  Mo260730.main
