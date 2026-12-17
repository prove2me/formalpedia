-- Prove2me | solution 1 for GlobalTheory.EtRoot.prod_X_dvd_of_dvd_pow
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:38:51.499064+00:00
-- url     : https://prove2.me/submissions/c080ec8f-e201-490e-be40-eb07bb88f3f4

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open MvPolynomial

theorem solution {K : Type} [Field K] {n : ℕ} :
    ∀ (S : Finset (Fin n)) (f : MvPolynomial (Fin n) K) (m : ℕ),
      (∏ j ∈ S, X j) ∣ f ^ m → (∏ j ∈ S, X j) ∣ f := by
  classical
  intro S f m h
  have hprime : ∀ j : Fin n, Prime (X j : MvPolynomial (Fin n) K) := fun j => MvPolynomial.X_prime
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro i hi j hj hij
    show IsRelPrime (X i : MvPolynomial (Fin n) K) (X j)
    rw [(hprime i).irreducible.isRelPrime_iff_not_dvd]
    intro hd
    have := map_dvd (MvPolynomial.eval (fun k : Fin n => if k = i then (0 : K) else 1)) hd
    simp at this
    exact hij this.symm
  · intro j hj
    exact (hprime j).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem _ hj).trans h)

