-- Prove2me | solution 1 for GlobalTheory.JetsOne.finsum_snoc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:34:40.403823+00:00
-- url     : https://prove2.me/submissions/073a61c9-9df2-4924-903e-7ae204ecaecc

import Mathlib
set_option autoImplicit false

theorem solution {A : ℕ → Type} {M : Type} [AddCommMonoid M] (n : ℕ) (hA : ∀ j < n + 1, Finite (A j))
    (f : (∀ j : Fin (n + 1), A j) → M) :
    ∑ᶠ c, f c = ∑ᶠ a : A n, ∑ᶠ c : (∀ j : Fin n, A j), f (Fin.snoc (α := fun j : Fin (n + 1) => A j) c a) := by
  classical
  have : ∀ j : Fin (n + 1), Fintype (A j) := fun j => @Fintype.ofFinite _ (hA j j.2)
  have : ∀ j : Fin n, Fintype (A j) := fun j => @Fintype.ofFinite _ (hA j (by omega))
  have : Fintype (A n) := @Fintype.ofFinite _ (hA n (by omega))
  rw [finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type']
  let e : A n × (∀ j : Fin n, A j) ≃ ∀ j : Fin (n + 1), A j :=
    { toFun := fun p => Fin.snoc (α := fun j : Fin (n + 1) => A j) p.2 p.1
      invFun := fun c => (c (Fin.last n), Fin.init c)
      left_inv := fun p => by simp
      right_inv := fun c => by simp }
  exact (Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)).symm
