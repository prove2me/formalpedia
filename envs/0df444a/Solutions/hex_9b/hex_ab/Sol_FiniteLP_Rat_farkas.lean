-- Prove2me | solution 1 for FiniteLP.Rat.farkas
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:56:16.235567+00:00
-- url     : https://prove2.me/submissions/b45dbb94-fc74-463a-a862-11e3cdcb751b

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.Order.Field.Rat
public import Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas
public import Theorems.hex_45.hex_80.Thm_FiniteLP_Rat_fin_farkas

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open FiniteLP FiniteLP.Rat
universe u v
variable {J : Type u} {N : Type v}
namespace FiniteLP.Rat
theorem _root_.solution {J : Type u} {N : Type v} [Fintype J] [Fintype N] (M : J → N → ℚ) (b : J → ℚ) :
    (∃ x : N → ℚ, Sat M b x) ∨ (∃ y : J → ℚ, Cert M b y) := by
  classical
  let e : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  rcases fin_farkas (Fintype.card N) (fun j k => M j (e.symm k)) b with ⟨x, hx⟩ | ⟨y, hy⟩
  · refine Or.inl ⟨fun n => x (e n), ?_⟩
    intro j
    have hsum : ∑ n : N, M j n * x (e n)
        = ∑ k : Fin (Fintype.card N), M j (e.symm k) * x k := by
      rw [← Equiv.sum_comp e.symm (fun n => M j n * x (e n))]
      exact Finset.sum_congr rfl fun k _ => by simp
    rw [hsum]
    exact hx j
  · refine Or.inr ⟨y, hy.1, ?_, hy.2.2⟩
    intro n
    have := hy.2.1 (e n)
    simpa using this
end FiniteLP.Rat
