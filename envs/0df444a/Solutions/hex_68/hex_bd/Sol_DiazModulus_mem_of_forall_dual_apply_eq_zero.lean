-- Prove2me | solution 1 for DiazModulus.mem_of_forall_dual_apply_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:21.44429+00:00
-- url     : https://prove2.me/submissions/5ea8fcd9-1a48-46f9-a9cf-98bff30f6109

import Mathlib

open Polynomial

namespace DiazModulus

/-- Biduality in `k[X]`: if every linear form killing `W` kills `g`, then `g ∈ W`. -/
theorem mem_of_forall_dual_apply_eq_zero {k : Type*} [Field k] (W : Submodule k k[X]) (g : k[X])
    (h : ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ W, ψ f = 0) → ψ g = 0) : g ∈ W := by
  by_contra hg
  obtain ⟨ψ, hψ, hW⟩ := Submodule.exists_le_ker_of_notMem hg
  exact hψ (h ψ fun f hf => LinearMap.mem_ker.mp (hW hf))

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (W : Submodule k k[X]) (g : k[X])
    (h : ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ W, ψ f = 0) → ψ g = 0) : g ∈ W :=
  DiazModulus.mem_of_forall_dual_apply_eq_zero W g h
