-- Prove2me | solution 1 for GlobalTheory.CuspFrom.linearIndependent_symm_single
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:43:07.307791+00:00
-- url     : https://prove2.me/submissions/5cc5413b-692e-497e-b194-806ae4faa008

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false

theorem solution {g : ℕ} {T : Type} {m : T → ℕ} (e : Fin g ≃ Σ τ : T, Fin (m τ))
    (L : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (τ : T) :
    LinearIndependent ℂ (fun i : Fin (m τ) => L.symm (Pi.single (e.symm ⟨τ, i⟩) 1)) := by
  classical
  have hi : Function.Injective (fun i : Fin (m τ) => e.symm ⟨τ, i⟩) :=
    e.symm.injective.comp sigma_mk_injective
  exact ((Pi.linearIndependent_single_one (Fin g) ℂ).comp
    (fun i : Fin (m τ) => e.symm ⟨τ, i⟩) hi).map_injOn
    L.symm.toLinearMap L.symm.injective.injOn

#print axioms solution
