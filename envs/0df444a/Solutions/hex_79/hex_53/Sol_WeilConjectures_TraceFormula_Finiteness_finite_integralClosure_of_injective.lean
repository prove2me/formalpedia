-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:25:10.399275+00:00
-- url     : https://prove2.me/submissions/1d0f78b8-5fe2-4a22-b32b-8d30211a5714

import Mathlib
import Definitions.hex_b7.hex_06.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataRingHeavy
import Theorems.hex_cd.hex_59.Thm_WeilConjectures_TraceFormula_Finiteness_finite_integralClosure_of_isDomain_of_faithful

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Finiteness

variable (k : Type) [Field k]

/-- Finiteness of integral closures into a finite product of reduced algebras -/
theorem _root_.solution (R : Type) [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (S : Type) [CommRing S] [Algebra R S] {ι : Type} [Finite ι]
    (T : ι → Type) [∀ i, CommRing (T i)] [∀ i, IsReduced (T i)] [∀ i, Algebra R (T i)]
    [∀ i, Algebra.FiniteType R (T i)] (φ : ∀ i, S →ₐ[R] T i)
    (hφ : ∀ x y : S, (∀ i, φ i x = φ i y) → x = y) :
    Module.Finite R (integralClosure R S) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Module.Finite R (integralClosure R (T i)) := fun i ↦
    finite_integralClosure_of_isReduced k R (T i)
  let ψ : integralClosure R S →ₗ[R] ∀ i, integralClosure R (T i) :=
    { toFun := fun x i ↦ ⟨φ i x, x.2.map (φ i)⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp }
  have hψ : Function.Injective ψ := fun x y h ↦ Subtype.ext <| hφ _ _ fun i ↦ by
    have := congrArg (fun z ↦ ((z i : integralClosure R (T i)) : T i)) h
    simpa [ψ] using this
  exact Module.Finite.of_injective ψ hψ

end WeilConjectures.TraceFormula.Finiteness
end

end
