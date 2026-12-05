-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:25.021961+00:00
-- url     : https://prove2.me/submissions/e4d9edba-8e03-44f0-b5c2-96cf48fbe684

import Mathlib
import Definitions.hex_1c.hex_ec.Def_WeilConjectures_TraceFormula_FinitenessRadPushAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich_of_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false

section Alg

variable {C D : Type u} [CommRing C] [CommRing D]

/-- A purely inseparable finite map sits between two Frobenius powers -/
theorem _root_.solution (β : C →+* D) (hf : β.Finite)
    (hinj : Function.Injective β) (q : ℕ) [Fact q.Prime] [CharP D q]
    (hpow : ∀ d : D, ∃ n : ℕ, d ^ (q ^ n) ∈ Set.range β) :
    ∃ (N : ℕ) (φ : D →+* C), (∀ c, φ (β c) = c ^ q ^ N) ∧ ∀ d, β (φ d) = d ^ q ^ N := by
  obtain ⟨N, hN⟩ := exists_pow_uniform_of_finite β hf q hpow
  have : ExpChar D q := ExpChar.prime Fact.out
  let e : C ≃+* β.range := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  let F : D →+* β.range :=
    (iterateFrobenius D q N).codRestrict _ fun b ↦ by
      rw [iterateFrobenius_def]; exact hN b
  have key : ∀ d, β (e.symm (F d)) = d ^ q ^ N := fun d ↦ by
    have h1 : β (e.symm (F d)) = (F d : D) := congrArg Subtype.val (e.apply_symm_apply (F d))
    rw [h1]
    change iterateFrobenius D _ N _ = _
    rw [iterateFrobenius_def]
  refine ⟨N, e.symm.toRingHom.comp F, fun c ↦ ?_, fun d ↦ key d⟩
  apply hinj
  change β (e.symm (F (β c))) = _
  rw [key, map_pow]

end Alg

end WeilConjectures.TraceFormula.Finiteness
end

end
