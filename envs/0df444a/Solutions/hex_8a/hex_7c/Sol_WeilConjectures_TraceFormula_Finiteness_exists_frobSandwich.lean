-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:16.035709+00:00
-- url     : https://prove2.me/submissions/7926c38e-768a-4050-83ee-9e632884a5e9

import Mathlib
import Definitions.hex_88.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessRadicialExt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

variable {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]

/-- A finite radicial extension sits between two Frobenius powers -/
theorem _root_.solution (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    ∃ (N : ℕ) (φ : B →+* R), (∀ r, φ (algebraMap R B r) = r ^ ringExpChar R ^ N) ∧
      ∀ b, algebraMap R B (φ b) = b ^ ringExpChar R ^ N := by
  obtain ⟨N, hN⟩ := exists_pow_uniform hE
  generalize hq : ringExpChar R = q at hE hN ⊢
  have hR : ExpChar R q := ringExpChar.of_eq hq
  have : ExpChar B q := by
    rcases hR with _ | ⟨hp⟩
    · have : CharZero B := charZero_of_injective_algebraMap hE.2.1
      exact ExpChar.zero
    · have : CharP B q := charP_of_injective_algebraMap hE.2.1 _
      exact ExpChar.prime hp
  let e : R ≃+* (algebraMap R B).range := RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun hE.2.1)
  let F : B →+* (algebraMap R B).range :=
    (iterateFrobenius B q N).codRestrict _ fun b ↦ by
      rw [iterateFrobenius_def]; exact hN b
  refine ⟨N, e.symm.toRingHom.comp F, fun r ↦ ?_, fun b ↦ ?_⟩
  · apply hE.2.1
    have h1 : algebraMap R B (e.symm (F (algebraMap R B r))) = (F (algebraMap R B r) : B) :=
      congrArg Subtype.val (e.apply_symm_apply (F (algebraMap R B r)))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
      Function.comp_apply]
    rw [h1, map_pow]
    change iterateFrobenius B _ N _ = _
    rw [iterateFrobenius_def]
  · have h1 : algebraMap R B (e.symm (F b)) = (F b : B) :=
      congrArg Subtype.val (e.apply_symm_apply (F b))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
      Function.comp_apply]
    rw [h1]
    change iterateFrobenius B _ N _ = _
    rw [iterateFrobenius_def]

end WeilConjectures.TraceFormula.Finiteness
end

end
