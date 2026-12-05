-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.universallyInjective_frob
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:08:46.23613+00:00
-- url     : https://prove2.me/submissions/f92a3e92-a01d-47cd-9125-0c66e472cca0

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob
import Theorems.hex_bc.hex_c7.Thm_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.universallyInjective_frob`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

variable {p}

/-- Frobenius powers are universally injective -/
theorem _root_.solution {N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of (ZMod p))}
    {F : X ⟶ X} (hF : IsFrobPow p N f F) : UniversallyInjective F := by
  refine UniversallyInjective.of_forall_isAlgClosed_points_eq F fun K _ _ x y hxy ↦ ?_
  let ψ := Spec.preimage (x ≫ f)
  let _ : Algebra (ZMod p) K := ψ.hom.toAlgebra
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) K)) :=
    (Spec.map_preimage (x ≫ f)).symm
  have hy : y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) K)) := by
    rw [← hF.1, ← Category.assoc, ← hxy, Category.assoc, hF.1, hx]
  have e := (hF.2 K x hx).trans (hxy.trans (hF.2 K y hy).symm)
  have : IsIso (CommRingCat.ofHom (iterateFrobenius K p N)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_iterateFrobenius K p N)
  exact (cancel_epi _).1 e

variable (p)

variable {p}

end WeilConjectures.TraceFormula.Finiteness
end

end
