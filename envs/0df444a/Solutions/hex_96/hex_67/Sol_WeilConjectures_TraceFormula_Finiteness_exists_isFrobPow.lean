-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_isFrobPow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:08:41.504569+00:00
-- url     : https://prove2.me/submissions/b4be2c92-50a2-4472-872e-8317c8b2ead0

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob
import Theorems.hex_0d.hex_0e.Thm_AlgebraicGeometry_exists_frobenius_over_zmodp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_isFrobPow`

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

/-- Frobenius powers exist -/
theorem _root_.solution (N : ℕ) {X : Scheme.{0}} (f : X ⟶ Spec (.of (ZMod p))) :
    ∃ F, IsFrobPow p N f F := by
  induction N with
  | zero =>
    refine ⟨𝟙 X, Category.id_comp f, fun B _ _ _ x _ ↦ ?_⟩
    have e : iterateFrobenius B p 0 = RingHom.id B :=
      RingHom.ext fun y ↦ iterateFrobenius_zero_apply B p y
    rw [e, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]
  | succ N ih =>
    obtain ⟨F, hF1, hF2⟩ := ih
    obtain ⟨F1, h1, h2⟩ := AlgebraicGeometry.exists_frobenius_over_zmodp p f
    refine ⟨F ≫ F1, by rw [Category.assoc, h1, hF1], fun B _ _ _ x hx ↦ ?_⟩
    have e : iterateFrobenius B p (N + 1) = (frobenius B p).comp (iterateFrobenius B p N) :=
      RingHom.ext fun y ↦ by
        simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, frobenius_def,
          pow_succ, pow_mul]
    have h3 := h2 B (x ≫ F) (by rw [Category.assoc, hF1, hx])
    rw [e, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hF2 B x hx]
    simpa only [Category.assoc] using h3

variable {p}

variable (p)

variable {p}

end WeilConjectures.TraceFormula.Finiteness
end

end
