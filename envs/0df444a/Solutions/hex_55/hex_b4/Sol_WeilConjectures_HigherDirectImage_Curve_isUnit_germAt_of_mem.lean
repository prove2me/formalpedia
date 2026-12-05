-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.isUnit_germAt_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:19.347827+00:00
-- url     : https://prove2.me/submissions/c52e4c9e-afe7-4372-9ffe-d4501df62004

import Mathlib
import Definitions.hex_a0.hex_bb.Def_WeilConjectures_HigherDirectImage_CurveDivGerm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.isUnit_germAt_of_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

variable [IsIntegral X]

omit [IsIntegral X] in

/-- Germs of a unit on an intersection -/
theorem _root_.solution (U V : X.Opens) (t : Γ(V.toScheme, ⊤))
    (ht : IsUnit ((mvInterToV U V).appTop t)) {y : X} (hyU : y ∈ U) (hyV : y ∈ V) :
    IsUnit (germAt V t y hyV) := by
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.ι) (g := V.ι)
    ⟨y, hyU⟩ ⟨y, hyV⟩ rfl
  set w := (isPullback_mvInter_divGerm U V).isoPullback.inv z
  have hw : mvInterToV U V w = ⟨y, hyV⟩ := by
    rw [← hz, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]
  have h1 : IsUnit ((mvInter U V).presheaf.germ ((mvInterToV U V) ⁻¹ᵁ ⊤) w trivial
      ((mvInterToV U V).app ⊤ t)) := ht.map _
  rw [← Scheme.Hom.germ_stalkMap_apply] at h1
  have h2 := (isUnit_map_iff _ _).1 h1
  rw [hw] at h2
  have h3 := h2.map (V.stalkIso ⟨y, hyV⟩).hom.hom
  rw [← CommRingCat.comp_apply, Scheme.Opens.germ_stalkIso_hom] at h3
  exact h3

variable {k : Type} [Field k] [IsAlgClosed k] (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

end WeilConjectures.HigherDirectImage.Curve
end

end
