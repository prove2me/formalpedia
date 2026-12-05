-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.isUnit_mvInter_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:12:58.238663+00:00
-- url     : https://prove2.me/submissions/99039cdb-630f-46ba-a083-a8d721c73ed1

import Mathlib
import Definitions.hex_55.hex_83.Def_WeilConjectures_HigherDirectImage_CurveSecEval

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.isUnit_mvInter_of_germ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

/-- Invertibility on an intersection from germs -/
theorem _root_.solution {X : Scheme.{0}} (U V : X.Opens) (t : Γ(X, V))
    (h : ∀ (y : X) (_ : y ∈ U) (hyV : y ∈ V), IsUnit (X.presheaf.germ V y hyV t)) :
    IsUnit ((mvInterToV U V).appTop (V.topIso.inv t)) := by
  refine (mvInter U V).toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun w _ ↦ ?_
  rw [← Scheme.mem_basicOpen_top, ← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage]
  set v := mvInterToV U V w
  have hvU : v.1 ∈ U := by
    have : (mvInterToU U V ≫ U.ι) w = (mvInterToV U V ≫ V.ι) w := by rw [secMvInter_w]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply,
      Scheme.Opens.ι_apply] at this
    exact this ▸ (mvInterToU U V w).2
  have hv : v.1 ∈ X.basicOpen t := (X.mem_basicOpen t v.1 v.2).2 (h v.1 hvU v.2)
  rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv] at hv
  obtain ⟨v', hv', hvv'⟩ := hv
  exact (show v' = v from Subtype.ext hvv') ▸ hv'

section Sec

variable {R : Type} [CommRing R] {X : Scheme.{0}} (c : X ⟶ Spec (.of R))
  (σ : Spec (.of R) ⟶ X)

variable {c σ}

end Sec

end WeilConjectures.HigherDirectImage.Curve
end

end
