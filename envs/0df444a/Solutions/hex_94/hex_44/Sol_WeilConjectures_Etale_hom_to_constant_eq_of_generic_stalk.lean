-- Prove2me | solution 1 for WeilConjectures.Etale.hom_to_constant_eq_of_generic_stalk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:36.086308+00:00
-- url     : https://prove2.me/submissions/0ec3dde2-11a2-4f7f-aaba-48d0ed09f5c2

import Mathlib
import Theorems.hex_02.hex_40.Thm_WeilConjectures_Etale_constant_subsheaf_isZero_of_generic_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.hom_to_constant_eq_of_generic_stalk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale
open WeilConjectures.Etale

/-- Maps to a constant sheaf on a curve with normal reduction are determined at the generic point -/
theorem _root_.solution
    (Y : Scheme.{0}) [instNoetherian : IsLocallyNoetherian Y]
    [instIrreducible : IrreducibleSpace Y]
    (hNormal : ∀ x : Y.nilradical.subscheme,
      IsDomain (Y.nilradical.subscheme.presheaf.stalk x) ∧
        IsIntegrallyClosed (Y.nilradical.subscheme.presheaf.stalk x))
    (n : ℕ) (Ω : Type) [instField : Field Ω]
    [instSepClosed : IsSepClosed Ω] (η : Spec (CommRingCat.of Ω) ⟶ Y)
    (hη : η (default : Spec (CommRingCat.of Ω)) = genericPoint Y)
    (H : SmallEtaleAbelianSheaf Y) (φ ψ : H ⟶ constZN Y n)
    (h : (Scheme.pointSmallEtale η).sheafFiber.map φ =
      (Scheme.pointSmallEtale η).sheafFiber.map ψ) : φ = ψ := by
  let P := (Scheme.pointSmallEtale η).sheafFiber (A := Ab.{1})
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Ab.{1}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have : AB5OfSize.{0, 0} Ab.{1} := AB5OfSize_shrink Ab.{1}
  have : PreservesFiniteLimits P := by dsimp only [P]; infer_instance
  have : PreservesFiniteColimits P := by dsimp only [P]; infer_instance
  have : P.Additive := Functor.additive_of_preserves_binary_products P
  let d := φ - ψ
  have hd : P.map d = 0 := by
    change P.map (φ - ψ) = 0
    rw [Functor.map_sub, h, sub_self]
  have hzero : IsZero (image (P.map d)) :=
    (imageZero' hd).isZero_iff.mpr (isZero_zero _)
  have hgeneric : IsZero (P.obj (image d)) :=
    (PreservesImage.iso P d).isZero_iff.mp hzero
  have himage : IsZero (image d) :=
    constant_subsheaf_isZero_of_generic_stalk Y hNormal n Ω η hη
      (image d) (image.ι d) hgeneric
  have hι : image.ι d = 0 := himage.eq_of_src _ _
  have hdiff : φ - ψ = 0 := eq_zero_of_image_eq_zero hι
  exact sub_eq_zero.mp hdiff

end WeilConjectures.Etale
end

end
