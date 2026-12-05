-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineRelativeTraceIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:06.033065+00:00
-- url     : https://prove2.me/submissions/70ce8f9f-e978-4dc1-863f-de8ca87f7261

import Mathlib
import Definitions.hex_d1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineRelativeTraceHeavy
import Theorems.hex_80.hex_35.Thm_WeilConjectures_PoincareDuality_TraceFK_lineKummer_projectiveKummer_baseChange
import Theorems.hex_d6.hex_c7.Thm_WeilConjectures_Etale_affineLineHigherExcision_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineRelativeTraceIso_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

private theorem projectiveTrace_baseChange (K : Type) [Field K] [PerfectField K]
    {A A' : Type} [CommRing A] [CommRing A'] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →+* A') {g' : P1 A' ⟶ P1 A}
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (m : ℕ) [NeZero m] {ζ : A} {ζ' : A'}
    (hζ : ζ ^ m = 1) (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hζ' : ζ' ^ m = 1) (hu' : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ' ^ k - 1))
    (hroot : φ ζ = ζ')
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hm' : IsUnit (m : Γ(P1 A', ⊤)))
    (hmA : IsUnit (m : A)) (hmA' : IsUnit (m : A')) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (projectiveLineRelativeTrace K m hζ hu hm hmA) ≫
      (constIso (Spec.map (CommRingCat.ofHom φ)) (ZN.{0} m)).hom =
    higherDirectImageBaseChange hP 2 (constZN (P1 A) m) ≫
      (higherDirectImage (P1.π A') 2).map (constIso g' (ZN.{0} m)).hom ≫
      projectiveLineRelativeTrace K m hζ' hu' hm' hmA' := by
  have hK := lineKummer_projectiveKummer_baseChange K φ hP m hζ hu hζ' hu' hroot hm hm' hmA'
  have hte : projectiveLineRelativeTrace K m hζ hu hm hmA ≫ projectiveLineKummerMap A m hζ hu hm =
      -𝟙 _ := by
    letI : IsIso (projectiveLineKummerMap A m hζ hu hm) :=
      isIso_projectiveLineKummerMap K m hζ hu hm hmA
    change (-(inv (projectiveLineKummerMap A m hζ hu hm))) ≫ _ = _
    rw [Preadditive.neg_comp, IsIso.inv_hom_id]
  have het : projectiveLineKummerMap A' m hζ' hu' hm' ≫
      projectiveLineRelativeTrace K m hζ' hu' hm' hmA' = -𝟙 _ := by
    letI : IsIso (projectiveLineKummerMap A' m hζ' hu' hm') :=
      isIso_projectiveLineKummerMap K m hζ' hu' hm' hmA'
    change _ ≫ (-(inv (projectiveLineKummerMap A' m hζ' hu' hm'))) = _
    rw [Preadditive.comp_neg, IsIso.hom_inv_id]
  have h1 : (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (projectiveLineRelativeTrace K m hζ hu hm hmA) ≫
      (constIso (Spec.map (CommRingCat.ofHom φ)) (ZN.{0} m)).hom ≫
        projectiveLineKummerMap A' m hζ' hu' hm' =
      -(higherDirectImageBaseChange hP 2 (constZN (P1 A) m) ≫
        (higherDirectImage (P1.π A') 2).map (constIso g' (ZN.{0} m)).hom) := by
    rw [← hK, ← Category.assoc, ← Functor.map_comp, hte, Functor.map_neg, CategoryTheory.Functor.map_id,
      Preadditive.neg_comp, Category.id_comp]
  have h2 := congrArg (· ≫ projectiveLineRelativeTrace K m hζ' hu' hm' hmA') h1
  simp only [Category.assoc, het, Preadditive.comp_neg, Category.comp_id,
    Preadditive.neg_comp] at h2
  exact neg_inj.mp h2

set_option backward.isDefEq.respectTransparency.types false in

/-- The relative trace of the affine line commutes with base change -/
theorem _root_.solution (K : Type) [Field K] [PerfectField K]
    {A A' : Type} [CommRing A] [CommRing A'] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →+* A')
    {g' : P1 A' ⟶ P1 A} {u : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJ : IsPullback u (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (m : ℕ) [NeZero m] {ζ : A} {ζ' : A'}
    (hζ : ζ ^ m = 1) (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hζ' : ζ' ^ m = 1) (hu' : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ' ^ k - 1))
    (hroot : φ ζ = ζ')
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hm' : IsUnit (m : Γ(P1 A', ⊤)))
    (hmA : IsUnit (m : A)) (hmA' : IsUnit (m : A')) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (affineLineRelativeTraceIso K m hζ hu hm hmA).hom ≫
      (constIso (Spec.map (CommRingCat.ofHom φ)) (ZN.{0} m)).hom =
    (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
        (constZN (Spec (.of (Polynomial A))) m) ≫
      (WeilConjectures.Etale.RfShriek.higher (P1.ιU A') (P1.π A') 2).map
        (constIso u (ZN.{0} m)).hom ≫
      (affineLineRelativeTraceIso K m hζ' hu' hm' hmA').hom := by
  have hε := affineLineHigherExcision_baseChange hJ hP (ZN.{0} m)
  have hτ := projectiveTrace_baseChange K φ hP m hζ hu hζ' hu' hroot hm hm' hmA hmA'
  change (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
      ((affineLineHigherExcision A).hom.app (ZN.{0} m) ≫
        projectiveLineRelativeTrace K m hζ hu hm hmA) ≫ _ =
    _ ≫ _ ≫ (affineLineHigherExcision A').hom.app (ZN.{0} m) ≫
      projectiveLineRelativeTrace K m hζ' hu' hm' hmA'
  rw [Functor.map_comp, Category.assoc, hτ, reassoc_of% hε]
  rfl

end WeilConjectures.Etale
end

end
