-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineTop_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:07.035446+00:00
-- url     : https://prove2.me/submissions/6274bff2-1715-47bd-84e3-c429a145837b

import Mathlib
import Definitions.hex_fe.hex_4f.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineKummerReadbackHeavy
import Definitions.hex_4b.hex_87.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy2
import Theorems.hex_80.hex_35.Thm_WeilConjectures_PoincareDuality_TraceFK_lineKummer_projectiveKummer_baseChange
import Theorems.hex_d6.hex_c7.Thm_WeilConjectures_Etale_affineLineHigherExcision_baseChange
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineTop_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine

namespace WeilConjectures.PoincareDuality.TraceFK

section

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  (hℓ : (ℓ : K) ≠ 0)
  (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (ν : ℕ)

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.instNeZeroNatHPowHAddOfNat_readback

include hℓ in
lemma affineLevelUnit : IsUnit ((ℓ ^ (ν + 1) : ℕ) : A) := by
  have hN : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0 := natCast_pow_ne_zero ℓ hℓ _
  simpa only [map_natCast] using (isUnit_iff_ne_zero.2 hN).map (algebraMap K A)

set_option backward.isDefEq.respectTransparency.types false in

theorem projectiveLineKummerLevels_hom_app :
    (projectiveLineKummerLevels ℓ hℓ A).hom.app ν =
      projectiveLineKummerMap A (ℓ ^ (ν + 1))
        (affineCompatibleRoot_pow ℓ hℓ A ν)
        (affineCompatibleRoot_units ℓ hℓ A ν)
        (affineLevelGlobalUnit ℓ hℓ A ν) := by
  simp only [projectiveLineKummerLevels, asIso_hom, NatTrans.ofSequence_app]

end
end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (affineLineTop affineLineHigherExcision projectiveLineKummerLevels projectiveLineKummerMap affineCompatibleRoot_pow affineCompatibleRoot_units affineLevelGlobalUnit affineLevelUnit projectiveLineKummerLevels_hom_app lineKummer_projectiveKummer_baseChange)
open WeilConjectures.PoincareDuality (CurveTr.Lseq)

namespace WeilConjectures.Etale.BC4

private theorem top_abstract {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (V : 𝒞 ⥤ 𝒟)
    {a b c : 𝒞} {a₁ a' b' c' : 𝒟}
    (exc : a ⟶ b) (e : c ≅ b) {M : V.obj b ⟶ b'} {cv : V.obj c ⟶ c'}
    (e' : c' ≅ b') {α₁ : V.obj a ⟶ a₁} {α₂ : a₁ ⟶ a'} {exc' : a' ⟶ b'}
    (hx : V.map exc ≫ M = α₁ ≫ α₂ ≫ exc') (hk : V.map e.hom ≫ M = cv ≫ e'.hom) :
    V.map (exc ≫ e.inv) ≫ cv = (α₁ ≫ α₂) ≫ exc' ≫ e'.inv := by
  have h1 : V.map e.inv ≫ cv = M ≫ e'.inv := by
    rw [← cancel_epi (V.map e.hom), ← V.map_comp_assoc, e.hom_inv_id, V.map_id,
      Category.id_comp, reassoc_of% hk, e'.hom_inv_id, Category.comp_id]
  rw [V.map_comp_assoc, h1, reassoc_of% hx, Category.assoc]

section

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
  (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (ν : ℕ)

set_option backward.isDefEq.respectTransparency.types false in

private theorem affineLineTop_hom_app :
    (affineLineTop ℓ hℓ A).hom.app ν =
      (affineLineHigherExcision A).hom.app ((CurveTr.Lseq ℓ).obj ν) ≫
        (projectiveLineKummerLevels ℓ hℓ A).inv.app ν := by
  simp only [affineLineTop, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Category.id_comp]

end

end WeilConjectures.Etale.BC4

namespace WeilConjectures.Etale

open BC4

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 2) for the trace of the affine line -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B B' : Type} [CommRing B] [CommRing B'] [Algebra K B]
    [Algebra.FiniteType K B] [Algebra K B'] [Algebra.FiniteType K B'] (φ : B →ₐ[K] B')
    {g' : P1 B' ⟶ P1 B} {u : Spec (.of (Polynomial B')) ⟶ Spec (.of (Polynomial B))}
    (hJ : IsPullback u (P1.ιU B') (P1.ιU B) g')
    (hP : IsPullback g' (P1.π B') (P1.π B) (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((affineLineTop ℓ hℓ B).hom.app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ (P1.ιU B) (P1.π B) (P1.ιU B') (P1.π B') hJ hP 2).app ν ≫
        (affineLineTop ℓ hℓ B').hom.app ν := by
  have hx := affineLineHigherExcision_baseChange hJ hP ((CurveTr.Lseq ℓ).obj ν)
  have hk := lineKummer_projectiveKummer_baseChange K φ.toRingHom hP (ℓ ^ (ν + 1))
    (affineCompatibleRoot_pow ℓ hℓ B ν) (affineCompatibleRoot_units ℓ hℓ B ν)
    (affineCompatibleRoot_pow ℓ hℓ B' ν) (affineCompatibleRoot_units ℓ hℓ B' ν)
    (φ.commutes _) (affineLevelGlobalUnit ℓ hℓ B ν) (affineLevelGlobalUnit ℓ hℓ B' ν)
    (affineLevelUnit ℓ hℓ B' ν)
  have hk' : (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((projectiveLineKummerLevels ℓ hℓ B).hom.app ν) ≫
        higherDirectImageBaseChange hP 2 (const (P1 B) ((CurveTr.Lseq ℓ).obj ν)) ≫
        (higherDirectImage (P1.π B') 2).map (constIso g' ((CurveTr.Lseq ℓ).obj ν)).hom =
      (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom ≫
        (projectiveLineKummerLevels ℓ hℓ B').hom.app ν := by
    rw [projectiveLineKummerLevels_hom_app, projectiveLineKummerLevels_hom_app]
    exact hk
  rw [affineLineTop_hom_app ℓ hℓ B ν, affineLineTop_hom_app ℓ hℓ B' ν,
    higherShriekBaseChangeLevels_app]
  exact top_abstract _ _ ((projectiveLineKummerLevels ℓ hℓ B).app ν)
    ((projectiveLineKummerLevels ℓ hℓ B').app ν) hx hk'

end WeilConjectures.Etale
end

end
