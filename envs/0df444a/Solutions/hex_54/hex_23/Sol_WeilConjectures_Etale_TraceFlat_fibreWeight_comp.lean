-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.fibreWeight_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:51.475442+00:00
-- url     : https://prove2.me/submissions/31fb6670-98b3-4024-98a2-e1264a4ed71d

import Mathlib
import Definitions.hex_00.hex_04.Def_WeilConjectures_Etale_TraceFlatCompositionGeometricFibre
import Definitions.hex_73.hex_62.Def_WeilConjectures_Etale_TraceFlatChangeHeavy
import Theorems.hex_3e.hex_1c.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_comp_of_coordinates

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.fibreWeight_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Z)

set_option backward.isDefEq.respectTransparency.types false in
private theorem fibreWeight_congr_base {A B : Scheme.{0}} (q : A ⟶ B) [IsFinite q]
    [IsAlgClosed K] {a b : Spec (.of K) ⟶ B} (h : a = b)
    (x : FibPt q a) (y : FibPt q b) (he : x.val = y.val) :
    fibreWeight q a x = fibreWeight q b y := by
  subst b
  cases Subtype.ext he
  rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem fibreWeight_geometricCompMap [IsFinite f] [IsAlgClosed K]
    (t : FibPt g s) (w : FibPt f t.val) :
    letI : IsFinite (geometricCompMap f g s) :=
      MorphismProperty.of_isPullback (P := @IsFinite) (geometricCompMap_isPullback f g s) inferInstance
    fibreWeight (geometricCompMap f g s) (geometricLift g s t) (geometricCompPoint f g s t w) =
      fibreWeight f t.val w := by
  let : IsFinite (geometricCompMap f g s) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (geometricCompMap_isPullback f g s) inferInstance
  let h := geometricCompMap_isPullback f g s
  let x := geometricCompPoint f g s t w
  have hw := fibreWeight_baseChange f (geometricCompMap f g s) (geometricLift g s t) h x
  refine hw.trans (fibreWeight_congr_base f (geometricLift_snd g s t) _ w ?_)
  change geometricLift (f ≫ g) s (fibPtCompEquiv f g s ⟨t, w⟩) ≫ pullback.snd s (f ≫ g) = w.val
  exact geometricLift_snd (f ≫ g) s _

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false in

theorem fibreWeight_transport {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    [IsFinite f] [IsFinite f'] {i : X' ⟶ X} {v : Y' ⟶ Y}
    (h : IsPullback i f' f v) {K : Type} [Field K] [IsAlgClosed K]
    (r : Spec (.of K) ⟶ Y') (s : Spec (.of K) ⟶ Y)
    (hs : r ≫ v = s) (t : FibPt f' r) (w : FibPt f s)
    (hw : t.val ≫ i = w.val) :
    fibreWeight f' r t = fibreWeight f s w := by
  subst s
  exact (fibreWeight_baseChange f f' r h t).trans
    (congrArg (fibreWeight f (r ≫ v)) (Subtype.ext hw))

set_option backward.isDefEq.respectTransparency.types false in

theorem fibreWeight_geometricFst {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (t : FibPt f s) :
    fibreWeight (pullback.fst s f) (𝟙 _)
      ⟨geometricLift f s t, pullback.lift_fst _ _ _⟩ = fibreWeight f s t :=
  fibreWeight_transport (IsPullback.of_hasPullback s f).flip (𝟙 _) s
    (Category.id_comp s) _ t (geometricLift_snd f s t)

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false in
private theorem affine_tower_weights {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) [IsFinite f] [IsFinite g] [Flat f]
    {R S : CommRingCat.{0}} (ψ : CommRingCat.of K ⟶ R) (χ : CommRingCat.of K ⟶ S)
    (ex : X ≅ Spec S) (ey : Y ≅ Spec R) (hψ : ψ.hom.Finite) (hχ : χ.hom.Finite)
    (hg : ey.hom ≫ Spec.map ψ = g) (hc : ex.hom ≫ Spec.map χ = f ≫ g)
    (t : FibPt g (𝟙 _)) (w : FibPt f t.val) :
    fibreWeight (f ≫ g) (𝟙 _)
      ⟨w.val, (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) w.property).trans t.property)⟩ =
      fibreWeight g (𝟙 _) t * fibreWeight f t.val w := by
  let φ := Spec.preimage (ex.inv ≫ f ≫ ey.hom)
  let β := Spec.preimage (t.val ≫ ey.hom)
  have hφ : Spec.map φ = ex.inv ≫ f ≫ ey.hom := Spec.map_preimage _
  have hβ : Spec.map β = t.val ≫ ey.hom := Spec.map_preimage _
  have hf : ex.hom ≫ Spec.map φ = f ≫ ey.hom := by rw [hφ, Iso.hom_inv_id_assoc]
  have hcomp : ψ ≫ φ = χ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← cancel_epi ex.hom, ← Category.assoc, hf, Category.assoc, hg, hc]
  have hsec : ψ ≫ β = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hβ, Category.assoc, hg]
    exact t.property
  let : Algebra K R := ψ.hom.toAlgebra
  let : Algebra K S := χ.hom.toAlgebra
  let : Algebra R S := φ.hom.toAlgebra
  let : Algebra R K := β.hom.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hcomp).symm
  let : IsScalarTower K R K := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hsec).symm
  let : Module.Finite K R := hψ
  let : Module.Finite K S := hχ
  have : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  let : Module.Finite R S := (IsFinite.SpecMap_iff φ).1 inferInstance
  let : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp inferInstance)
  exact fibreWeight_comp_of_coordinates f g ex ey hf hg hc t w hβ.symm

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre weights are multiplicative for a composite with a flat first factor -/
theorem _root_.solution {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite f] [IsFinite g] [Flat f] {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Z) (t : FibPt g s) (w : FibPt f t.val) :
    fibreWeight (f ≫ g) s (fibPtCompEquiv f g s ⟨t, w⟩) =
      fibreWeight g s t * fibreWeight f t.val w := by
  let a := fibPtCompEquiv f g s ⟨t, w⟩
  let b := geometricCompMap f g s
  let p := pullback.fst s g
  let t' : FibPt p (𝟙 _) := ⟨geometricLift g s t, pullback.lift_fst _ _ _⟩
  let w' : FibPt b t'.val := geometricCompPoint f g s t w
  let h := geometricCompMap_isPullback f g s
  let : IsFinite b := MorphismProperty.of_isPullback h inferInstance
  let : Flat b := MorphismProperty.of_isPullback h inferInstance
  obtain ⟨R, ψ, ey, hψ, hg⟩ := exists_spec_model g s
  obtain ⟨S, χ, ex, hχ, hc⟩ := exists_spec_model (f ≫ g) s
  have hbp : b ≫ p = pullback.fst s (f ≫ g) := geometricCompMap_fst f g s
  have hw := affine_tower_weights b p ψ χ ex ey hψ hχ hg (hc.trans hbp.symm) t' w'
  have htop := fibreWeight_geometricFst (f ≫ g) s a
  have hbase := fibreWeight_geometricFst g s t
  have hup := fibreWeight_geometricCompMap f g s t w
  have hcmp :
      fibreWeight (b ≫ p) (𝟙 _)
        ⟨w'.val, (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ p) w'.property).trans t'.property)⟩ =
      fibreWeight (pullback.fst s (f ≫ g)) (𝟙 _)
        ⟨geometricLift (f ≫ g) s a, pullback.lift_fst _ _ _⟩ := by
    have sq : IsPullback (𝟙 _) (b ≫ p) (pullback.fst s (f ≫ g)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (hbp.symm.trans (Category.comp_id _).symm)⟩
    exact fibreWeight_transport sq (𝟙 _) (𝟙 _) (Category.id_comp _) _ _ (Category.comp_id _)
  exact htop.symm.trans (hcmp.symm.trans (hw.trans (congrArg₂ (· * ·) hbase hup)))

end WeilConjectures.Etale.TraceFlat
end

end
