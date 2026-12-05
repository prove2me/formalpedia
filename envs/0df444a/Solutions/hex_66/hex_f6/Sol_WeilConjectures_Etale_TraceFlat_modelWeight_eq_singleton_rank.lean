-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.modelWeight_eq_singleton_rank
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:52:59.766679+00:00
-- url     : https://prove2.me/submissions/d27ebd11-f7c2-4bcf-a51c-093ce9339bc3

import Mathlib
import Theorems.hex_74.hex_28.Thm_WeilConjectures_Etale_TraceFlat_geometricFibrePoints_apply_default
import Theorems.hex_e0.hex_f3.Thm_WeilConjectures_Etale_TraceFlat_singleton_piece_finrank

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.modelWeight_eq_singleton_rank`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

variable [IsFinite f] [IsAlgClosed K]

/-- The point weight in an affine model is the rank of an open singleton -/
theorem _root_.solution {B : CommRingCat.{0}}
    (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite) (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f)
    {P : Scheme.{0}} (i : P ⟶ pullback s f) [IsOpenImmersion i] (t : FibPt f s)
    (hi : Set.range i = {geometricLift f s t default}) :
    letI : Algebra K B := ψ.hom.toAlgebra
    letI : Module.Finite K B := hfin
    pointWeight (geometricFibrePoints f s ψ e he t) =
      (i ≫ pullback.fst s f).finrank default := by
  letI : Algebra K B := ψ.hom.toAlgebra
  letI : Module.Finite K B := hfin
  letI : IsArtinianRing B := isArtinian_of_tower K inferInstance
  let β := geometricFibrePoints f s ψ e he t
  have hβ : Set.range (i ≫ e.hom) = {pointPrimeEquiv K B β} := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hi, Set.image_singleton]
    exact congrArg (fun z : Spec B ↦ ({z} : Set (Spec B)))
      (geometricFibrePoints_apply_default f s ψ hfin e he t).symm
  have ha : CommRingCat.ofHom (algebraMap K B) = ψ :=
    CommRingCat.hom_ext (RingHom.algebraMap_toAlgebra ψ.hom)
  have hr := singleton_piece_finrank (i ≫ e.hom) β hβ
  have hk := (Category.assoc i e.hom (Spec.map (CommRingCat.ofHom (algebraMap K B)))).trans
    (congrArg (fun φ : CommRingCat.of K ⟶ B ↦ i ≫ e.hom ≫ Spec.map φ) ha)
  exact hr.symm.trans (congrArg (fun k : P ⟶ Spec (.of K) ↦ k.finrank default)
    (hk.trans (congrArg (fun g ↦ i ≫ g) he)))

end WeilConjectures.Etale.TraceFlat
end

end
