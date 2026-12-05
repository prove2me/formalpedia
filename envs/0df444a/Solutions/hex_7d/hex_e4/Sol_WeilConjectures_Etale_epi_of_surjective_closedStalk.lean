-- Prove2me | solution 1 for WeilConjectures.Etale.epi_of_surjective_closedStalk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:57.720827+00:00
-- url     : https://prove2.me/submissions/fbb2425a-3968-4422-9b3f-b079f049011a

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Theorems.hex_07.hex_2b.Thm_WeilConjectures_Etale_bijective_toPresheafFiber_top_strictlyHenselian

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.epi_of_surjective_closedStalk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Opposite FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- A map to a constant sheaf on a strictly henselian base, surjective at the closed point, is an epimorphism -/
theorem _root_.solution {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (c : R →+* Ω) (hc : ∀ r : R, c r = 0 ↔ r ∈ maximalIdeal R)
    {F : SmallEtaleAbelianSheaf (Spec (.of R))} (M : Ab.{1})
    (γ : F ⟶ (constantSheaf (smallEtaleSiteTopology (Spec (.of R))) Ab.{1}).obj M)
    (hγ : Function.Surjective
      ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).sheafFiber.map γ)) :
    Epi γ := by
  let X : Scheme := Spec (.of R)
  let C := (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).obj M
  let Φc := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))
  have hbF := bijective_toPresheafFiber_top_strictlyHenselian c hc F
  have hbC := bijective_toPresheafFiber_top_strictlyHenselian c hc C

  have hglob : ∀ u : ToType (C.obj.obj (op (topEtale X))),
      ∃ z : ToType (F.obj.obj (op (topEtale X))), γ.hom.app (op (topEtale X)) z = u := by
    intro u
    obtain ⟨y, hy⟩ := hγ (Φc.toPresheafFiber (topEtale X) topPt C.obj u)
    obtain ⟨z, rfl⟩ := hbF.2 y
    refine ⟨z, hbC.1 ?_⟩
    rw [← hy]
    exact (Φc.toPresheafFiber_naturality_apply γ.hom (topEtale X) topPt z).symm

  have key : ∀ t : X, Function.Surjective
      ((Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt X t)).sheafFiber.map γ) := by
    intro t m'
    let p := WeilConjectures.Etale.geomPt X t
    let Φ := Scheme.pointSmallEtale p
    obtain ⟨m, rfl⟩ := (WeilConjectures.HigherDirectImage.Sp.bijective_constGerm p M).2 m'
    obtain ⟨z, hz⟩ := hglob ((WeilConjectures.HigherDirectImage.Sp.cAdjX X).unit.app M m)
    refine ⟨Φ.toPresheafFiber (topEtale X) (WeilConjectures.HigherDirectImage.Sp.tP p) F.obj z, ?_⟩
    change Φ.presheafFiber.map γ.hom _ = _
    rw [Φ.toPresheafFiber_naturality_apply γ.hom, hz]
    rfl
  have hP := WeilConjectures.Etale.isConservative_pointSmallEtale_ulift
    (fun t : X ↦ WeilConjectures.Etale.geomPt X t) (by
      ext t
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨t, default, WeilConjectures.Etale.geomPt_default X t⟩)
  have hepi : ∀ Φ : (ObjectProperty.ofObj (fun t : X ↦
      WeilConjectures.Etale.Point.ulift.{0, 1}
        (Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt X t)))).FullSubcategory,
      Epi (Φ.obj.sheafFiber (A := Ab.{1}).map γ) := by
    rintro ⟨_, ⟨t⟩⟩
    let e := WeilConjectures.Etale.sheafFiberUliftIso.{0, 1} (A := Ab.{1})
      (Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt X t))
    have h0 : Epi ((Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt X t)).sheafFiber.map
        γ) := (AddCommGrpCat.epi_iff_surjective _).2 (key t)
    have h1 : (WeilConjectures.Etale.Point.ulift.{0, 1}
        (Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt X t))).sheafFiber.map γ =
        e.hom.app F ≫ (Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt X t)).sheafFiber.map
          γ ≫ e.inv.app C := by
      rw [← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
    change Epi ((WeilConjectures.Etale.Point.ulift.{0, 1}
        (Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt X t))).sheafFiber.map γ)
    rw [h1]
    infer_instance
  exact (hP.jointlyReflectEpimorphisms Ab.{1}).epi _

end WeilConjectures.Etale
end

end
