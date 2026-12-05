-- Prove2me | solution 1 for WeilConjectures.Etale.elemFib_geometric_fibre_data
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:39:19.136221+00:00
-- url     : https://prove2.me/submissions/1bb470e0-c197-4279-92fe-a9d6d975e91c

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.elemFib_geometric_fibre_data`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

open WeilConjectures WeilConjectures.Etale in

/-- The geometric fibre of an elementary fibration -/
theorem _root_.solution {A : Type} [CommRing A] (D : ElemFibData A)
    {W : Scheme.{0}} (a : W ⟶ D.X) [IsOpenImmersion a] [SmoothOfRelativeDimension 1 (a ≫ D.f)]
    {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    IsProper (pullback.snd D.f s) ∧ ∃ (Zc : Scheme.{0}) (i : Zc ⟶ pullback D.f s) (_ : IsClosedImmersion i)
      (e : pullback a (pullback.fst D.f s) ≅ (openCompl i).toScheme),
      e.hom ≫ jCompl i = pullback.snd a (pullback.fst D.f s) ∧
        SmoothOfRelativeDimension 1 (jCompl i ≫ pullback.snd D.f s) := by
  have hP : IsProper D.f := by rw [← D.fac]; infer_instance
  refine ⟨inferInstance, ?_⟩
  let Y := pullback D.f s
  let as := pullback.snd a (pullback.fst D.f s)
  let C : TopologicalSpace.Closeds Y :=
    ⟨(Set.range as)ᶜ, as.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  have hri : Set.range i = (Set.range as)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hO : as.opensRange = openCompl i := by
    ext x
    change x ∈ Set.range as ↔ x ∈ (Set.range i)ᶜ
    rw [hri, compl_compl]
  let e : pullback a (pullback.fst D.f s) ≅ (openCompl i).toScheme :=
    as.isoOpensRange ≪≫ Y.isoOfEq hO
  have he : e.hom ≫ jCompl i = as := by
    simp [e, jCompl]
  refine ⟨_, i, inferInstance, e, he, ?_⟩

  have hpb : IsPullback (pullback.fst a (pullback.fst D.f s))
      (as ≫ pullback.snd D.f s) (a ≫ D.f) s :=
    (IsPullback.of_hasPullback a (pullback.fst D.f s)).paste_vert
      (IsPullback.of_hasPullback D.f s)
  have hs : SmoothOfRelativeDimension 1 (as ≫ pullback.snd D.f s) :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hpb inferInstance
  have hj : jCompl i ≫ pullback.snd D.f s = e.inv ≫ as ≫ pullback.snd D.f s := by
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc]
  rw [hj]
  have h0 := smoothOfRelativeDimension_comp (n := 0) (m := 1) e.inv
    (as ≫ pullback.snd D.f s)
  simpa only [zero_add] using h0
end

end
