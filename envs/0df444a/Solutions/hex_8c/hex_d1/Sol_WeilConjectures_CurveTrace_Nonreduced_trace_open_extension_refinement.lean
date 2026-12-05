-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.trace_open_extension_refinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:56:25.200236+00:00
-- url     : https://prove2.me/submissions/26730bda-d730-4067-b5cb-15ae7f3a5a15

import Mathlib
import Theorems.hex_d1.hex_66.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_degree_pullback_iso
import Theorems.hex_08.hex_19.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_pullback_comp
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
import Theorems.hex_33.hex_e6.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_models_iso_over
import Theorems.hex_81.hex_1d.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_coordinates_open_other_component_zero
import Theorems.hex_3a.hex_2f.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_forgetSupport_comp
import Theorems.hex_db.hex_e9.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_reduction_forget_support
import Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.trace_open_extension_refinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem dU_generic {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (hdense : DenseRange j)
    [IrreducibleSpace X] [IrreducibleSpace P] : j (genericPoint X) = genericPoint P := by
  have h1 : Set.range j ⊆ closure {j (genericPoint X)} := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure ({genericPoint X} : Set X) := by
      rw [(genericPoint_spec X).def]; trivial
    exact map_mem_closure j.continuous hx (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl)
  have h2 : closure {j (genericPoint X)} = (⊤ : Set P) := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_range]
    exact closure_minimal h1 isClosed_closure
  exact (show IsGenericPoint (j (genericPoint X)) (⊤ : Set P) from h2).eq (genericPoint_spec P)

private theorem dU_generic_surj {X Y : Scheme.{0}} (f : X ⟶ Y) (hf : Function.Surjective f)
    [IrreducibleSpace X] [IrreducibleSpace Y] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hf.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)

/-- Trace of a class supported in a component open, read on a smooth refinement -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {X Q Ub : Scheme.{0}}
    (j : X ⟶ Q) [IsOpenImmersion j] (q : Q ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (D : Construction j q n hn) (i : irreducibleComponents X) (U : X.Opens) (hU : (U : Set X).Nonempty)
    (hSub : (U : Set X) ⊆ (i : Set X)) [IrreducibleSpace (reducedOpen (U.ι ≫ j))]
    (jUb : reducedOpen (U.ι ≫ j) ⟶ Ub) [IsOpenImmersion jUb] {r : Ub ⟶ reduction Q} [IsFinite r]
    (hr : IsPullback (𝟙 _) jUb (reducedOpenMap (U.ι ≫ j)) r)
    (c : Ub ⟶ Spec (.of k)) (hc : r ≫ reductionInclusion Q ≫ q = c) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [IsIntegral Ub]
    [IsIso (muRestriction U.ι n)] [IsIso (muRestriction (U.ι ≫ j) n)] (w : HcTwo (U.ι ≫ j) n) :
    trace D (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w) =
      (genericMultiplicity X i : ZMod n) * WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod c n hn
        (pullbackCoeff (r ≫ reductionInclusion Q) (betaMu (r ≫ reductionInclusion Q) n) 2
          (forgetSupport (U.ι ≫ j) n w)) := by

  have hirr : IsIrreducible (U : Set X) := ⟨hU, i.2.1.2.open_subset U.2 hSub⟩
  have : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace hirr
  have hgenComp : ∀ r' : irreducibleComponents U.toScheme, r'.2.1.genericPoint = genericPoint U.toScheme := by
    intro r'
    have hcomp : r'.val = Set.univ := (Set.subset_univ _).antisymm
      (r'.property.2 (IrreducibleSpace.isIrreducible_univ U.toScheme) (Set.subset_univ _))
    have h1 : IsGenericPoint r'.property.1.genericPoint Set.univ :=
      (genericPoints.isGenericPoint_ofComponent r').def.trans hcomp
    exact h1.eq (genericPoint_spec U.toScheme)
  have hiClosed : IsClosed (i : Set X) := isClosed_of_mem_irreducibleComponents _ i.2
  have hUi : U.ι (genericPoint U.toScheme) = i.2.1.genericPoint := by
    have hcl := (genericPoint_spec U.toScheme).image U.ι.continuous
    rw [Set.image_univ, Scheme.Opens.range_ι] at hcl
    have hclU : closure (U : Set X) = (i : Set X) := by
      refine le_antisymm (hiClosed.closure_subset_iff.mpr hSub) ?_
      have h := subset_closure_inter_of_isPreirreducible_of_isOpen i.2.1.2 U.2
        ⟨hU.some, hSub hU.some_mem, hU.some_mem⟩
      exact h.trans (closure_mono Set.inter_subset_right)
    rw [hclU] at hcl
    have hi : IsGenericPoint i.2.1.genericPoint (i : Set X) := by
      have h := i.2.1.isGenericPoint_genericPoint_closure
      rwa [hiClosed.closure_eq] at h
    exact hcl.eq hi
  have hsurj : Function.Surjective (reducedSourceMap (U.ι ≫ j)) := by
    rw [← Set.range_eq_univ]
    change Set.range (pullback.fst (U.ι ≫ j) (reductionInclusion Q)) = Set.univ
    rw [Scheme.Pullback.range_fst, (reductionInclusion_isHomeomorph Q).surjective.range_eq,
      Set.preimage_univ]
  have hRU : reducedSourceMap (U.ι ≫ j) (genericPoint (reducedOpen (U.ι ≫ j))) = genericPoint U.toScheme :=
    dU_generic_surj _ hsurj
  have hdUb : DenseRange jUb := jUb.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hgenUb : jUb (genericPoint (reducedOpen (U.ι ≫ j))) = genericPoint Ub := dU_generic jUb hdUb
  have hw : jUb ≫ r = reducedOpenMap (U.ι ≫ j) := hr.w.symm.trans (Category.id_comp _)
  have hsq : jUb ≫ r ≫ reductionInclusion Q = reducedSourceMap (U.ι ≫ j) ≫ U.ι ≫ j := by
    rw [← Category.assoc, hw]
    exact pullback.condition.symm

  have hPr : IsProper (r ≫ reductionInclusion Q ≫ q) := by rw [hc]; infer_instance
  have hSm : SmoothOfRelativeDimension 1 (r ≫ reductionInclusion Q ≫ q) := by rw [hc]; infer_instance
  have hres : Function.Bijective (r.residueFieldMap (genericPoint Ub)) := by
    have h1 : IsIso ((jUb ≫ r).residueFieldMap (genericPoint (reducedOpen (U.ι ≫ j)))) := by
      rw [hw]; infer_instance
    have h1' : IsIso (r.residueFieldMap (jUb (genericPoint (reducedOpen (U.ι ≫ j)))) ≫
        jUb.residueFieldMap (genericPoint (reducedOpen (U.ι ≫ j)))) := by
      rw [← Scheme.residueFieldMap_comp]; exact h1
    have hr' : IsIso (r.residueFieldMap (jUb (genericPoint (reducedOpen (U.ι ≫ j))))) :=
      IsIso.of_isIso_comp_right (r.residueFieldMap (jUb (genericPoint (reducedOpen (U.ι ≫ j)))))
        (jUb.residueFieldMap (genericPoint (reducedOpen (U.ι ≫ j))))
    have hr'' : IsIso (r.residueFieldMap (genericPoint Ub)) := by rw [← hgenUb]; exact hr'
    exact ConcreteCategory.bijective_of_isIso _
  have hkey : reductionInclusion Q (r (genericPoint Ub)) = j (i.2.1.genericPoint) := by
    have h := congrArg (fun f => f (genericPoint (reducedOpen (U.ι ≫ j)))) hsq
    simp only [Scheme.Hom.comp_apply] at h
    rw [← hgenUb, h, hRU, hUi]
  let M1 : NormalizedComponents (U.ι ≫ j) q := {
    curve := fun _ ↦ Ub
    integral := fun _ ↦ inferInstance
    map := fun _ ↦ r
    finite := fun _ ↦ inferInstance
    proper := fun _ ↦ hPr
    smooth := fun _ ↦ hSm
    generic_image := by
      intro r'
      change reductionInclusion Q (r (genericPoint Ub)) = j (U.ι r'.2.1.genericPoint)
      rw [hgenComp r', hUi]
      exact hkey
    generic_residue := fun _ ↦ hres }
  let N := D.normalized
  let M2 : NormalizedComponents (U.ι ≫ j) q := {
    curve := fun _ ↦ N.curve i
    integral := fun _ ↦ N.integral i
    map := fun _ ↦ N.map i
    finite := fun _ ↦ N.finite i
    proper := fun _ ↦ N.proper i
    smooth := fun _ ↦ N.smooth i
    generic_image := by
      intro r'
      have h := N.generic_image i
      change (N.map i ≫ reductionInclusion Q) _ = j (U.ι r'.2.1.genericPoint)
      rw [hgenComp r', hUi]
      exact h
    generic_residue := fun _ ↦ N.generic_residue i }
  let r0 : irreducibleComponents U.toScheme :=
    ⟨Set.univ, ⟨IrreducibleSpace.isIrreducible_univ U.toScheme, fun t _ _ ↦ Set.subset_univ t⟩⟩
  obtain ⟨e, he⟩ := normalizedComponent_models_iso_over M1 M2 r0
  let e' : Ub ≅ N.curve i := e
  have he' : e'.hom ≫ N.map i = r := he

  let : Fintype (irreducibleComponents X) := D.componentsFinite
  have : IsIso (muRestriction j n) := muRestriction_isIso j q n hn
  have hRoots : IsIso (muRestriction (reducedOpenMap j) n) := D.rootsIso
  have htr : trace D (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w) =
      (genericMultiplicity X i : ZMod n) * coordinates D (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w) i := by
    change ∑ i', (genericMultiplicity X i' : ZMod n) *
      coordinates D (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w) i' = _
    rw [Finset.sum_eq_single i
      (fun b _ hb ↦ by rw [q2_coordinates_open_other_component_zero D i b (Ne.symm hb) U hSub w, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  have hco : coordinates D (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w) i =
      componentDegree N n hn i (forgetSupport (reducedOpenMap j) n
        (reductionRestriction j n (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w))) := rfl
  have h12 : forgetSupport (reducedOpenMap j) n
      (reductionRestriction j n (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w)) =
      pullbackCoeff (reductionInclusion Q) (betaMu (reductionInclusion Q) n) 2 (forgetSupport (U.ι ≫ j) n w) :=
    (q2_reduction_forget_support j q n hn _).symm.trans (congrArg _ (q2_forgetSupport_comp U.ι j q n hn w))
  rw [htr, hco, h12]
  congr 1
  have : IsIntegral (N.curve i) := N.integral i
  have : IsProper (N.map i ≫ reductionInclusion Q ≫ q) := N.proper i
  have : SmoothOfRelativeDimension 1 (N.map i ≫ reductionInclusion Q ≫ q) := N.smooth i
  change WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod (N.map i ≫ reductionInclusion Q ≫ q) n hn
      (pullbackCoeff (N.map i) (betaMu (N.map i) n) 2
        (pullbackCoeff (reductionInclusion Q) (betaMu (reductionInclusion Q) n) 2
          (forgetSupport (U.ι ≫ j) n w))) = _
  have hf : e'.hom ≫ N.map i ≫ reductionInclusion Q ≫ q = c := by
    rw [← hc, ← he', Category.assoc]
  rw [← he', kummer_pullback_comp (reductionInclusion Q) (e'.hom ≫ N.map i) q n hn 2,
    kummer_pullback_comp (N.map i) e'.hom (reductionInclusion Q ≫ q) n hn 2,
    kummer_degree_pullback_iso e'.hom c (N.map i ≫ reductionInclusion Q ≫ q) hf n hn]

end WeilConjectures.CurveTrace.Nonreduced
end

end
