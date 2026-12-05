-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_with_closed_bad_loci
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:22.98196+00:00
-- url     : https://prove2.me/submissions/6c980b0a-17c8-48f2-b52e-e9d1311e3ccc

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace
import Theorems.hex_f8.hex_fb.Thm_WeilConjectures_Etale_CurveCd_isReduced_vanishingIdeal_subscheme
import Theorems.hex_a9.hex_5c.Thm_WeilConjectures_Etale_Embed_isIso_residueFieldMap_of_isPreimmersion
import Theorems.hex_cb.hex_97.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_finite_smooth_normalization_of_integral_proper_curve_with_smooth_fibres
import Theorems.hex_f3.hex_70.Thm_WeilConjectures_CurveTrace_Nonreduced_reducedCompactification_dim_dense
import Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_with_closed_bad_loci`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open WeilConjectures.Etale
open WeilConjectures.Etale.CurveCd (isReduced_vanishingIdeal_subscheme)
open WeilConjectures.Etale.Embed (isIso_residueFieldMap_of_isPreimmersion)

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem component_dimension_eq_one {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : f.HasRelativeDimension 1) (C : irreducibleComponents X) :
    topologicalKrullDim C.val = 1 := by
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  have hbase : f ⁻¹' ({s} : Set (Spec (.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  let e : f.fiber s ≃ₜ X :=
    (f.fiberHomeo s).trans ((Homeomorph.setCongr hbase).trans (Homeomorph.Set.univ X))
  have hC : (C.val ∩ Set.range e).Nonempty := by
    rw [e.surjective.range_eq, Set.inter_univ]
    exact C.property.1.nonempty
  let CF : irreducibleComponents (f.fiber s) :=
    ⟨e ⁻¹' C.val, preimage_mem_irreducibleComponents C.property e.isOpenEmbedding hC⟩
  let eC : CF.val ≃ₜ C.val := e.subtype (fun _ => Iff.rfl)
  exact (eC.isHomeomorph.topologicalKrullDim_eq eC).symm.trans (hf.2 s CF)

private def reducedSourceHomeomorph {X P : Scheme.{0}} (j : X ⟶ P) :
    reducedOpen j ≃ₜ X := by
  have hr : Function.Surjective (reducedSourceMap j) := by
    rw [← Set.range_eq_univ]
    change Set.range (pullback.fst j (reductionInclusion P)) = Set.univ
    rw [Scheme.Pullback.range_fst, (reductionInclusion_isHomeomorph P).surjective.range_eq,
      Set.preimage_univ]
  have : IsClosedImmersion (reducedSourceMap j) := by
    change IsClosedImmersion (pullback.fst j (reductionInclusion P))
    infer_instance
  exact (reducedSourceMap j).isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective hr

/-- Normalized components whose non-injectivity loci are closed and avoid the generic points -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k)) [IsProper p]
    (hdense : DenseRange j) (hCurve : (j ≫ p).HasRelativeDimension 1) :
    ∃ N : NormalizedComponents j p, ∀ i : irreducibleComponents X,
      ∃ B : Set (reduction P), IsClosed B ∧ B ⊆ Set.range (N.map i) ∧
        (letI : IsIntegral (N.curve i) := N.integral i
         N.map i (genericPoint (N.curve i)) ∉ B) ∧
        ∀ (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ reduction P),
          s default ∉ B → Subsingleton (FibPt (N.map i) s) := by
  let e := reducedSourceHomeomorph j
  let u : X → reduction P := (reducedOpenMap j) ∘ e.symm
  have hu : IsOpenEmbedding u :=
    (reducedOpenMap j).isOpenEmbedding.comp e.symm.isOpenEmbedding
  have heq (x : X) : reductionInclusion P (u x) = j x := by
    have h : reducedSourceMap j ≫ j = reducedOpenMap j ≫ reductionInclusion P :=
      pullback.condition
    have ht := congrArg (fun (f : reducedOpen j ⟶ P) => f (e.symm x)) h
    have hx : reducedSourceMap j (e.symm x) = x := e.apply_symm_apply x
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx] at ht
    exact ht.symm
  have hData (C : irreducibleComponents X) :
      ∃ (N : Scheme.{0}) (a : N ⟶ reduction P) (_ : IsIntegral N),
        IsFinite a ∧ IsProper (a ≫ reductionInclusion P ≫ p) ∧
        SmoothOfRelativeDimension 1 (a ≫ reductionInclusion P ≫ p) ∧
        (a ≫ reductionInclusion P) (genericPoint N) = j C.property.1.genericPoint ∧
        Function.Bijective (a.residueFieldMap (genericPoint N)) ∧
        ∃ B : Set (reduction P), IsClosed B ∧ B ⊆ Set.range a ∧
          a (genericPoint N) ∉ B ∧
          ∀ (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ reduction P),
            s default ∉ B → Subsingleton (FibPt a s) := by
    let x : X := C.property.1.genericPoint
    let z := u x
    let D : Closeds (reduction P) := ⟨closure {z}, isClosed_closure⟩
    let I := Scheme.IdealSheafData.vanishingIdeal D
    let Y := I.subscheme
    let v : Y ⟶ reduction P := I.subschemeι
    let cY := v ≫ reductionInclusion P ≫ p
    have hRange : Set.range v = (D : Set (reduction P)) := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    let eY : Y ≃ₜ ↥(D : Set (reduction P)) :=
      v.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
    have : IrreducibleSpace ↥(D : Set (reduction P)) :=
      (isIrreducible_iff_irreducibleSpace).mp isIrreducible_singleton.closure
    have : Nonempty Y := ⟨eY.symm ⟨z, subset_closure rfl⟩⟩
    have : IrreducibleSpace Y := eY.isOpenEmbedding.irreducibleSpace
    have : IsReduced Y := isReduced_vanishingIdeal_subscheme D
    have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
    have : IsProper cY := inferInstance
    have hUpper : topologicalKrullDim Y ≤ 1 :=
      v.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans
        (reducedCompactification_dim_dense j p hdense hCurve).1
    have hx : IsGenericPoint x C.val := genericPoints.isGenericPoint_ofComponent C
    have hMaps (y : C.val) : u y.val ∈ (D : Set (reduction P)) :=
      specializes_iff_mem_closure.mp ((hx.specializes y.property).map hu.continuous)
    have hInd : IsInducing (Set.codRestrict (fun y : C.val => u y.val) (D : Set (reduction P)) hMaps) :=
      (hu.isInducing.comp IsInducing.subtypeVal).codRestrict hMaps
    have hLower := hInd.topologicalKrullDim_le
    rw [component_dimension_eq_one (j ≫ p) hCurve C,
        ← eY.isHomeomorph.topologicalKrullDim_eq eY] at hLower
    have hDim : topologicalKrullDim Y = 1 := le_antisymm hUpper hLower
    obtain ⟨N, w, hN, hfin, hprop, hsmooth, hwgen, hwres, hsurj, hsingle⟩ :=
      exists_finite_smooth_normalization_of_integral_proper_curve_with_smooth_fibres cY hDim
    let a := w ≫ v
    have hvgen : v (genericPoint Y) = z := by
      have h := (genericPoint_spec Y).image v.continuous
      rw [Set.image_univ, hRange, D.isClosed.closure_eq] at h
      exact h.eq (show IsGenericPoint z (D : Set (reduction P)) from isGenericPoint_closure)
    have hImage : (a ≫ reductionInclusion P) (genericPoint N) = j x := by
      change reductionInclusion P (v (w (genericPoint N))) = j x
      rw [hwgen, hvgen]
      exact heq x
    have hIso : IsIso (a.residueFieldMap (genericPoint N)) := by
      letI : IsIso (v.residueFieldMap (w (genericPoint N))) :=
        isIso_residueFieldMap_of_isPreimmersion v _
      letI : IsIso (w.residueFieldMap (genericPoint N)) := hwres
      change IsIso ((w ≫ v).residueFieldMap (genericPoint N))
      rw [Scheme.residueFieldMap_comp]
      exact inferInstanceAs (IsIso
        (v.residueFieldMap (w (genericPoint N)) ≫ w.residueFieldMap (genericPoint N)))
    have haProper : IsProper (a ≫ reductionInclusion P ≫ p) := by
      simpa only [a, cY, Category.assoc] using hprop
    have haSmooth : SmoothOfRelativeDimension 1 (a ≫ reductionInclusion P ≫ p) := by
      simpa only [a, cY, Category.assoc] using hsmooth
    let B : Set (reduction P) := v '' ((cY.smoothLocus : Set Y)ᶜ)
    have hBclosed : IsClosed B := v.isClosedMap _ cY.smoothLocus.isOpen.isClosed_compl
    have hBrange : B ⊆ Set.range a := by
      rintro _ ⟨y, -, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, rfl⟩
    have hBgen : a (genericPoint N) ∉ B := by
      rintro ⟨y, hy, he⟩
      change v y = v (w (genericPoint N)) at he
      have hyeq := v.isClosedEmbedding.injective he
      rw [hyeq, hwgen] at hy
      exact hy cY.genericPoint_mem_smoothLocus_of_perfectField
    have hBsingle (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ reduction P)
        (hs : s default ∉ B) : Subsingleton (FibPt a s) := by
      refine ⟨fun t₁ t₂ => Subtype.ext ?_⟩
      let sy := t₂.val ≫ w
      have ht : t₁.val ≫ w = sy := (cancel_mono v).mp (by
        rw [Category.assoc, show w ≫ v = a from rfl, t₁.property]
        change s = (t₂.val ≫ w) ≫ v
        rw [Category.assoc, show w ≫ v = a from rfl, t₂.property])
      have hsmoothY : sy default ∈ cY.smoothLocus := by
        by_contra hbad
        apply hs
        refine ⟨sy default, hbad, ?_⟩
        change (sy ≫ v) default = s default
        rw [show sy ≫ v = s from (Category.assoc _ _ _).trans t₂.property]
      have hsY := hsingle Ω sy hsmoothY
      exact congrArg (fun u : FibPt w sy => u.val) (hsY.elim ⟨t₁.val, ht⟩ ⟨t₂.val, rfl⟩)
    exact ⟨N, a, hN, inferInstance, haProper, haSmooth, hImage,
      ConcreteCategory.bijective_of_isIso _, B, hBclosed, hBrange, hBgen, hBsingle⟩
  choose N a hI hfin hprop hsmooth himage hres B hclosed hBrange hBgen hsingle using hData
  exact ⟨⟨N, hI, a, hfin, hprop, hsmooth, himage, hres⟩,
    fun i => ⟨B i, hclosed i, hBrange i, hBgen i, hsingle i⟩⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
