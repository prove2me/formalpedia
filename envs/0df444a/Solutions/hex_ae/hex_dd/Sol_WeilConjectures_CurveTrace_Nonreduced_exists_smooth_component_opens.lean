-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.exists_smooth_component_opens
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:29:54.046013+00:00
-- url     : https://prove2.me/submissions/5a7d19b2-67b1-406f-98a3-2339a77459b1

import Mathlib
import Definitions.hex_b0.hex_91.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenRelativeDimensionOne
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Theorems.hex_f1.hex_47.Thm_WeilConjectures_Etale_CurveCd_smoothOfRelativeDimension_of_smooth
import Theorems.hex_fd.hex_a5.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_closure_le
import Theorems.hex_ed.hex_c9.Thm_WeilConjectures_CurveTrace_Nonreduced_curve_topologicalKrullDim_le_one
import Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.exists_smooth_component_opens`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.CurveTrace.Nonreduced.fibreHomeomorphOverField from Definitions.hex_b0.hex_91.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenRelativeDimensionOne
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

namespace WeilConjectures.CurveTrace.Nonreduced
open private fibreHomeomorphOverField from Definitions.hex_b0.hex_91.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenRelativeDimensionOne

private theorem dim_component_over_field {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : f.HasRelativeDimension 1) (C : irreducibleComponents X) :
    topologicalKrullDim C.val = 1 := by
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  let e := fibreHomeomorphOverField f s
  have hC : (C.val ∩ Set.range e).Nonempty := by
    rw [e.surjective.range_eq, Set.inter_univ]
    exact C.property.1.nonempty
  let CF : irreducibleComponents (f.fiber s) :=
    ⟨e ⁻¹' C.val, preimage_mem_irreducibleComponents C.property e.isOpenEmbedding hC⟩
  let eC : CF.val ≃ₜ C.val := e.subtype (fun _ => Iff.rfl)
  exact (eC.isHomeomorph.topologicalKrullDim_eq eC).symm.trans (hf.2 s CF)

private theorem relativeDimensionOne_of_irreducible {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X = 1) : f.HasRelativeDimension 1 := by
  refine ⟨inferInstance, fun s C ↦ ?_⟩
  let e := fibreHomeomorphOverField f s
  have hIrred : IsIrreducible (Set.univ : Set (f.fiber s)) := by
    have him := (IrreducibleSpace.isIrreducible_univ X).image e.symm e.symm.continuous.continuousOn
    simpa only [Set.image_univ, e.symm.surjective.range_eq] using him
  have hC : C.val = Set.univ := (Set.subset_univ _).antisymm (C.property.2 hIrred (Set.subset_univ _))
  have eq : C.val ≃ₜ X := (Homeomorph.setCongr hC).trans ((Homeomorph.Set.univ _).trans e)
  exact (eq.isHomeomorph.topologicalKrullDim_eq eq).trans hdim

set_option backward.isDefEq.respectTransparency false in

theorem q2_open_relativeDimension_one {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : f.HasRelativeDimension 1)
    (i : irreducibleComponents X) (U : X.Opens)
    (hU : (U : Set X).Nonempty) (hSub : (U : Set X) ⊆ (i : Set X)) :
    (U.ι ≫ f).HasRelativeDimension 1 := by
  have : LocallyOfFiniteType f := hf.1
  let η := i.property.1.genericPoint
  have hη : IsGenericPoint η i.val := genericPoints.isGenericPoint_ofComponent i
  have hm : η ∈ U := by
    obtain ⟨x, hx⟩ := hU
    exact (hη.mem_open_set_iff U.isOpen).mpr ⟨x, hSub hx, hx⟩
  let ξ : U := ⟨η, hm⟩
  have hξ : IsGenericPoint ξ (Set.univ : Set U) := by
    change closure {ξ} = Set.univ
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton]
    change Subtype.val ⁻¹' closure {η} = Set.univ
    rw [hη.def]
    exact Set.eq_univ_of_forall (fun x ↦ hSub x.property)
  have : IrreducibleSpace U.toScheme := (irreducibleSpace_def U.toScheme).mpr hξ.isIrreducible
  have hcl : closure (U : Set X) = i.val := by
    refine (closure_minimal hSub (isClosed_of_mem_irreducibleComponents _ i.property)).antisymm ?_
    rw [← hη.def]
    exact closure_mono (Set.singleton_subset_iff.mpr hm)
  have hLower := WeilConjectures.Etale.DimClosure.topologicalKrullDim_closure_le_of_isOpen f U.isOpen
  rw [hcl, dim_component_over_field f hf i] at hLower
  have hUpper := U.ι.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  have hDim : topologicalKrullDim U.toScheme = 1 :=
    (hUpper.trans (curve_topologicalKrullDim_le_one f hf)).antisymm hLower
  exact relativeDimensionOne_of_irreducible (U.ι ≫ f) hDim

end WeilConjectures.CurveTrace.Nonreduced
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem cp_isReduced_reduction (X : Scheme.{0}) :
    AlgebraicGeometry.IsReduced (reduction X) := by
  have : ∀ U : X.affineOpens,
      AlgebraicGeometry.IsReduced (X.nilradical.subschemeCover.openCover.X U) := fun U => by
    have : _root_.IsReduced (Γ(X, U) ⧸ X.nilradical.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (by
        change (Ideal.radical _).IsRadical
        exact Ideal.radical_isRadical _)
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Γ(X, U) ⧸ X.nilradical.ideal U))))
  exact IsReduced.of_openCover _ X.nilradical.subschemeCover.openCover

private theorem cp_ambient_dim {k : Type} [Field k] {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k)) [IsProper p]
    (hdense : DenseRange j) (hCurve : (j ≫ p).HasRelativeDimension 1) :
    topologicalKrullDim P ≤ 1 := by
  have hP := WeilConjectures.Etale.RfShriek.topologicalKrullDim_closure_le j p
  have hcl : closure (Set.range j.base) = Set.univ := hdense.closure_range
  rw [hcl, (Homeomorph.Set.univ P).isHomeomorph.topologicalKrullDim_eq] at hP
  exact hP.trans (curve_topologicalKrullDim_le_one (j ≫ p) hCurve)

private theorem cp_component_dimension_eq_one {k : Type} [Field k] {X : Scheme.{0}}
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

private theorem cp_dim_of_irreducible {k : Type} [Field k] {U : Scheme.{0}}
    (f : U ⟶ Spec (.of k)) (hf : f.HasRelativeDimension 1) [IrreducibleSpace U] :
    topologicalKrullDim U = 1 := by
  let C : irreducibleComponents U :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ U, fun _ _ _ => Set.subset_univ _⟩
  have h := cp_component_dimension_eq_one f hf C
  rwa [(Homeomorph.Set.univ U).isHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ U)] at h

private def cp_reducedSourceHomeomorph {X P : Scheme.{0}} (j : X ⟶ P) :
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

private theorem cp_reducedSourceHomeomorph_apply {X P : Scheme.{0}} (j : X ⟶ P)
    (x : reducedOpen j) : cp_reducedSourceHomeomorph j x = reducedSourceMap j x := rfl

private theorem cp_component_open {X : Scheme.{0}} [Finite (irreducibleComponents X)]
    (i : irreducibleComponents X) :
    IsOpen (⋃ c ∈ {c : irreducibleComponents X | c ≠ i}, (c : Set X))ᶜ ∧
      (⋃ c ∈ {c : irreducibleComponents X | c ≠ i}, (c : Set X))ᶜ.Nonempty ∧
      (⋃ c ∈ {c : irreducibleComponents X | c ≠ i}, (c : Set X))ᶜ ⊆ (i : Set X) := by
  refine ⟨?_, ?_, ?_⟩
  · exact isOpen_compl_iff.mpr ((Set.toFinite _).isClosed_biUnion fun c _ =>
      isClosed_of_mem_irreducibleComponents _ c.2)
  · refine ⟨i.2.1.genericPoint, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
    intro c hc hmem
    have hcl : closure ({i.2.1.genericPoint} : Set X) = (i : Set X) :=
      i.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ i.2)
    have hic : (i : Set X) ⊆ (c : Set X) := by
      rw [← hcl]
      exact (isClosed_of_mem_irreducibleComponents _ c.2).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hmem)
    exact hc (Subtype.ext (le_antisymm (i.2.2 c.2.1 hic) hic))
  · intro x hx
    let c : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    by_cases hc : c = i
    · rw [← hc]
      exact mem_irreducibleComponent
    · exact (hx (Set.mem_biUnion (s := {c : irreducibleComponents X | c ≠ i}) (t := fun c => (c : Set X))
        hc mem_irreducibleComponent)).elim

/-- Nonempty opens in each component of a curve with smooth irreducible reduction -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {X Q : Scheme.{0}}
    (j : X ⟶ Q) [IsOpenImmersion j] (q : Q ⟶ Spec (.of k)) [IsProper q] (hdense : DenseRange j)
    [Flat (j ≫ q)] [LocallyOfFinitePresentation (j ≫ q)] [QuasiCompact (j ≫ q)]
    (hCurve : (j ≫ q).HasRelativeDimension 1) [Fintype (irreducibleComponents X)] :
    topologicalKrullDim Q ≤ 1 ∧ ∃ U : irreducibleComponents X → X.Opens,
      (∀ i, (U i : Set X).Nonempty) ∧ (∀ i, (U i : Set X) ⊆ (i : Set X)) ∧
      (∀ i, IrreducibleSpace (U i).toScheme) ∧ (∀ i, IrreducibleSpace (reducedOpen ((U i).ι ≫ j))) ∧
      (∀ i, SmoothOfRelativeDimension 1 (reducedOpenMap ((U i).ι ≫ j) ≫ reductionInclusion Q ≫ q)) := by
  refine ⟨cp_ambient_dim j q hdense hCurve, ?_⟩
  have : AlgebraicGeometry.IsReduced (reduction Q) := cp_isReduced_reduction Q
  have : AlgebraicGeometry.IsReduced (reducedOpen j) := isReduced_of_isOpenImmersion (reducedOpenMap j)
  let f : reducedOpen j ⟶ Spec (.of k) := reducedOpenMap j ≫ reductionInclusion Q ≫ q
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hS : Dense (f.smoothLocus : Set (reducedOpen j)) := f.dense_smoothLocus_of_perfectField
  let e := cp_reducedSourceHomeomorph j
  let S' : Set X := e '' (f.smoothLocus : Set (reducedOpen j))
  have hS'open : IsOpen S' := e.isOpenMap _ f.smoothLocus.2
  have hS'dense : Dense S' := e.surjective.denseRange.dense_image e.continuous hS
  let W : irreducibleComponents X → Set X := fun i =>
    (⋃ c ∈ {c : irreducibleComponents X | c ≠ i}, (c : Set X))ᶜ
  have hW : ∀ i, IsOpen (W i) ∧ (W i).Nonempty ∧ W i ⊆ (i : Set X) := fun i => cp_component_open i
  let U : irreducibleComponents X → X.Opens := fun i => ⟨W i ∩ S', (hW i).1.inter hS'open⟩
  have hne : ∀ i, (U i : Set X).Nonempty := fun i =>
    hS'dense.inter_open_nonempty (W i) (hW i).1 (hW i).2.1
  have hsub : ∀ i, (U i : Set X) ⊆ (i : Set X) := fun i _ hx => (hW i).2.2 hx.1
  have hirrU : ∀ i, IrreducibleSpace (U i).toScheme := fun i => by
    have hirr : IsIrreducible (U i : Set X) :=
      ⟨hne i, i.2.1.2.open_subset (U i).2 (hsub i)⟩
    exact Subtype.irreducibleSpace hirr
  have hirrR : ∀ i, IrreducibleSpace (reducedOpen ((U i).ι ≫ j)) := fun i => by
    have := hirrU i
    let ei := cp_reducedSourceHomeomorph ((U i).ι ≫ j)
    have : Nonempty (reducedOpen ((U i).ι ≫ j)) :=
      ⟨ei.symm ⟨(hne i).some, (hne i).some_mem⟩⟩
    exact ei.isOpenEmbedding.irreducibleSpace
  refine ⟨U, hne, hsub, hirrU, hirrR, fun i => ?_⟩
  have := hirrU i
  have := hirrR i
  let φ : reducedOpen ((U i).ι ≫ j) ⟶ reducedOpen j :=
    pullback.map ((U i).ι ≫ j) (reductionInclusion Q) j (reductionInclusion Q) (U i).ι (𝟙 _) (𝟙 _)
      (by simp) (by simp)
  have hφ : φ ≫ reducedOpenMap j = reducedOpenMap ((U i).ι ≫ j) :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hφ' : φ ≫ reducedSourceMap j = reducedSourceMap ((U i).ι ≫ j) ≫ (U i).ι :=
    pullback.lift_fst _ _ _
  have hmem : ∀ y, φ y ∈ f.smoothLocus := fun y => by
    have h1 : e (φ y) ∈ (U i : Set X) := by
      rw [cp_reducedSourceHomeomorph_apply, ← Scheme.Hom.comp_apply, hφ', Scheme.Hom.comp_apply,
        ← Scheme.Opens.range_ι]
      exact ⟨_, rfl⟩
    obtain ⟨s, hs, hse⟩ := h1.2
    rwa [← e.injective hse]
  have : Smooth (φ ≫ f) := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
    rw [← Scheme.Hom.preimage_smoothLocus_eq φ f]
    exact eq_top_iff.mpr fun y _ => hmem y)
  have hg : reducedOpenMap ((U i).ι ≫ j) ≫ reductionInclusion Q ≫ q = φ ≫ f := by
    change _ = φ ≫ reducedOpenMap j ≫ reductionInclusion Q ≫ q
    rw [reassoc_of% hφ]
  have : Smooth (reducedOpenMap ((U i).ι ≫ j) ≫ reductionInclusion Q ≫ q) := hg ▸ inferInstance
  have hdimU : topologicalKrullDim (U i).toScheme = 1 :=
    cp_dim_of_irreducible ((U i).ι ≫ j ≫ q)
      (q2_open_relativeDimension_one (j ≫ q) hCurve i (U i) (hne i) (hsub i))
  have hdim : topologicalKrullDim (reducedOpen ((U i).ι ≫ j)) = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [(cp_reducedSourceHomeomorph ((U i).ι ≫ j)).isHomeomorph.topologicalKrullDim_eq
      (cp_reducedSourceHomeomorph ((U i).ι ≫ j)), hdimU, Nat.cast_one]
  exact WeilConjectures.Etale.CurveCd.smoothOfRelativeDimension_of_smooth _ 1 hdim

end WeilConjectures.CurveTrace.Nonreduced
end

end
