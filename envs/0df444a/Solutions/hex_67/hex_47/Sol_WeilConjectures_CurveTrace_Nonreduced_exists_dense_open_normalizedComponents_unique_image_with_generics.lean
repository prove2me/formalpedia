-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.exists_dense_open_normalizedComponents_unique_image_with_generics
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:14.828467+00:00
-- url     : https://prove2.me/submissions/502d127a-d4d5-4a71-8489-3da7c0ff2221

import Mathlib
import Theorems.hex_05.hex_6b.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_range_comp_reduction
import Theorems.hex_54.hex_c5.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_jointly_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.exists_dense_open_normalizedComponents_unique_image_with_generics`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
namespace WeilConjectures.CurveTrace.Nonreduced

/-- A dense open subset containing the generic images where each point lies in the image of a single component -/
theorem _root_.solution
    {k : Type} [Field k] {X P : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j]
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (hDense : DenseRange j) :
    ∃ U : (reduction P).Opens, Dense (U : Set (reduction P)) ∧
      (∀ i, letI : IsIntegral (N.curve i) := N.integral i
        N.map i (genericPoint (N.curve i)) ∈ U) ∧
      ∀ y ∈ U, ∃! i : irreducibleComponents X, y ∈ Set.range (N.map i) := by
  classical
  let Y := reduction P
  let R : irreducibleComponents X → Set Y := fun i => Set.range (N.map i)
  let V : irreducibleComponents X → Set Y := fun i => (⋃ r : {r // r ≠ i}, R r.val)ᶜ
  have hR (i : irreducibleComponents X) : IsClosed (R i) := by
    have : IsFinite (N.map i) := N.finite i
    exact (N.map i).isClosedMap.isClosed_range
  have hV (i : irreducibleComponents X) : IsOpen (V i) :=
    (isClosed_iUnion_of_finite (fun r : {r : irreducibleComponents X // r ≠ i} => hR r.val)).isOpen_compl
  let U : Y.Opens := ⟨⋃ i, V i, isOpen_iUnion hV⟩
  have hg (i : irreducibleComponents X) :
      ∃ y : Y, IsGenericPoint y (R i) ∧ y ∈ V i := by
    have : IsIntegral (N.curve i) := N.integral i
    let x := genericPoint (N.curve i)
    let y := N.map i x
    have hy : IsGenericPoint y (R i) := by
      have hh := (genericPoint_spec (N.curve i)).image (N.map i).continuous
      rw [Set.image_univ] at hh
      change IsGenericPoint y (closure (R i)) at hh
      rwa [(hR i).closure_eq] at hh
    refine ⟨y, hy, ?_⟩
    change ¬ y ∈ ⋃ r : {r // r ≠ i}, R r.val
    intro h
    obtain ⟨r, z, hz⟩ := Set.mem_iUnion.mp h
    have hmem : j i.property.1.genericPoint ∈ closure (j '' (r.val : Set X)) := by
      rw [← normalizedComponent_range_comp_reduction N r.val]
      refine ⟨z, ?_⟩
      have hx := N.generic_image i
      change reductionInclusion P (N.map i x) = j i.property.1.genericPoint at hx
      simpa only [Scheme.Hom.comp_apply] using (congrArg (reductionInclusion P) hz).trans hx
    have hclosed : IsClosed (r.val : Set X) :=
      isClosed_of_mem_irreducibleComponents _ r.val.property
    have hx : i.property.1.genericPoint ∈ (r.val : Set X) := by
      rw [← hclosed.closure_eq, j.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image]
      exact hmem
    have hsub : (i : Set X) ⊆ (r.val : Set X) := by
      rw [← (genericPoints.isGenericPoint_ofComponent i).def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx) hclosed
    have heq : (i : Set X) = (r.val : Set X) :=
      hsub.antisymm (i.property.2 r.val.property.1 hsub)
    exact r.property (Subtype.ext heq.symm)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨i, z, hz⟩ := normalizedComponents_jointly_surjective N hDense y
    obtain ⟨η, hη, hηV⟩ := hg i
    have hηU : η ∈ (U : Set Y) := Set.mem_iUnion.mpr ⟨i, hηV⟩
    apply (closure_mono (Set.singleton_subset_iff.mpr hηU))
    rw [hη.def]
    exact ⟨z, hz⟩
  · intro i
    have : IsIntegral (N.curve i) := N.integral i
    obtain ⟨η, hη, hηV⟩ := hg i
    have : IsFinite (N.map i) := N.finite i
    have h := (genericPoint_spec (N.curve i)).image (N.map i).continuous
    rw [Set.image_univ] at h
    change IsGenericPoint (N.map i (genericPoint (N.curve i))) (closure (R i)) at h
    rw [(hR i).closure_eq] at h
    rw [h.eq hη]
    exact Set.mem_iUnion.mpr ⟨i,hηV⟩
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨r, z, hz⟩ := normalizedComponents_jointly_surjective N hDense y
    have heq (r : irreducibleComponents X) (hr : y ∈ R r) : r = i := by
      by_contra hne
      exact hi (Set.mem_iUnion.mpr ⟨⟨r, hne⟩, hr⟩)
    have hr : r = i := heq r ⟨z, hz⟩
    refine ⟨i, ?_, heq⟩
    simpa only [hr] using (show y ∈ R r from ⟨z, hz⟩)

end WeilConjectures.CurveTrace.Nonreduced
end

end
