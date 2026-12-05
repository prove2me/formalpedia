-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.exists_dense_open_avoiding_component_bad_loci
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:44.439189+00:00
-- url     : https://prove2.me/submissions/35c8d77a-a99a-4d41-b141-e70847251232

import Mathlib
import Theorems.hex_67.hex_47.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_dense_open_normalizedComponents_unique_image_with_generics
import Theorems.hex_54.hex_c5.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_jointly_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.exists_dense_open_avoiding_component_bad_loci`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
namespace WeilConjectures.CurveTrace.Nonreduced

/-- A dense open subset where each point lies in the image of a single normalized component and avoids given closed sets -/
theorem _root_.solution
    {k : Type} [Field k] {X P : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j]
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (hDense : DenseRange j)
    (B : irreducibleComponents X → Set (reduction P))
    (hc : ∀ i, IsClosed (B i)) (hr : ∀ i, B i ⊆ Set.range (N.map i))
    (hg : ∀ i, letI : IsIntegral (N.curve i) := N.integral i
      N.map i (genericPoint (N.curve i)) ∉ B i) :
    ∃ U : (reduction P).Opens, Dense (U : Set (reduction P)) ∧
      (∀ y ∈ U, ∃! i : irreducibleComponents X, y ∈ Set.range (N.map i)) ∧
      ∀ y ∈ U, ∀ i, y ∉ B i := by
  obtain ⟨U, _, hη, hOnly⟩ :=
    exists_dense_open_normalizedComponents_unique_image_with_generics N hDense
  let W : (reduction P).Opens :=
    ⟨(U : Set (reduction P)) ∩ (⋃ i, B i)ᶜ,
      U.isOpen.inter (isClosed_iUnion_of_finite hc).isOpen_compl⟩
  refine ⟨W, ?_, (fun y hy => hOnly y hy.1), (fun y hy i h => hy.2
    (Set.mem_iUnion.mpr ⟨i,h⟩))⟩
  intro y
  obtain ⟨i, z, hz⟩ := normalizedComponents_jointly_surjective N hDense y
  have : IsIntegral (N.curve i) := N.integral i
  let x := genericPoint (N.curve i)
  have hx : N.map i x ∈ U := hη i
  have hynot : N.map i x ∉ ⋃ r, B r := by
    intro hybad
    obtain ⟨r, hbr⟩ := Set.mem_iUnion.mp hybad
    obtain ⟨a, ha, huniq⟩ := hOnly _ hx
    have hir : r = i := (huniq r (hr r hbr)).trans (huniq i ⟨x, rfl⟩).symm
    subst r
    exact hg i hbr
  have hηW : N.map i x ∈ W := ⟨hx,hynot⟩
  have : IsFinite (N.map i) := N.finite i
  have hR := (N.map i).isClosedMap.isClosed_range
  have generic := (genericPoint_spec (N.curve i)).image (N.map i).continuous
  rw [Set.image_univ] at generic
  change IsGenericPoint (N.map i x) (closure (Set.range (N.map i))) at generic
  rw [hR.closure_eq] at generic
  apply (closure_mono (Set.singleton_subset_iff.mpr hηW))
  exact generic.def.symm ▸ ⟨z, hz⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
