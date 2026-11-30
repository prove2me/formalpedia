-- Prove2me | solution 1 for SumsDifferences.ConverseAmplification.exists_translate_packing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:33.307768+00:00
-- url     : https://prove2.me/submissions/df225b77-5493-4970-ac9a-5bf9e08989f5

module
public import Mathlib
public import Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.ConverseAmplification
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.ConverseAmplification
theorem _root_.solution (A D : Finset G) (hD : D.Nonempty) :
    ∃ T ⊆ A, (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (t +ᵥ D) (t' +ᵥ D)) ∧
      ∀ a ∈ A, ∃ t ∈ T, a - t ∈ D - D := by
  classical
  let P : Finset (Finset G) := A.powerset.filter
    (fun T => ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (t +ᵥ D) (t' +ᵥ D))
  have hne : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T, hT, hmax⟩ := P.exists_max_image Finset.card hne
  simp only [P, mem_filter, mem_powerset] at hT
  refine ⟨T, hT.1, hT.2, fun a ha => ?_⟩
  by_cases haT : a ∈ T
  · obtain ⟨d, hd⟩ := hD
    exact ⟨a, haT, by simpa using sub_mem_sub hd hd⟩
  · by_contra hcon
    push_neg at hcon
    have hmem : insert a T ∈ P := by
      simp only [P, mem_filter, mem_powerset]
      refine ⟨insert_subset ha hT.1, ?_⟩
      have key : ∀ t ∈ T, Disjoint (a +ᵥ D) (t +ᵥ D) := by
        intro t ht
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨d, hd, rfl⟩ := Finset.mem_vadd_finset.1 hx
        obtain ⟨d', hd', hdd⟩ := Finset.mem_vadd_finset.1 hx'
        apply hcon t ht
        have : a - t = d' - d := by
          simp only [vadd_eq_add] at hdd
          rw [sub_eq_sub_iff_add_eq_add, ← hdd]; abel
        rw [this]; exact sub_mem_sub hd' hd
      intro t ht t' ht' hne
      rw [mem_insert] at ht ht'
      rcases ht with rfl | ht <;> rcases ht' with rfl | ht'
      · exact absurd rfl hne
      · exact key t' ht'
      · exact (key t ht).symm
      · exact hT.2 t ht t' ht' hne
    have := hmax _ hmem
    rw [card_insert_of_notMem haT] at this
    omega
end SumsDifferences.ConverseAmplification
