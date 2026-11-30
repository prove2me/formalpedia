-- Prove2me | solution 1 for Erdos274.Step4Closure.union_shift_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:08:03.737894+00:00
-- url     : https://prove2.me/submissions/2daa5b04-29f1-45ae-9ece-a6f7fbbbe6bf

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Theorems.hex_8d.hex_23.Thm_Erdos274_Step4Closure_shift_add_subset
public import Theorems.hex_fc.hex_67.Thm_Erdos274_ExpWeight_W_biUnion_le
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_1b.hex_38.Thm_Erdos274_ExpWeight_W_shift
public import Theorems.hex_db.hex_05.Thm_Erdos274_ExpWeight_W_union_le
public import Theorems.hex_a1.hex_32.Thm_Erdos274_ExpWeight_W_union_of_disjoint
public import Theorems.hex_92.hex_36.Thm_Erdos274_ExpWeight_sum_le_W_of_mapsTo
public import Theorems.hex_a8.hex_23.Thm_Erdos274_ExpWeight_w_add
public import Theorems.hex_01.hex_b7.Thm_Erdos274_SevenClosure_W_biUnion_le
public import Theorems.hex_91.hex_dd.Thm_Erdos274_SevenClosure_sum_le_W_of_mapsTo
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
variable {ι κ α : Type*} [Fintype ι]
namespace Erdos274.Step4Closure
theorem _root_.solution (r : ι → ℝ≥0∞) (H : Set (ι → ℕ)) (e₀ : ι → ℕ) (s : Finset α)
    (e : α → ι → ℕ) (J : Finset κ) (g : κ → ι → ℕ) (hinj : Set.InjOn g J)
    (hg : ∀ j ∈ J, g j ∈ shift e₀ (up H) ∪ ⋃ a ∈ s, shift (e a) (up H)) :
    ∑ j ∈ J, w r (g j) + ∑ a ∈ s, w r e₀ * w r (e a) * W r (up H) ≤
      (w r e₀ + ∑ a ∈ s, w r (e a)) * W r (up H) := by
  classical
  set U := up H with hU
  set A := shift e₀ U with hA
  set B : α → Set (ι → ℕ) := fun a ↦ shift (e a) U with hB
  set Cc : α → Set (ι → ℕ) := fun a ↦ shift (e₀ + e a) U with hCc
  have hC : ∀ a, Cc a ⊆ B a ∩ A := fun a ↦ shift_add_subset H e₀ (e a)
  have hX : ∀ j ∈ J, g j ∈ A ∪ ⋃ a ∈ s, (B a \ Cc a) := by
    intro j hj
    rcases hg j hj with h | h
    · exact Or.inl h
    · obtain ⟨a, ha, hga⟩ := mem_iUnion₂.1 h
      by_cases hc : g j ∈ Cc a
      · exact Or.inl (hC a hc).2
      · exact Or.inr (mem_iUnion₂.2 ⟨a, ha, hga, hc⟩)
  have hWC : ∀ a, W r (Cc a) = w r e₀ * w r (e a) * W r U := fun a ↦ by
    simp only [hCc, W_shift, w_add]
  have hWB : ∀ a, W r (B a \ Cc a) + W r (Cc a) = W r (B a) := fun a ↦ by
    rw [← W_union_of_disjoint disjoint_sdiff_left,
      sdiff_union_of_subset fun z hz ↦ (hC a hz).1]
  calc ∑ j ∈ J, w r (g j) + ∑ a ∈ s, w r e₀ * w r (e a) * W r U
      ≤ W r (A ∪ ⋃ a ∈ s, (B a \ Cc a)) + ∑ a ∈ s, W r (Cc a) := by
        gcongr with a ha
        · exact sum_le_W_of_mapsTo J g hinj hX
        · rw [hWC]
    _ ≤ (W r A + ∑ a ∈ s, W r (B a \ Cc a)) + ∑ a ∈ s, W r (Cc a) := by
        gcongr
        exact (W_union_le _ _).trans (add_le_add le_rfl (W_biUnion_le r s _))
    _ = W r A + ∑ a ∈ s, W r (B a) := by
        rw [add_assoc, ← Finset.sum_add_distrib]
        simp only [hWB]
    _ = (w r e₀ + ∑ a ∈ s, w r (e a)) * W r U := by
        simp only [hA, hB, W_shift, add_mul, Finset.sum_mul]
end Erdos274.Step4Closure
