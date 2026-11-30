-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.valuationSumBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:35:40.587425+00:00
-- url     : https://prove2.me/submissions/3c864304-7656-4c86-b52e-f99de92b6489

import Definitions.hex_dc.hex_65.Def_Formalism_PadicSubsetSums_CentralIdempotents_WindowSums
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
import Theorems.hex_bc.hex_bd.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_sum_one_add_val
import Theorems.hex_75.hex_f3.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_two_mul_val_factorial_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.IrreducibleCountingLemmas.WindowSums
private theorem padicValInt_neg_natCast_add_one (l i : ℕ) :
    padicValInt l (-((i : ℤ) + 1)) = padicValNat l (i + 1) := by
  simp only [padicValInt]
  rw [show (-((i : ℤ) + 1)).natAbs = i + 1 by omega]
private theorem padicValInt_natCast_add_one (l i : ℕ) :
    padicValInt l ((i : ℤ) + 1) = padicValNat l (i + 1) := by
  simp only [padicValInt]
  rw [show ((i : ℤ) + 1).natAbs = i + 1 by omega]
end Formalism.IrreducibleCountingLemmas.WindowSums
end

set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
namespace Formalism.IrreducibleCountingLemmas.WindowSums
theorem _root_.solution : LiftExp := by
  intro l h J hl hl2 hJ h0
  have : Fact l.Prime := ⟨hl⟩
  set f : ℤ → ℕ := fun j => 1 + padicValInt l j with hf
  set A : Finset ℤ := (Finset.range h).image (fun i : ℕ => -((i : ℤ) + 1)) with hA
  set B : Finset ℤ := (Finset.range (2 * h)).image (fun i : ℕ => (i : ℤ) + 1) with hB
  have hsub : J ⊆ A ∪ B := by
    intro j hj
    have hm := Finset.mem_Icc.mp (hJ hj)
    have hj0 : j ≠ 0 := fun e => h0 (e ▸ hj)
    rw [Finset.mem_union, hA, hB, Finset.mem_image, Finset.mem_image]
    rcases lt_or_gt_of_ne hj0 with hneg | hpos
    · left
      exact ⟨(-j - 1).toNat, by rw [Finset.mem_range]; omega, by omega⟩
    · right
      exact ⟨(j - 1).toNat, by rw [Finset.mem_range]; omega, by omega⟩
  have hA_sum : ∑ j ∈ A, f j = h + padicValNat l h.factorial := by
    rw [hA, Finset.sum_image (fun x _ y _ e => by simpa using e)]
    rw [← sum_one_add_val l h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hf, padicValInt_neg_natCast_add_one]
  have hB_sum : ∑ j ∈ B, f j = 2 * h + padicValNat l (2 * h).factorial := by
    rw [hB, Finset.sum_image (fun x _ y _ e => by simpa using e)]
    rw [← sum_one_add_val l (2 * h)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hf, padicValInt_natCast_add_one]
  have hJle : ∑ j ∈ J, f j ≤ ∑ j ∈ A ∪ B, f j := Finset.sum_le_sum_of_subset hsub
  have hU := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have e1 := two_mul_val_factorial_le l hl2 (2 * (2 * h))
  have e2 := two_mul_val_factorial_le l hl2 h
  have e3 := two_mul_val_factorial_le l hl2 (2 * h)
  have hJ' : ∑ j ∈ J, (1 + padicValInt l j) = ∑ j ∈ J, f j := rfl
  rw [hJ']
  omega
end Formalism.IrreducibleCountingLemmas.WindowSums
