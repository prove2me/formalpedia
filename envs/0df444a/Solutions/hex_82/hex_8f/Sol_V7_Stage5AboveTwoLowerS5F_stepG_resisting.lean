-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.stepG_resisting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:56:55.119183+00:00
-- url     : https://prove2.me/submissions/e199d61b-2e28-4757-b013-5d4642d25008

import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Theorems.hex_33.hex_b2.Thm_V7_Stage5AboveTwoLowerS5F_piece_eq_global

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (P : PrefixParameters p d T) (t : ℕ) :
    ∀ x,
      (∀ i ≤ t, xi P i * x (sigma P i) - (i : ℝ) * P.delta ≤
        partialG P t x) ∧
      ∃ i ≤ t,
        partialG P t x =
          xi P i * x (sigma P i) - (i : ℝ) * P.delta := by
  intro x
  let values := (Finset.range (t + 1)).image
    (fun i => piece P (prefixState P t) t i x)
  have hne : values.Nonempty := by
    refine ⟨piece P (prefixState P t) t 0 x, Finset.mem_image.mpr ?_⟩
    exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t), rfl⟩
  constructor
  · intro i hit
    rw [← piece_eq_global P t i hit]
    apply Finset.le_max' values
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hit), rfl⟩
  · have hmem := Finset.max'_mem values hne
    rcases Finset.mem_image.mp hmem with ⟨i, hi, hpiece⟩
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine ⟨i, hit, ?_⟩
    have heqmax : partialG P t x = values.max' hne := by rfl
    rw [heqmax]
    rw [← piece_eq_global P t i hit]
    exact hpiece.symm
end V7.Stage5AboveTwoLowerS5F
