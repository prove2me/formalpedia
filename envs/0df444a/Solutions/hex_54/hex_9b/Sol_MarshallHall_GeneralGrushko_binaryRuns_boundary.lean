-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryRuns_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:25.147957+00:00
-- url     : https://prove2.me/submissions/f07c3a3a-eb31-4cbc-a406-c81a954616d5

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (u : List (Sum G H)) :
    (binaryRuns (G := G) (H := H) u).IsChain (fun v w =>
      v ∈ binaryRuns (G := G) (H := H) u ∧
      w ∈ binaryRuns (G := G) (H := H) u ∧
      ∃ hv hw, binarySumIndex (G := G) (H := H) (v.getLast hv) ≠
        binarySumIndex (G := G) (H := H) (w.head hw)) := by
  apply (List.isChain_getLast_head_splitBy
      (sameBinaryFactor (G := G) (H := H)) u).imp_of_mem_imp
  intro v w hv hw h
  rcases h with ⟨hv', hw', h⟩
  refine ⟨hv, hw, hv', hw', ?_⟩
  simpa [sameBinaryFactor] using h
end MarshallHall.GeneralGrushko
