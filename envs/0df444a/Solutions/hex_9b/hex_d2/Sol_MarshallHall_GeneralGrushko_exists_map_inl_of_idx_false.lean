-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_map_inl_of_idx_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:38.440716+00:00
-- url     : https://prove2.me/submissions/9d897d02-f5b7-4110-b61a-d738e2cdeae6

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
theorem _root_.solution {v : List (Sum G H)}
    (hv : ∀ a ∈ v, binarySumIndex (G := G) (H := H) a = false) :
    ∃ l : List G, v = l.map Sum.inl := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons a v ih =>
      have ha := hv a (by simp)
      cases a with
      | inl g =>
          obtain ⟨l, hl⟩ := ih (by
            intro b hb
            exact hv b (by simp [hb]))
          refine ⟨g :: l, ?_⟩
          simp [hl]
      | inr h =>
          simp only [binarySumIndex_inr] at ha
          cases ha
end MarshallHall.GeneralGrushko
