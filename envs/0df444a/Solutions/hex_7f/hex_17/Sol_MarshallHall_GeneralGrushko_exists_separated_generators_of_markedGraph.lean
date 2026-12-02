-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_separated_generators_of_markedGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:07.729415+00:00
-- url     : https://prove2.me/submissions/8fb2d488-24c4-4896-93bd-c7f483d62483

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_55.hex_da.Thm_MarshallHall_GeneralGrushko_allArrowLabels_closure_eq_top_of_markedGraph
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
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hgen : M.IsGenerating) :
    ∃ s : Fin (Fintype.card (AllArrow (V := V))) → Sum G H,
      Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by
  classical
  let eS : AllArrow (V := V) ≃ Fin (Fintype.card (AllArrow (V := V))) :=
    Fintype.equivFin (AllArrow (V := V))
  let s : Fin (Fintype.card (AllArrow (V := V))) → Sum G H :=
    fun i => allArrowLabel M.labeling (eS.symm i)
  refine ⟨s, ?_⟩
  have hrange : Set.range (separatedMap ∘ s) =
      Set.range (fun e : AllArrow (V := V) =>
        separatedMap (allArrowLabel M.labeling e)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨eS.symm i, by rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨eS e, by simp [s]⟩
  rw [hrange]
  exact allArrowLabels_closure_eq_top_of_markedGraph M hgen
end MarshallHall.GeneralGrushko
