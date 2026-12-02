-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.edgeRepresentativeLabels_closure_eq_top_of_markedGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:48.194054+00:00
-- url     : https://prove2.me/submissions/132ddc69-acf4-4bbe-b770-7e2c89bae351

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Theorems.hex_1d.hex_7d.Thm_MarshallHall_GeneralGrushko_allArrowLabel_reverse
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
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating) :
    Subgroup.closure (Set.range (fun e : EdgeRepresentative (V := V) =>
      separatedMap (edgeRepresentativeLabel M.labeling e))) = ⊤ := by
  let R : Subgroup (G ∗ H) := Subgroup.closure (Set.range
    (fun e : EdgeRepresentative (V := V) =>
      separatedMap (edgeRepresentativeLabel M.labeling e)))
  have hle : Subgroup.closure (Set.range (fun e : AllArrow (V := V) =>
      separatedMap (allArrowLabel M.labeling e))) ≤ R := by
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨e, rfl⟩
    by_cases hlt : (allArrowIndex e).val <
        (allArrowIndex (allArrowReverse e)).val
    · exact Subgroup.subset_closure ⟨⟨e, hlt⟩, rfl⟩
    · let er : EdgeRepresentative (V := V) :=
        reverse_mem_edgeRepresentative hfree e hlt
      have hlabel : allArrowLabel M.labeling e =
          factorWordInv (edgeRepresentativeLabel M.labeling er) := by
        change allArrowLabel M.labeling e =
          factorWordInv (allArrowLabel M.labeling (allArrowReverse e))
        rw [allArrowLabel_reverse]
        simp
      change separatedMap (allArrowLabel M.labeling e) ∈ R
      rw [hlabel, separatedMap_factorWordInv]
      exact Subgroup.inv_mem R (Subgroup.subset_closure ⟨er, rfl⟩)
  apply top_unique
  intro z hz
  exact hle ((allArrowLabels_closure_eq_top_of_markedGraph M hgen) ▸ hz)
end MarshallHall.GeneralGrushko
