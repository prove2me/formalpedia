-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_separated_generators_of_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:26.407221+00:00
-- url     : https://prove2.me/submissions/7a8db7f0-eef3-4959-9f90-39e5defedf7c

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Theorems.hex_47.hex_29.Thm_MarshallHall_GeneralGrushko_edgeRepresentative_card_mul_two
import Theorems.hex_c0.hex_0a.Thm_MarshallHall_GeneralGrushko_edgeRepresentativeLabels_closure_eq_top_of_markedGraph
import Theorems.hex_fd.hex_0e.Thm_MarshallHall_GeneralGrushko_padSeparated_closure_eq_top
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
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hcard : Fintype.card (AllArrow (V := V)) ≤ 2 * n) :
    ∃ s : Fin n → Sum G H,
      Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by
  let m := Fintype.card (EdgeRepresentative (V := V))
  have hcardm : m ≤ n := by
    have hpair := edgeRepresentative_card_mul_two hfree
    dsimp [m]
    omega
  let eS : EdgeRepresentative (V := V) ≃ Fin m :=
    Fintype.equivFin (EdgeRepresentative (V := V))
  let s₀ : Fin m → Sum G H := fun i =>
    edgeRepresentativeLabel M.labeling (eS.symm i)
  have hs₀ : Subgroup.closure (Set.range (separatedMap ∘ s₀)) = ⊤ := by
    have hrange : Set.range (separatedMap ∘ s₀) = Set.range
        (fun e : EdgeRepresentative (V := V) =>
          separatedMap (edgeRepresentativeLabel M.labeling e)) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨eS.symm i, by rfl⟩
      · rintro ⟨e, rfl⟩
        exact ⟨eS e, by simp [s₀]⟩
    rw [hrange]
    exact edgeRepresentativeLabels_closure_eq_top_of_markedGraph M hfree hgen
  refine ⟨padSeparated hcardm s₀, padSeparated_closure_eq_top hcardm s₀ hs₀⟩
end MarshallHall.GeneralGrushko
