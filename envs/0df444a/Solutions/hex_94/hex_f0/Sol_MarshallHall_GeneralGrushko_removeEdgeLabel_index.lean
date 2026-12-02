-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removeEdgeLabel_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:32:25.775986+00:00
-- url     : https://prove2.me/submissions/dd801a89-5ab9-4a3a-96e3-20ee9eff8852

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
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
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀) :
    binarySumIndex (G := G) (H := H)
        (removeEdgeLabel L e₀ ha hn color hmono e) =
    binarySumIndex (G := G) (H := H) (allArrowLabel L e.1) := by
  classical
  let g₀ := allArrowLabel L e₀
  let l := allArrowLabel L e.1
  have hg : binarySumIndex (G := G) (H := H) g₀ = color := by
    exact hmono e₀ (Or.inl ha)
  by_cases hs : allArrowSource e.1 = v
  · have hl : binarySumIndex (G := G) (H := H) l = color :=
      hmono e.1 (Or.inl hs)
    by_cases ht : allArrowTarget e.1 = v
    · have hxy : binarySumIndex (G := G) (H := H)
          (factorWordInv g₀) =
          binarySumIndex (G := G) (H := H) l := by
        rw [binarySumIndex_factorWordInv, hl, hg]
      simp [removeEdgeLabel, hs, ht, g₀, l, hg, hl, hxy]
    · have hxy : binarySumIndex (G := G) (H := H)
          (factorWordInv g₀) =
          binarySumIndex (G := G) (H := H) l := by
        rw [binarySumIndex_factorWordInv, hl, hg]
      simp [removeEdgeLabel, hs, ht, g₀, l, hg, hl, hxy]
  · by_cases ht : allArrowTarget e.1 = v
    · have hl : binarySumIndex (G := G) (H := H) l = color :=
        hmono e.1 (Or.inr ht)
      simp [removeEdgeLabel, hs, ht, g₀, l, hg, hl]
    · simpa [removeEdgeLabel, hs, ht, g₀, l]
end MarshallHall.GeneralGrushko
