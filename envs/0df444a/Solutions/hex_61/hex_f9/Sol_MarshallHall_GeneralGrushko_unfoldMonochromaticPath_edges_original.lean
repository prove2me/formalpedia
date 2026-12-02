-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldMonochromaticPath_edges_original
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:39.018848+00:00
-- url     : https://prove2.me/submissions/a5494f98-8dbf-40fa-a48f-94ee02e88fe1

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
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
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool)
    {x y : V} (p : @Quiver.Path V _ x y)
    (hp : L.IsMonochromatic p color) :
    ∀ z ∈ unfoldPathEdges L e₀
        (unfoldMonochromaticPath L e₀ color p hp),
      ∃ f : AllArrow (V := V), z = Sum.inl f := by
  induction p with
  | nil =>
      simp [unfoldMonochromaticPath, unfoldPathEdges]
  | cons p e ih =>
      have htail : L.IsMonochromatic p color := by
        intro z hz
        exact hp z (by
          simp only [BinaryLabelling.pathLabels, List.mem_append]
          exact Or.inl hz)
      have hecolor :
          binarySumIndex (G := G) (H := H) (L.label e) = color := by
        exact hp (L.label e) (by
          simp only [BinaryLabelling.pathLabels, List.mem_append,
            List.mem_singleton]
          exact Or.inr trivial)
      have ih' := ih htail
      simp only [unfoldMonochromaticPath, unfoldPathEdges]
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ih' z hz
      · obtain rfl := List.mem_singleton.mp hz
        exact ⟨allArrowOf e, rfl⟩
end MarshallHall.GeneralGrushko
