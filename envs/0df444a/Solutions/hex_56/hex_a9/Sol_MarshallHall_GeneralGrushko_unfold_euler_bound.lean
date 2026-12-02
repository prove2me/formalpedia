-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfold_euler_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:28:07.687694+00:00
-- url     : https://prove2.me/submissions/5931e253-aa7d-4dd8-8e7d-0677d94b21b5

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_e6.hex_90.Thm_MarshallHall_GeneralGrushko_unfoldAllArrow_card
import Theorems.hex_fa.hex_b0.Thm_MarshallHall_GeneralGrushko_unfoldVertex_card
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
theorem _root_.solution {n : ℕ}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    Fintype.card (@AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)) ≤
      2 * (n + Fintype.card (UnfoldVertex (allArrowSource e₀)) - 1) := by
  calc
    Fintype.card (@AllArrow (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)) = Fintype.card (AllArrow (V := V)) + 2 :=
      unfoldAllArrow_card L e₀
    _ ≤ 2 * (n + Fintype.card V - 1) + 2 := by
      exact Nat.add_le_add_right hEuler 2
    _ = 2 * (n + Fintype.card (UnfoldVertex (allArrowSource e₀)) - 1) := by
      rw [unfoldVertex_card]
      have hA : 1 ≤ n + Fintype.card V := by
        have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr
          ⟨allArrowSource e₀⟩
        omega
      have hsub : n + Fintype.card V - 1 + 1 =
          n + Fintype.card V := Nat.sub_add_cancel hA
      calc
        2 * (n + Fintype.card V - 1) + 2 =
            2 * (n + Fintype.card V - 1) + 2 * 1 := by simp
        _ = 2 * (n + Fintype.card V - 1 + 1) := by
          rw [Nat.mul_add]
        _ = 2 * (n + Fintype.card V) := by rw [hsub]
        _ = 2 * (n + (Fintype.card V + 1) - 1) := by
          congr 2
end MarshallHall.GeneralGrushko
