-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieceColors_isChain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:23.838004+00:00
-- url     : https://prove2.me/submissions/54b3cea9-a224-4adf-8ebf-6908c77e3c0b

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_8f.hex_1e.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pieceColors_eq_colors_reverse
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
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))
namespace MarshallHall.GeneralGrushko.BinaryLabelling
namespace SymmRunChain
theorem _root_.solution
    {a b : Symmetrify V} (c : SymmRunChain L a b)
      (h : c.colors.IsChain (fun x y : Bool => x ≠ y)) :
    (c.pieces.map (fun r => r.color)).IsChain
      (fun x y : Bool => x ≠ y) := by
  rw [SymmRunChain.pieceColors_eq_colors_reverse L c]
  apply List.isChain_reverse.mpr
  simpa [eq_comm] using h
end SymmRunChain
end MarshallHall.GeneralGrushko.BinaryLabelling
