-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pathRead_eq_factorWordProd_tags
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:57.090055+00:00
-- url     : https://prove2.me/submissions/983e5a79-f54f-4e03-a6ca-7d6ba16620c3

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp
import Theorems.hex_4c.hex_d7.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_separatedMap_symmRunTag
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_e5.hex_01.Thm_MarshallHall_GeneralGrushko_factorWordProd_append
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
    {a b : Symmetrify V} (c : SymmRunChain L a b) :
    L.symmPathRead (c.path) =
      factorWordProd (G := G) (H := H)
        (c.pieces.map L.symmRunTag) := by
  induction c with
  | nil => simp [SymmRunChain.path, SymmRunChain.pieces, factorWordProd]
  | cons r rest ih =>
      simp [SymmRunChain.path, SymmRunChain.pieces,
        L.symmPathRead_comp, factorWordProd_append,
        factorWordProd, separatedMap_symmRunTag, ih]
end SymmRunChain
end MarshallHall.GeneralGrushko.BinaryLabelling
