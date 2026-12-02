-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.separatedMap_symmRunTag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:21.093725+00:00
-- url     : https://prove2.me/submissions/35c7a8c5-a75c-4683-a545-a95bb4b36fc5

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_5f.hex_2e.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_mono_false
import Theorems.hex_43.hex_90.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_mono_true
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
theorem _root_.solution (r : SymmRunPiece L) :
    separatedMap (L.symmRunTag r) = L.symmPathRead r.path := by
  cases hc : r.color with
  | false =>
      have hmono : L.symmIsMonochromatic r.path false := by
        simpa [hc] using r.monochromatic
      obtain ⟨g, hg⟩ := L.symmPathRead_mono_false hmono
      simp only [symmRunTag, hc, hg, separatedMap]
      rfl
  | true =>
      have hmono : L.symmIsMonochromatic r.path true := by
        simpa [hc] using r.monochromatic
      obtain ⟨h, hh⟩ := L.symmPathRead_mono_true hmono
      simp only [symmRunTag, hc, hh, separatedMap]
      rfl
end MarshallHall.GeneralGrushko.BinaryLabelling
