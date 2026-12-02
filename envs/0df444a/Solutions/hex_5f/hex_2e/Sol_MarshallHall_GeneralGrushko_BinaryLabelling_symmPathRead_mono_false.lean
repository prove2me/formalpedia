-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_mono_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:43.272154+00:00
-- url     : https://prove2.me/submissions/0e0f5272-eed3-4308-b09c-012d994cd986

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_9b.hex_d2.Thm_MarshallHall_GeneralGrushko_exists_map_inl_of_idx_false
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_3e.hex_5d.Thm_MarshallHall_GeneralGrushko_factorWordProd_map_inl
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
theorem _root_.solution {a b : Symmetrify V}
    {p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b}
    (hp : L.symmIsMonochromatic p false) :
    ∃ g : G, L.symmPathRead p = Monoid.Coprod.inl g := by
  obtain ⟨l, hl⟩ := exists_map_inl_of_idx_false (G := G) (H := H) (by
    simpa [symmIsMonochromatic] using hp)
  refine ⟨l.prod, ?_⟩
  rw [symmPathRead, hl, factorWordProd_map_inl]
end MarshallHall.GeneralGrushko.BinaryLabelling
