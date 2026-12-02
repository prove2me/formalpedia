-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.exists_path_split_at_run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:02.411127+00:00
-- url     : https://prove2.me/submissions/756dacb7-5f5d-423d-9c82-fd1a84ded625

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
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
    {r : SymmRunPiece L} (hr : r ∈ c.pieces) :
    ∃ p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a r.source,
      ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _)
        r.target b,
        c.path = p.comp (r.path.comp q) := by
  induction c with
  | nil => simp [SymmRunChain.pieces] at hr
  | cons r₀ rest ih =>
      have hr' : r ∈ rest.pieces ∨ r = r₀ := by
        simpa [SymmRunChain.pieces] using hr
      rcases hr' with hr' | rfl
      · obtain ⟨p, q, hsplit⟩ := ih hr'
        refine ⟨p, q.comp r₀.path, ?_⟩
        simp [SymmRunChain.path, hsplit, Path.comp_assoc]
      · refine ⟨SymmRunChain.path L rest, Path.nil, ?_⟩
        simp [SymmRunChain.path, Path.comp_assoc]
end SymmRunChain
end MarshallHall.GeneralGrushko.BinaryLabelling
