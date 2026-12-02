-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_nonloop_run_of_minimal_null_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:26:57.734159+00:00
-- url     : https://prove2.me/submissions/51960ed8-9c93-4f43-96ab-6b9fe4499a40

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_5c.hex_94.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pieces_ne_nil_of_path_ne_nil
import Theorems.hex_b0.hex_4b.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_shorter_null_path_of_null_loop_run
import Theorems.hex_53.hex_00.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_null_piece_of_null_chain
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
theorem _root_.solution
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b)
    (hp : p.length ≠ 0)
    (hread : L.symmPathRead p = 1)
    (hminimal : ∀ q : @Quiver.Path (Symmetrify V)
        (@Quiver.symmetrifyQuiver V _) a b,
        L.symmPathRead q = 1 → ¬ q.length < p.length) :
    ∃ r ∈ (symmRunDecomposition (L := L) p).chain.pieces,
      L.symmPathRead r.path = 1 ∧ r.source ≠ r.target := by
  let d := symmRunDecomposition (L := L) p
  have hpieces : d.chain.pieces ≠ [] := by
    apply SymmRunChain.pieces_ne_nil_of_path_ne_nil L d.chain
    rw [d.path_eq]
    exact hp
  have hchainread : L.symmPathRead d.chain.path = 1 := by
    rw [d.path_eq]
    exact hread
  obtain ⟨r, hr, hrread⟩ :=
    exists_null_piece_of_null_chain L d.chain d.alternating hpieces hchainread
  refine ⟨r, ?_, hrread, ?_⟩
  · simpa [d] using hr
  · intro hloop
    obtain ⟨q, hqread, hqlength⟩ :=
      exists_shorter_null_path_of_null_loop_run L d.chain hr hloop
        hrread hchainread
    apply hminimal q hqread
    rw [← d.path_eq]
    exact hqlength
end MarshallHall.GeneralGrushko.BinaryLabelling
