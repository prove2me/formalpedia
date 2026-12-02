-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_monochromatic_run_of_null_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:09.482297+00:00
-- url     : https://prove2.me/submissions/19ed8ce5-3790-4552-845a-21fde980b688

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_5c.hex_94.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pieces_ne_nil_of_path_ne_nil
import Theorems.hex_53.hex_00.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_null_piece_of_null_chain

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
    (hread : L.symmPathRead p = 1) :
    ∃ r ∈ (symmRunDecomposition (L := L) p).chain.pieces,
      L.symmPathRead r.path = 1 := by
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
  exact ⟨r, hr, hrread⟩
end MarshallHall.GeneralGrushko.BinaryLabelling
