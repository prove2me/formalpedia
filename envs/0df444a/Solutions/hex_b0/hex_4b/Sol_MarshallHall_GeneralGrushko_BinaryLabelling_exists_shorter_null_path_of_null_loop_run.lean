-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.exists_shorter_null_path_of_null_loop_run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:38.447053+00:00
-- url     : https://prove2.me/submissions/b21c4c3e-6f93-4467-bee9-ad14aa3aeb0f

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_cd.hex_87.Thm_MarshallHall_GeneralGrushko_path_length_cast
import Theorems.hex_a5.hex_35.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_cast
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp
import Theorems.hex_4f.hex_98.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_exists_path_split_at_run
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
    {a b : Symmetrify V} (c : SymmRunChain L a b)
    {r : SymmRunPiece L} (hr : r ∈ c.pieces)
    (hloop : r.source = r.target)
    (hread_r : L.symmPathRead r.path = 1)
    (hread_c : L.symmPathRead c.path = 1) :
    ∃ p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b,
      L.symmPathRead p = 1 ∧ p.length < c.path.length := by
  obtain ⟨p, q, hsplit⟩ :=
    SymmRunChain.exists_path_split_at_run L c hr
  let q' := q.cast hloop.symm rfl
  refine ⟨p.comp q', ?_, ?_⟩
  · calc
      L.symmPathRead (p.comp q') =
          L.symmPathRead p * L.symmPathRead q' :=
        L.symmPathRead_comp p q'
      _ = L.symmPathRead p * L.symmPathRead q := by
        rw [show L.symmPathRead q' = L.symmPathRead q by
          simpa [q'] using L.symmPathRead_cast hloop.symm rfl q]
      _ = L.symmPathRead p *
          (L.symmPathRead r.path * L.symmPathRead q) := by
        rw [hread_r]
        simp
      _ = L.symmPathRead c.path := by
        rw [hsplit, L.symmPathRead_comp, L.symmPathRead_comp]
      _ = 1 := hread_c
  · have hpos : 0 < r.path.length := Nat.pos_of_ne_zero r.nonempty
    have hqlength : q'.length = q.length := by
      simpa [q'] using path_length_cast hloop.symm rfl q
    rw [Quiver.Path.length_comp, hqlength, hsplit,
      Quiver.Path.length_comp, Quiver.Path.length_comp]
    omega
end MarshallHall.GeneralGrushko.BinaryLabelling
