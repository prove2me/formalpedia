-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.MarkedBinaryGraph.exists_null_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:30.154193+00:00
-- url     : https://prove2.me/submissions/fa5e8572-e101-4b41-b0a4-ae72389ea22d

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp
import Theorems.hex_41.hex_e5.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_map_of
import Theorems.hex_de.hex_32.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_exists_loop_read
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
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
namespace MarshallHall.GeneralGrushko.MarkedBinaryGraph
theorem _root_.solution (hM : M.IsGenerating) {v : V}
    (hv : Nonempty (@Path (Symmetrify V) _ M.base v)) :
    ∃ p : @Path (Symmetrify V) _ M.base v,
      M.labeling.symmPathRead p = 1 := by
  obtain ⟨p⟩ := hv
  obtain ⟨q, hq⟩ := M.exists_loop_read hM (M.labeling.symmPathRead p)⁻¹
  refine ⟨(@Quiver.Symmetrify.of V _).mapPath q |>.comp p, ?_⟩
  calc
    M.labeling.symmPathRead
        ((@Quiver.Symmetrify.of V _).mapPath q |>.comp p) =
      M.labeling.symmPathRead ((@Quiver.Symmetrify.of V _).mapPath q) *
        M.labeling.symmPathRead p :=
      M.labeling.symmPathRead_comp
        ((@Quiver.Symmetrify.of V _).mapPath q) p
    _ = M.labeling.pathRead q * M.labeling.symmPathRead p := by
      rw [M.labeling.symmPathRead_map_of]
    _ = 1 := by rw [hq]; simp
end MarshallHall.GeneralGrushko.MarkedBinaryGraph
