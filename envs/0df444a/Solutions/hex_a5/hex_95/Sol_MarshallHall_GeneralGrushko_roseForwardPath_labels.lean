-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.roseForwardPath_labels
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:26.301378+00:00
-- url     : https://prove2.me/submissions/6bde8dcb-b12a-43b5-9632-db4c63311958

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Theorems.hex_92.hex_52.Thm_MarshallHall_GeneralGrushko_roseForwardPathAux_labels
import Theorems.hex_91.hex_8e.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_pathLabels_cast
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
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) :
    (roseLabelling w).pathLabels (roseForwardPath w i) = w i := by
  unfold roseForwardPath
  have hcast :
      (roseLabelling w).pathLabels
          ((roseForwardPathAux w i (w i).length (le_rfl)).cast rfl
            (rosePosition_last w i)) =
        (roseLabelling w).pathLabels
          (roseForwardPathAux w i (w i).length (le_rfl)) := by
    exact BinaryLabelling.pathLabels_cast (L := roseLabelling w) rfl
      (rosePosition_last w i)
      (roseForwardPathAux w i (w i).length (le_rfl))
  rw [hcast]
  simpa using roseForwardPathAux_labels w i (w i).length (le_rfl)
end MarshallHall.GeneralGrushko
