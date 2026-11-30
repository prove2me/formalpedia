-- Prove2me | solution 1 for QEC.Locality.exists_daiLiRectangleAtomization_globalSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T17:53:16.803344+00:00
-- url     : https://prove2.me/submissions/bebd1206-65d0-4f30-a139-e23bfae1283d

import Definitions.hex_a3.hex_97.Def_QEC_Locality_OptimalTradeoff_RecursivePartition
import Definitions.hex_cf.hex_3f.Def_QEC_Locality_OptimalTradeoff_BadSquareSubdivision
import Theorems.hex_40.hex_4a.Thm_QEC_Locality_exists_daiLiHorizontalAtomization

set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
open QEC Semantics Coding PauliSymplectic
open Coding.StabilizerCode
open Coding.StabilizerCode.BinaryStabilizerPresentation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ]
namespace QEC.Locality
theorem _root_.solution
    (embedding : UnitSeparatedEmbedding2D ι) (rectangleLower rectangleUpper : ℝ × ℝ)
    (ell : ℝ) (hEll : 0 < ell)
    (hHeight : 5 * ell ≤ rectangleUpper.2 - rectangleLower.2) :
    ∃ atoms,
      DaiLiHorizontalAtomization (daiLiGlobalVerticalQubitSupport embedding)
        ell rectangleLower.2 rectangleUpper.2 atoms := by
  exact exists_daiLiHorizontalAtomization
    (daiLiGlobalVerticalQubitSupport embedding)
    ell rectangleLower.2 rectangleUpper.2 hEll hHeight
end QEC.Locality
