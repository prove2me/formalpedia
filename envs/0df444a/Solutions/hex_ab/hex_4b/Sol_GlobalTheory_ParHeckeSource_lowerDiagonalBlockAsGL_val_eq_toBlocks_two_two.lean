-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:32:12.926156+00:00
-- url     : https://prove2.me/submissions/8a8f1974-14c5-43ed-b0fe-4ea91cc61575

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_e3.hex_76.Thm_GlobalTheory_DatumEigen_val_det_blocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution {j : GL (A ⊕ D) k} (hj : j ∈ parahoric k A D) : (lowerDiagonalBlockAsGL j).val = j.val.toBlocks₂₂ := by
  have h : IsUnit j.val.toBlocks₂₂.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have := (GlobalTheory.DatumEigen.val_det_blocks hj).2
    rw [h0, map_zero] at this; exact zero_ne_one this
  rw [lowerDiagonalBlockAsGL, dif_pos h]; rfl
end GlobalTheory.ParHeckeSource
