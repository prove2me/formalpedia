-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.lowerDiagonalBlockAsGL_mem_integralGeneralLinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:49.279175+00:00
-- url     : https://prove2.me/submissions/e22e240c-9830-4524-9ed2-3d433868bb5c

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_ed.hex_81.Thm_GlobalTheory_ParHeckeSource_isIntM_toBlocks
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_ParHeckeSource_mem_KO_of
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_ParHeckeSource_isIntM_of_mem_parahoric
import Theorems.hex_ab.hex_4b.Thm_GlobalTheory_ParHeckeSource_lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two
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
theorem _root_.solution {j : GL (A ⊕ D) k} (hj : j ∈ parahoric k A D) : lowerDiagonalBlockAsGL j ∈ KO k D := by
  refine mem_KO_of ?_ ?_
  · rw [lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hj]; exact (isIntM_toBlocks (isIntM_of_mem_parahoric hj)).2.2.2
  · rw [lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hj]; exact (GlobalTheory.DatumEigen.val_det_blocks hj).2
end GlobalTheory.ParHeckeSource
