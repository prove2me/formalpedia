-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.hLoc_c
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:45:34.883177+00:00
-- url     : https://prove2.me/submissions/fe0c608b-c118-410b-b852-a20e8d5d6ded

import Mathlib
import Definitions.hex_51.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadHol
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_1c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionConjugationSwap
import Theorems.hex_96.hex_e5.Thm_PositivityTheory_Rg_Sw_HSt_first_cayley_block_of_conjugation
import Theorems.hex_43.hex_47.Thm_PositivityTheory_Rg_Sw_HSt_norm_sq_det_cayley_blocks_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem solution (y : GR n) : hLoc (cHom n y) = hLoc y := by
  simp only [hLoc, first_cayley_block_of_conjugation]
  rw [norm_sq_det_cayley_blocks_eq (mR y) y.2]
