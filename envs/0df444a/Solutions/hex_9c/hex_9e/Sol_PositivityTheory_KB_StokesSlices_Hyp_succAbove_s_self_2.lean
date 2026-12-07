-- Prove2me | solution 2 for PositivityTheory.KB.StokesSlices.Hyp.succAbove_s_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:57:11.271029+00:00
-- url     : https://prove2.me/submissions/7cf5b5a8-17a9-4849-8556-ef7a005238e3

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_7a.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_InsertNthSuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
open PositivityTheory.KB.StokesSlices.Hyp
variable {n : ℕ}
theorem solution (i : Fin (n + 1)) : i.succ.succAbove i = i.castSucc := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
