-- Prove2me | solution 3 for PositivityTheory.KB.StokesSlices.Hyp.succAbove_cs_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:47:32.740677+00:00
-- url     : https://prove2.me/submissions/021c9b0c-8e24-4d9d-a78a-3ce485b0d2b7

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
theorem solution (i : Fin (n + 1)) : i.castSucc.succAbove i = i.succ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold i.castSucc.succAbove; try unfold i.succ; first | rfl | simp_all | ring | omega | grind | aesop)
