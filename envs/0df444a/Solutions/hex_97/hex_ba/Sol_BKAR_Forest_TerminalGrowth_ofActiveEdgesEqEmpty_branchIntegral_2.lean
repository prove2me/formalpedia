-- Prove2me | solution 2 for BKAR.Forest.TerminalGrowth.ofActiveEdgesEqEmpty_branchIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:58:45.734579+00:00
-- url     : https://prove2.me/submissions/6eb7d2e6-833b-4581-92b9-50d208ed86b2

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.TerminalGrowth
variable {F : Forest V}
theorem solution
    (F : Forest V) (hF : F.activeEdges = ∅)
    (u : F.EdgeParam → ℝ) (ρ : (Edge V → ℝ) → ℝ) :
    (ofActiveEdgesEqEmpty F hF).branchIntegral u ρ =
      ρ (F.standardInterp u) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
