-- Prove2me | solution 1 for GlobalTheory.LeviCut.adj_zero_of_adjBdd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:42:30.908715+00:00
-- url     : https://prove2.me/submissions/f9c18311-f694-4d83-a0e1-8091056267d9

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_35.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointActionEndomorphismWeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut
theorem solution {A : Type} [Ring A] [Algebra ℚ A] : adj (0 : A) = 0 := by
  ext T
  simp [adj]
