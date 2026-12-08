-- Prove2me | solution 3 for GlobalTheory.SiegelOpen.continuous_tauU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:26.207054+00:00
-- url     : https://prove2.me/submissions/f213d0c5-1f8c-4f9e-bd8a-4bb86b4d2b3c

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory
theorem solution (g : ℕ) : Continuous (tauU (g := g)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
