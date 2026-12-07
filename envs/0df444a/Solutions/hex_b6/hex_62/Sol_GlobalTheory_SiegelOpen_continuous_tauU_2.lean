-- Prove2me | solution 2 for GlobalTheory.SiegelOpen.continuous_tauU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:38:03.242484+00:00
-- url     : https://prove2.me/submissions/911d6e76-035b-4a6e-91ca-3789c7398186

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
