-- Prove2me | solution 2 for GlobalTheory.KFinAvg.peak_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:25.363301+00:00
-- url     : https://prove2.me/submissions/e1ab8538-f6bf-416d-9e23-5d18596c8c5c

import Mathlib
import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPeakProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinAvg
theorem solution (n : ℕ) : Continuous (peak n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold peak; first | fun_prop | continuity | measurability | simp_all | aesop)
