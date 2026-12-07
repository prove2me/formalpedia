-- Prove2me | solution 2 for GlobalTheory.TauPeriod.weightAbsEntrySum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:12:34.217643+00:00
-- url     : https://prove2.me/submissions/9d7e7a93-c02f-4e3e-a0a0-3cd4464a5a39

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod
theorem solution {g : ℕ} (n : Fin g → ℤ) : 0 ≤ l1 n := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
