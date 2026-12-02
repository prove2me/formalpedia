-- Prove2me | solution 1 for GlobalTheory.rpow_three_halves_sq_eq_cube
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:54:59.241039+00:00
-- url     : https://prove2.me/submissions/88f19410-e31c-4dac-a4cb-5f8362e460ad

import Definitions.hex_41.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhoNNormLeAndCasimirArith
import Definitions.hex_8e.hex_36.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HalfSumRootsStandard
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory
theorem _root_.solution {x : ℝ} (hx : 0 ≤ x) : (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3  := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

