-- Prove2me | solution 2 for ThreeSum.Scales.muZero_eq_twice_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:22.713483+00:00
-- url     : https://prove2.me/submissions/06828cb3-151e-44ab-bec2-683d9e575959

import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Definitions.hex_30.hex_25.Def_Submission_ThreeSum_Asymptotics
import Definitions.hex_f2.hex_33.Def_Submission_ThreeSum_PrimeDensity
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Definitions.hex_96.hex_36.Def_Submission_ThreeSum_Scales
set_option autoImplicit false
open ThreeSum ThreeSum.Scales
open Filter Real
open scoped Topology
noncomputable section
theorem solution (n : ℕ) : muZero n = 2 * microHalf (inputBits n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
