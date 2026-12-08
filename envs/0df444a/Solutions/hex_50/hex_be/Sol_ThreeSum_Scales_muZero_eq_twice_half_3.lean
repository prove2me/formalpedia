-- Prove2me | solution 3 for ThreeSum.Scales.muZero_eq_twice_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:21.669315+00:00
-- url     : https://prove2.me/submissions/eab1b6f4-8407-44f2-8fcc-5dbe95359dfa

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold muZero; try unfold microHalf; try unfold inputBits; first | rfl | omega | ring | norm_num | simp_all | grind)
