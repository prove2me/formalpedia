-- Prove2me | solution 3 for ThreeSum.Switch.actual_totalSize
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:16.532215+00:00
-- url     : https://prove2.me/submissions/affe50e4-7137-40d8-94ee-1433425862b3

import Definitions.hex_aa.hex_73.Def_Submission_ThreeSum_BandScales
import Mathlib.Data.Finset.Max
import Definitions.hex_e4.hex_a2.Def_Submission_ThreeSum_Switch
set_option autoImplicit false
open ThreeSum ThreeSum.Switch
open Set ThreeSum.Parameters ThreeSum.Scales
set_option maxHeartbeats 0
noncomputable section
theorem solution (n : ℕ) : mu n = blockCount (inputBits n) * muZero n := by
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
  | (try unfold blockCount; try unfold inputBits; try unfold muZero; first | rfl | omega | ring | norm_num | simp_all | grind)
