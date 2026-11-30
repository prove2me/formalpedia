-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.one_lt_kernelTheta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:39.335894+00:00
-- url     : https://prove2.me/submissions/3627dc44-209f-47bc-82c8-cc7da63cf0a5

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {p : ℝ} {d : ℕ} (hp : 2 < p) (hd : 2 ≤ d) :
    1 < kernelTheta p d := by
  unfold kernelTheta
  have hr0 := two_lt_kernelR0 hp hd
  have hfrac : 0 < (kernelR0 p d - 2) / (4 * kernelR0 p d) := by
    positivity
  linarith
end V7.Stage5AboveTwoLower
