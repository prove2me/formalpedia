-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.two_mul_kernelTheta_lt_kernelR0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:43.8488+00:00
-- url     : https://prove2.me/submissions/c46af4c3-0551-46de-bd34-38d495ad43f0

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    2 * kernelTheta p d < kernelR0 p d := by
  unfold kernelTheta
  have hr0 := two_lt_kernelR0 hp hd
  have hden : 0 < 2 * kernelR0 p d := by positivity
  have hscale : 1 < 2 * kernelR0 p d := by linarith
  have hgap : 0 < kernelR0 p d - 2 := by linarith
  have hfrac : (kernelR0 p d - 2) / (2 * kernelR0 p d) <
      kernelR0 p d - 2 := by
    rw [div_lt_iff₀ hden]
    nlinarith [mul_pos hgap (sub_pos.mpr hscale)]
  have hid :
      2 * (1 + (kernelR0 p d - 2) / (4 * kernelR0 p d)) =
        2 + (kernelR0 p d - 2) / (2 * kernelR0 p d) := by
    field_simp [ne_of_gt (two_lt_kernelR0 hp hd)]
    ring
  rw [hid]
  linarith
end V7.Stage5AboveTwoLower
