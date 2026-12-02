-- Prove2me | solution 1 for DeGiorgi.moserRadius_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:41:06.831872+00:00
-- url     : https://prove2.me/submissions/679e5631-4439-4a02-ada3-45d8a8f5ec4b

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (n : ℕ) :
    moserRadius n ≤ 1 := by
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 := by
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  rw [moserRadius]
  nlinarith
end DeGiorgi
