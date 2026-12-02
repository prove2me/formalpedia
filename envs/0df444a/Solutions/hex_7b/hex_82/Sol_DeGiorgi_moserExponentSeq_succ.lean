-- Prove2me | solution 1 for DeGiorgi.moserExponentSeq_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:41:24.598778+00:00
-- url     : https://prove2.me/submissions/f88b4d3b-05a7-46d3-a05a-922018072d18

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (p₀ : ℝ) (n : ℕ) :
    moserExponentSeq d p₀ (n + 1) = moserChi d * moserExponentSeq d p₀ n := by
  rw [moserExponentSeq, pow_succ, moserExponentSeq]
  ring
end DeGiorgi
