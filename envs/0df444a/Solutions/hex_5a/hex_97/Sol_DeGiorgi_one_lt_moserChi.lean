-- Prove2me | solution 1 for DeGiorgi.one_lt_moserChi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:40:32.126959+00:00
-- url     : https://prove2.me/submissions/97858619-542a-44ac-ab62-ba0c5845d663

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) :
    1 < moserChi d := by
  rw [moserChi]
  have hden_pos : 0 < (d : ℝ) - 2 := by linarith
  have : (d : ℝ) - 2 < (d : ℝ) := by linarith
  exact (one_lt_div hden_pos).2 this
end DeGiorgi
