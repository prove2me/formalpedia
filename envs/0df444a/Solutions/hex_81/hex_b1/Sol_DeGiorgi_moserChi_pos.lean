-- Prove2me | solution 1 for DeGiorgi.moserChi_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:40:30.924142+00:00
-- url     : https://prove2.me/submissions/55053753-d3f4-4190-aaf4-3d735d067768

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) :
    0 < moserChi d := by
  rw [moserChi]
  have hnum_pos : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  have hden_pos : 0 < (d : ℝ) - 2 := by linarith
  exact div_pos hnum_pos hden_pos
end DeGiorgi
