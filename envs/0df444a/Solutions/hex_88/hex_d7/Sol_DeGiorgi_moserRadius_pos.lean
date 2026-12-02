-- Prove2me | solution 1 for DeGiorgi.moserRadius_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:41:08.595787+00:00
-- url     : https://prove2.me/submissions/9b41b971-e263-4451-89bb-715bedcccd31

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (n : ℕ) :
    0 < moserRadius n := by
  rw [moserRadius]
  positivity
end DeGiorgi
