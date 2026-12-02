-- Prove2me | solution 1 for DeGiorgi.C_DeGiorgi_subsolution_normalized_sq_le_C_Moser
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:38:05.301228+00:00
-- url     : https://prove2.me/submissions/06a0769c-e4f6-4055-85b1-d8b89b936580

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Theorems.hex_c3.hex_0b.Thm_DeGiorgi_C_DeGiorgi_subsolution_normalized_sq_le_C_MoserAnchor
import Theorems.hex_76.hex_34.Thm_DeGiorgi_C_MoserAnchor_le_C_Moser

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution :
    (C_DeGiorgi_subsolution_normalized d) ^ 2 ≤ C_Moser d := by
  exact
    (C_DeGiorgi_subsolution_normalized_sq_le_C_MoserAnchor (d := d)).trans
      (C_MoserAnchor_le_C_Moser (d := d))
end DeGiorgi
