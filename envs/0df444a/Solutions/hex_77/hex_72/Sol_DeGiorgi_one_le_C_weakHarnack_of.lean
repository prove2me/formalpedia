-- Prove2me | solution 1 for DeGiorgi.one_le_C_weakHarnack_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:51.999127+00:00
-- url     : https://prove2.me/submissions/c3b75ac2-c35f-4d81-9dfc-aa9c598b075d

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Theorems.hex_3a.hex_e0.Thm_DeGiorgi_one_le_C_weakHarnack


set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution : 1 ≤ C_weakHarnack_of d := by
  unfold C_weakHarnack_of
  split
  · next hd => exact one_le_C_weakHarnack hd
  · exact le_refl 1
end DeGiorgi
