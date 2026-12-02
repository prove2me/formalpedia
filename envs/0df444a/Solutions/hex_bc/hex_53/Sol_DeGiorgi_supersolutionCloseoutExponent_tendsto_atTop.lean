-- Prove2me | solution 1 for DeGiorgi.supersolutionCloseoutExponent_tendsto_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:19:56.387125+00:00
-- url     : https://prove2.me/submissions/9b953580-876b-4a85-86f6-983a8f581710

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
import Theorems.hex_5a.hex_97.Thm_DeGiorgi_one_lt_moserChi


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ)) :
    Filter.Tendsto (fun n : ℕ => 2 * moserChi d ^ n) Filter.atTop Filter.atTop := by
  exact Filter.Tendsto.const_mul_atTop (by norm_num : 0 < (2 : ℝ))
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_moserChi (d := d) hd))
end DeGiorgi
