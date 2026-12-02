-- Prove2me | solution 1 for P2M_DeGiorgi_p__le_crossover__9306fd9dc3e1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:35.460197+00:00
-- url     : https://prove2.me/submissions/e227aced-053e-42f0-acf7-433c524cd37d

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Theorems.hex_4c.hex_57.Thm_P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
import Theorems.hex_d3.hex_82.Thm_P2M_DeGiorgi_one_le___of_normalized_eef7dfa1951c

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    weakHarnackP0 A ≤ c_crossover' d := by
  unfold weakHarnackP0
  have hΛsqrt_ge : 1 ≤ A.1.Λ ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (one_le_Λ_of_normalized A) (by positivity)
  calc
    c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)
        ≤ c_crossover' d / 1 :=
          div_le_div_of_nonneg_left c_crossover'_pos.le (by norm_num) hΛsqrt_ge
    _ = c_crossover' d := div_one _
end DeGiorgi
