-- Prove2me | solution 1 for DeGiorgi.one_le_localMoserBase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:19.053283+00:00
-- url     : https://prove2.me/submissions/bd5e69fa-b421-4aa1-8f7a-a2cf2a2ba566

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser


set_option autoImplicit false
noncomputable section
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution (d : ℕ) [NeZero d] (hd : 2 < (d : ℝ)) :
    1 ≤ localMoserBase d := by
  unfold localMoserBase
  have hcm : 1 ≤ C_Moser d := one_le_C_Moser (d := d)
  have hpow1 : 1 ≤ ((d : ℝ) - 1) ^ (d : ℝ) := by
    have hbase : 1 ≤ (d : ℝ) - 1 := by linarith
    exact Real.one_le_rpow hbase (by positivity)
  have hpow2 : 1 ≤ (4 : ℝ) ^ (d : ℝ) := by
    exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcm hpow1) hpow2
end DeGiorgi
