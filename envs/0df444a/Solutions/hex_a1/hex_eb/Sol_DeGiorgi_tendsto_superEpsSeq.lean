-- Prove2me | solution 1 for DeGiorgi.tendsto_superEpsSeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:11:29.310711+00:00
-- url     : https://prove2.me/submissions/19f8ef62-5088-4758-a52f-f97ede43d39a

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
namespace DeGiorgi
theorem _root_.solution :
    Filter.Tendsto superEpsSeq Filter.atTop (nhds 0) := by
  unfold superEpsSeq
  have hbase : Filter.Tendsto (fun n : ℕ => n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_add_atTop_nat 1
  have h :=
    ((tendsto_inv_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0)).comp hbase)
  refine h.congr' ?_
  exact Filter.Eventually.of_forall fun n => by
    change ((((n + 1 : ℕ) : ℝ))⁻¹) = (((n : ℝ) + 1)⁻¹)
    norm_num [Nat.cast_add]
end DeGiorgi
