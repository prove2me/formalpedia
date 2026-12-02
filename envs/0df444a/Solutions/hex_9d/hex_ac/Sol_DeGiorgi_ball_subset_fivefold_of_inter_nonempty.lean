-- Prove2me | solution 1 for DeGiorgi.ball_subset_fivefold_of_inter_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:15:26.960721+00:00
-- url     : https://prove2.me/submissions/a877a286-36ac-4a90-ac3f-701c9b706412

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {a c d : E} {ρ r s : ℝ}
    (hsub : Metric.ball a ρ ⊆ Metric.ball c r)
    (hint : (Metric.ball c r ∩ Metric.ball d s).Nonempty)
    (hrad : r ≤ 2 * s) :
    Metric.ball a ρ ⊆ Metric.ball d (5 * s) := by
  intro y hy
  rcases hint with ⟨z, hzcr, hzds⟩
  have hycr : y ∈ Metric.ball c r := hsub hy
  have hzc : dist c z < r := by simpa [dist_comm] using hzcr
  have hyd : dist y d < 5 * s := by
    calc
      dist y d ≤ dist y c + dist c z + dist z d := by
        exact dist_triangle4 y c z d
      _ < r + r + s := by
        have hyc : dist y c < r := by simpa [Metric.mem_ball] using hycr
        have hzd : dist z d < s := by simpa [Metric.mem_ball] using hzds
        linarith
      _ ≤ 5 * s := by linarith
  exact hyd
end DeGiorgi
