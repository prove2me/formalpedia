-- Prove2me | solution 1 for DeGiorgi.C_DeGiorgi_subsolution_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:36:07.433187+00:00
-- url     : https://prove2.me/submissions/8fa990ac-0981-435e-98b4-4390105b8988

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_3d.hex_fe.Thm_DeGiorgi_C_DeGiorgiSmallness_pos
import Theorems.hex_f5.hex_44.Thm_DeGiorgi_K_DeGiorgi_subsolution_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (A : EllipticCoeff d (Metric.ball (0 : E) 1)) :
    0 < C_DeGiorgi_subsolution d A := by
  rw [C_DeGiorgi_subsolution]
  exact C_DeGiorgiSmallness_pos (d := d) (K_DeGiorgi_subsolution_pos (d := d) A)
end DeGiorgi
