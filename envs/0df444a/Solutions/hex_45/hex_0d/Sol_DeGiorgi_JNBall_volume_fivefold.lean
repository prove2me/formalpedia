-- Prove2me | solution 1 for DeGiorgi.JNBall.volume_fivefold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:15:07.162317+00:00
-- url     : https://prove2.me/submissions/cd5aab37-47bc-4421-a8f5-6d466ef08636

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Theorems.hex_28.hex_16.Thm_DeGiorgi_JNBall_volumeReal_fivefold

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
namespace JNBall
theorem _root_.solution {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    volume b.fivefold = ENNReal.ofReal ((5 : ℝ) ^ d) * volume b.carrier := by
  have hleft : volume b.fivefold ≠ ⊤ := measure_ball_lt_top.ne
  have hright : ENNReal.ofReal ((5 : ℝ) ^ d) * volume b.carrier ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  rw [← ENNReal.toReal_eq_toReal_iff' hleft hright]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (5:ℝ) ^ d)]
  exact b.volumeReal_fivefold
end JNBall
end DeGiorgi
