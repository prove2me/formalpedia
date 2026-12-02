-- Prove2me | solution 1 for DeGiorgi.john_nirenberg_iteration_rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:12:07.151103+00:00
-- url     : https://prove2.me/submissions/7d643a3d-8962-4387-bdbf-8f46a3ac92a0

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
theorem _root_.solution (θ lam A : ℝ) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (k : ℕ) (hk : (↑k : ℝ) ≥ lam / A - 1) :
    ENNReal.ofReal (θ ^ k) ≤
      ENNReal.ofReal (1 / θ) * ENNReal.ofReal (Real.exp (-lam * (-Real.log θ / A))) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (θ ^ k : ℝ) = θ ^ (k : ℝ) from by rw [Real.rpow_natCast]]
  have h1 : θ ^ (k : ℝ) ≤ θ ^ (lam / A - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hθ_pos (le_of_lt hθ_lt) hk
  have h2 : θ ^ (lam / A - 1) = 1 / θ * Real.exp (-lam * (-Real.log θ / A)) := by
    rw [Real.rpow_def_of_pos hθ_pos]
    have h_inv : (1 : ℝ) / θ = Real.exp (-Real.log θ) := by
      rw [Real.exp_neg, Real.exp_log hθ_pos, one_div]
    rw [h_inv, ← Real.exp_add]
    congr 1
    ring
  linarith
end DeGiorgi
