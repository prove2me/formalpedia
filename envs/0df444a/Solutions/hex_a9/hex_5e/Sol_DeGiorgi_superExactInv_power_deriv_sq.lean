-- Prove2me | solution 1 for DeGiorgi.superExactInv_power_deriv_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:14:00.811162+00:00
-- url     : https://prove2.me/submissions/5028d7ed-9200-4466-a33a-46f618a8812e

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    {ε p t : ℝ} (hε : 0 < ε) (hp : 0 < p) (ht : 0 < t) :
    (deriv (superExactShiftReg ε (-(p / 2))) t) ^ 2 =
      (p ^ 2 / (4 * (1 + p))) *
        (-(deriv (superExactShiftReg ε (-(1 + p))) t)) := by
  have hbase_pos : 0 < ε + t := by positivity
  have hderiv_pow :
      deriv (superExactShiftReg ε (-(p / 2))) t =
        (-(p / 2)) * (ε + t) ^ (-(p / 2) - 1) := by
    rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := -(p / 2)) hε ht]
  have hderiv_test :
      -(deriv (superExactShiftReg ε (-(1 + p))) t) =
        (1 + p) * (ε + t) ^ (-(2 + p)) := by
    rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := -(1 + p)) hε ht]
    ring_nf
  calc
    (deriv (superExactShiftReg ε (-(p / 2))) t) ^ 2
        = ((p / 2) ^ 2) * (ε + t) ^ (-(2 + p)) := by
            rw [hderiv_pow]
            calc
              ((-(p / 2)) * (ε + t) ^ (-(p / 2) - 1)) ^ 2
                  = (p / 2) ^ 2 *
                      ((ε + t) ^ (-(p / 2) - 1) * (ε + t) ^ (-(p / 2) - 1)) := by
                      ring_nf
              _ = (p / 2) ^ 2 * ((ε + t) ^ ((-(p / 2) - 1) + (-(p / 2) - 1))) := by
                    congr 1
                    rw [← Real.rpow_add hbase_pos]
              _ = (p / 2) ^ 2 * (ε + t) ^ (-(2 + p)) := by
                    congr 2
                    ring_nf
    _ = (p ^ 2 / (4 * (1 + p))) *
          ((1 + p) * (ε + t) ^ (-(2 + p))) := by
            field_simp [show (1 + p : ℝ) ≠ 0 by linarith]
            ring
    _ = (p ^ 2 / (4 * (1 + p))) *
          (-(deriv (superExactShiftReg ε (-(1 + p))) t)) := by
            rw [hderiv_test]
end DeGiorgi
