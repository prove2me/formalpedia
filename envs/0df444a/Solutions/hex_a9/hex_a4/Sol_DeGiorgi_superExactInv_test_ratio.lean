-- Prove2me | solution 1 for DeGiorgi.superExactInv_test_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:08:56.39997+00:00
-- url     : https://prove2.me/submissions/5d9878d3-6ca1-4eeb-9c64-66bc34f71529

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
    |superExactShiftPow ε (-(1 + p)) t| ^ 2 /
        (-(deriv (superExactShiftReg ε (-(1 + p))) t)) =
      (ε + t) ^ (-p) / (1 + p) := by
  have hbase_pos : 0 < ε + t := by positivity
  have hpow_eq :
      superExactShiftPow ε (-(1 + p)) t = (ε + t) ^ (-(1 + p)) := by
    rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := -(1 + p)) hε ht.le]
  have hderiv_eq :
      -(deriv (superExactShiftReg ε (-(1 + p))) t) =
        (1 + p) * (ε + t) ^ (-(2 + p)) := by
    rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := -(1 + p)) hε ht]
    ring_nf
  have hpow_pos : 0 < superExactShiftPow ε (-(1 + p)) t := by
    rw [hpow_eq]
    exact Real.rpow_pos_of_pos hbase_pos _
  have hnegpow :
      (ε + t) ^ (-(2 + p)) = ((ε + t) ^ (2 + p))⁻¹ := by
    rw [Real.rpow_neg hbase_pos.le]
  calc
    |superExactShiftPow ε (-(1 + p)) t| ^ 2 /
        (-(deriv (superExactShiftReg ε (-(1 + p))) t))
        = (((ε + t) ^ (-(1 + p))) ^ 2) /
            ((1 + p) * (ε + t) ^ (-(2 + p))) := by
              rw [hpow_eq, hderiv_eq]
              congr 1
              rw [abs_of_pos (Real.rpow_pos_of_pos hbase_pos _)]
    _ = (((ε + t) ^ (-(1 + p))) ^ 2) /
          ((1 + p) * ((ε + t) ^ (2 + p))⁻¹) := by
            rw [hnegpow]
    _ = ((((ε + t) ^ (-(1 + p))) ^ 2) *
          (ε + t) ^ (2 + p)) / (1 + p) := by
            field_simp [show (1 + p : ℝ) ≠ 0 by linarith,
              show (ε + t) ^ (2 + p) ≠ 0 by
                exact (Real.rpow_pos_of_pos hbase_pos _).ne']
    _ = (ε + t) ^ (-p) / (1 + p) := by
          congr 1
          calc
            (((ε + t) ^ (-(1 + p))) ^ 2) * (ε + t) ^ (2 + p)
                = ((ε + t) ^ (-(1 + p)) * (ε + t) ^ (-(1 + p))) *
                    (ε + t) ^ (2 + p) := by
                    rw [pow_two]
            _ = (ε + t) ^ (-(1 + p) + (-(1 + p))) * (ε + t) ^ (2 + p) := by
                  rw [← Real.rpow_add hbase_pos]
            _ = (ε + t) ^ ((-(1 + p) + (-(1 + p))) + (2 + p)) := by
                  rw [← Real.rpow_add hbase_pos]
            _ = (ε + t) ^ (-p) := by ring_nf
end DeGiorgi
