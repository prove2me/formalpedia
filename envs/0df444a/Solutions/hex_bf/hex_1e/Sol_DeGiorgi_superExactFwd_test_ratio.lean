-- Prove2me | solution 1 for DeGiorgi.superExactFwd_test_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:09:03.330901+00:00
-- url     : https://prove2.me/submissions/a239a674-73a9-46f5-b5f2-b7e99a7d961c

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
    {ε p t : ℝ} (hε : 0 < ε) (_hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) :
    |superExactShiftPow ε (p - 1) t| ^ 2 /
        (-(deriv (superExactShiftReg ε (p - 1)) t)) =
      superExactShiftPow ε p t / (1 - p) := by
  have hbase_pos : 0 < ε + t := by positivity
  have hpow_eq :
      superExactShiftPow ε (p - 1) t = (ε + t) ^ (p - 1) := by
    rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := p - 1) hε ht.le]
  have hpow_p_eq :
      superExactShiftPow ε p t = (ε + t) ^ p := by
    rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := p) hε ht.le]
  have hpow_pos : 0 < superExactShiftPow ε (p - 1) t := by
    rw [hpow_eq]
    exact Real.rpow_pos_of_pos hbase_pos _
  have habs :
      |superExactShiftPow ε (p - 1) t| = (ε + t) ^ (p - 1) := by
    rw [hpow_eq, abs_of_pos (Real.rpow_pos_of_pos hbase_pos _)]
  have hderiv :
      deriv (superExactShiftReg ε (p - 1)) t =
        (p - 1) * (ε + t) ^ (p - 2) := by
    rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := p - 1) hε ht]
    congr 2
    ring_nf
  have hderiv_neg :
      -(deriv (superExactShiftReg ε (p - 1)) t) =
        (1 - p) * (ε + t) ^ (p - 2) := by
    rw [hderiv]
    ring
  have hpow_term_ne : (ε + t) ^ (p - 2) ≠ 0 := by
    exact (Real.rpow_pos_of_pos hbase_pos _).ne'
  calc
    |superExactShiftPow ε (p - 1) t| ^ 2 /
        (-(deriv (superExactShiftReg ε (p - 1)) t))
        = (((ε + t) ^ (p - 1)) ^ 2) /
            ((1 - p) * (ε + t) ^ (p - 2)) := by
              rw [habs, hderiv_neg]
    _ = (((ε + t) ^ (p - 1)) ^ 2 * ((ε + t) ^ (p - 2))⁻¹) / (1 - p) := by
          field_simp [show (1 - p : ℝ) ≠ 0 by linarith, hpow_term_ne]
    _ = ((ε + t) ^ p) / (1 - p) := by
          congr 1
          calc
            ((ε + t) ^ (p - 1)) ^ 2 * ((ε + t) ^ (p - 2))⁻¹
                = ((ε + t) ^ (p - 1 + (p - 1))) * ((ε + t) ^ (-(p - 2))) := by
                    rw [pow_two, ← Real.rpow_add hbase_pos]
                    rw [show ((ε + t) ^ (p - 2))⁻¹ = (ε + t) ^ (-(p - 2)) by
                      rw [Real.rpow_neg hbase_pos.le]]
            _ = (ε + t) ^ ((p - 1 + (p - 1)) + (-(p - 2))) := by
                  rw [← Real.rpow_add hbase_pos]
            _ = (ε + t) ^ p := by ring_nf
    _ = superExactShiftPow ε p t / (1 - p) := by
          rw [hpow_p_eq]
end DeGiorgi
