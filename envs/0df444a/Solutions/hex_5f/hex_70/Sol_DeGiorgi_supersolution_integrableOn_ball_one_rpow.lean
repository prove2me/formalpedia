-- Prove2me | solution 1 for DeGiorgi.supersolution_integrableOn_ball_one_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:18:05.692277+00:00
-- url     : https://prove2.me/submissions/c2aa7fdd-67e5-4e68-a9f6-2c9a1bd2e2da

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2)
    (hsuper : IsSupersolution A.1 u) :
    IntegrableOn (fun x => |u x| ^ p) (Metric.ball (0 : E) 1) volume := by
  let μ : Measure E := volume.restrict (Metric.ball (0 : E) 1)
  haveI : IsFiniteMeasure μ := by
    dsimp [μ]
    rw [isFiniteMeasure_restrict]
    exact measure_ne_top_of_subset Metric.ball_subset_closedBall
      (isCompact_closedBall (0 : E) (1 : ℝ)).measure_lt_top.ne
  let hu : MemW1pWitness 2 u (Metric.ball (0 : E) 1) := hsuper.1.someWitness
  have hu_memLp_p :
      MemLp u (ENNReal.ofReal p) μ := by
    exact hu.memLp.mono_exponent <| by
      simpa using (ENNReal.ofReal_le_ofReal hp2)
  have hint :
      Integrable (fun x => ‖u x‖ ^ p) μ := by
    have hint' :=
      hu_memLp_p.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp.le] using hint'
  simpa [μ, IntegrableOn, Real.norm_eq_abs] using hint
end DeGiorgi
