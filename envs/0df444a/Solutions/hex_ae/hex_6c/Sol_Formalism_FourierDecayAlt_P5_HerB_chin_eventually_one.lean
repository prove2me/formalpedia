-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.chin_eventually_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:33:06.476622+00:00
-- url     : https://prove2.me/submissions/dd1b777e-0acf-4c06-a569-037ae85fc31e

import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (n : ℕ) (w : ℂ) (hw : ‖w‖ < (n : ℝ) + 1) : chin n =ᶠ[𝓝 w] fun _ => 1 := by
  have hopen : IsOpen {v : ℂ | ‖v‖ < (n : ℝ) + 1} := isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds hw] with v hv
  show chin n v = 1
  unfold chin chi
  rw [bump0.one_of_mem_closedBall, Complex.ofReal_one]
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
  show ((n : ℝ) + 1)⁻¹ * ‖v‖ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith
end Formalism.FourierDecayAlt.P5.HerB
