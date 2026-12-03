-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P5.HerB.chin_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:49:43.837149+00:00
-- url     : https://prove2.me/submissions/0686b16f-978f-49ec-b3fc-599c331501c9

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
theorem _root_.solution (n : ℕ) (w : ℂ) (hw : 2 * ((n : ℝ) + 1) ≤ ‖w‖) : chin n w = 0 := by
  unfold chin chi
  rw [bump0.zero_of_le_dist, Complex.ofReal_zero]
  show (2 : ℝ) ≤ dist (((n : ℝ) + 1)⁻¹ • w) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹),
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hw
end Formalism.FourierDecayAlt.P5.HerB
