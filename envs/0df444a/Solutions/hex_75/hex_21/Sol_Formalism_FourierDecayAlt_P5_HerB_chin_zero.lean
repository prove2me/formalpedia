-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.chin_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:34.363771+00:00
-- url     : https://prove2.me/submissions/4e16ea10-9a94-4734-9531-33e5319310f1

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
theorem _root_.solution (n : ℕ) (w : ℂ) (hw : 2 * ((n : ℝ) + 1) ≤ ‖w‖) : chin n w = 0  := by
  unfold Formalism.FourierDecayAlt.P5.HerB.chin Formalism.FourierDecayAlt.P5.HerB.chi
  rw [Complex.ofReal_eq_zero]
  refine Formalism.FourierDecayAlt.P5.HerB.bump0.zero_of_le_dist ?_
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hn.le]
  show (2:ℝ) ≤ ((n:ℝ)+1)⁻¹ * ‖w‖
  rw [inv_mul_eq_div, le_div_iff₀ hn]
  exact hw

