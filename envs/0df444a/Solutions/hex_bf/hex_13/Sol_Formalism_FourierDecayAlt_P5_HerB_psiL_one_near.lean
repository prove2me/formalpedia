-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.psiL_one_near
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:56:14.211135+00:00
-- url     : https://prove2.me/submissions/cd524e79-c0cc-4717-8842-d912ad912217

import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

namespace Aux
theorem one_near (n : ℕ) (c : ℂ) (hc : c ≠ 0) (h : |Real.log ‖c‖| < (n : ℝ) + 1) : psiL n =ᶠ[𝓝 c] fun _ => 1 := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hcont : ContinuousAt (fun x : ℂ => |Real.log ‖x‖|) c :=
    (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hc)).abs
  filter_upwards [isOpen_ne.mem_nhds hc, hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds h)] with x hx hx2
  unfold HerB.psiL
  rw [if_neg hx]
  refine HerB.bumpR.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hn]
  show _ ≤ (1:ℝ)
  rw [div_le_one hn]
  exact le_of_lt hx2

end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (n : ℕ) (c : ℂ) (hc : c ≠ 0) (h : |Real.log ‖c‖| < (n : ℝ) + 1) :
    psiL n =ᶠ[𝓝 c] fun _ => 1  := by
  exact Aux.one_near n c hc h

