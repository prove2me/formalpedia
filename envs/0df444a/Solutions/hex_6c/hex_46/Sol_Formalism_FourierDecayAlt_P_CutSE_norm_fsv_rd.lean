-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.norm_fsv_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:55:50.474118+00:00
-- url     : https://prove2.me/submissions/f743980c-c56e-4715-8ef1-f1054ca25c3a

import Definitions.hex_b6.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERD
import Definitions.hex_b3.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (s t : ℂ) : ‖fsv s t‖ = 1 := by
  unfold fsv
  rw [Complex.norm_exp]
  have h : (s * t - (starRingEnd ℂ) s * (starRingEnd ℂ) t).re = 0 := by
    rw [← map_mul, Complex.sub_re, Complex.conj_re, sub_self]
  rw [h, Real.exp_zero]
end Formalism.FourierDecayAlt.P.CutSE
