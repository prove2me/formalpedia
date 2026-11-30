-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.locOp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:24:15.422617+00:00
-- url     : https://prove2.me/submissions/01c76b1f-3dd7-4b4d-89e3-5cec1eb011d6

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (z : ℂ) {T : Module.End ℂ (MA.SmQ r TT)} (hT : LocOpQ T) : LocOpQ (z • T) := by
  intro h₁ h₂ c V hV hag q hq hqV
  have e : ∀ h : MA.SmQ r TT, (((z • T) h : MA.SmQ r TT) : MA.Qp r TT → ℂ) q =
      z * (T h : MA.Qp r TT → ℂ) q := fun h => rfl
  rw [e, e, hT h₁ h₂ c V hV hag q hq hqV]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
