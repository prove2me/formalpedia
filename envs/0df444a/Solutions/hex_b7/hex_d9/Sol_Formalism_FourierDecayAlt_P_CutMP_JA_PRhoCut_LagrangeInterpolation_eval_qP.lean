-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation.eval_qP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:42.726798+00:00
-- url     : https://prove2.me/submissions/0a7ee7d1-801e-4e4a-a764-1cb66250878f

import Definitions.hex_c3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
import Definitions.hex_aa.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoLagrange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation
theorem _root_.solution (P : M.Par) (ρ : M.Ty P) (Y : ℂ) : (qP P ρ).eval Y = M.xC P ρ Y := by
  rw [qP, Polynomial.eval_prod]
  simp [M.xC]
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation
