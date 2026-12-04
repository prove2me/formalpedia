-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.dR_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:56:02.234923+00:00
-- url     : https://prove2.me/submissions/121e19e4-9701-4bd5-9e4a-20d6acd158b3

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_f0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpFundQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.FourierDecayAlt.P.MAx2.Adj
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution (x : E r) : 0 ≤ dR x := by
  unfold dR
  exact Finset.prod_nonneg fun l _ => inv_nonneg.2 (Complex.normSq_nonneg _)
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
