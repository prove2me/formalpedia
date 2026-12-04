-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication.glev0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:55:26.376375+00:00
-- url     : https://prove2.me/submissions/090d074a-c722-43dd-b47f-f29a6268132f

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_1c.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightChartHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.rwcN
attribute [local instance] Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.rwcS
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication
variable {d : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication
theorem _root_.solution {k r : ℕ} {g : B.Mat k r} (hg : g ∈ B.GV k r) : g ∈ Q.Glev k r 0 :=
  ⟨hg, fun _ ha => absurd ha (Nat.not_lt_zero _)⟩
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication
