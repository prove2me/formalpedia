-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.prW_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:09:57.538274+00:00
-- url     : https://prove2.me/submissions/ce7822b8-6702-4e87-ba6b-1ee6bbadd704

import Definitions.hex_0e.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasV
import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) : Continuous (D.prW k r z) :=
  (prWL (k := k) (r := r) z).continuous_of_finiteDimensional
end Formalism.FourierDecayAlt.P.CutBP.TNM
