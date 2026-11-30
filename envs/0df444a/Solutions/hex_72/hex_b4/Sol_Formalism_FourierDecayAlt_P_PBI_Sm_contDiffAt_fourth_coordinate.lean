-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.contDiffAt_fourth_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:42:21.08013+00:00
-- url     : https://prove2.me/submissions/d2c3c7bc-4d3f-448c-a415-da4161097e3b

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution {c : E → Co r} (hc : ContDiffAt ℝ ∞' c x) : ContDiffAt ℝ ∞' (fun y => (c y).2.2.2) x := hc.snd.snd.snd
end Formalism.FourierDecayAlt.P.PBI.Sm
