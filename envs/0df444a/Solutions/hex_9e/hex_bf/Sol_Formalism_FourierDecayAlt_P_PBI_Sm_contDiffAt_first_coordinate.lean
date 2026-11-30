-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.contDiffAt_first_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:30.920392+00:00
-- url     : https://prove2.me/submissions/17c97e8c-2f1b-4325-85f1-3de10b76db08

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
theorem _root_.solution {c : E → Co r} (hc : ContDiffAt ℝ ∞' c x) (a : Fin r) :
    ContDiffAt ℝ ∞' (fun y => (c y).1 a) x := contDiffAt_pi.mp hc.fst a
end Formalism.FourierDecayAlt.P.PBI.Sm
