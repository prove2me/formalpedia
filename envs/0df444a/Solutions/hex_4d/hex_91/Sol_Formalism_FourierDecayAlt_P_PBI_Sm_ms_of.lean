-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.ms_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:03:11.632562+00:00
-- url     : https://prove2.me/submissions/48f18e7c-a8d7-4b08-9019-c5ae6ed41b9a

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
variable {r : ℕ} (T T' : ℝ)
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution (Z0 : G.Mat (r + 1)) : MS (fun Z : G.Mat (r + 1) => Matrix.of Z) Z0 := fun i j => (contDiff_apply_apply ℝ ℂ i j).contDiffAt
end Formalism.FourierDecayAlt.P.PBI.Sm
