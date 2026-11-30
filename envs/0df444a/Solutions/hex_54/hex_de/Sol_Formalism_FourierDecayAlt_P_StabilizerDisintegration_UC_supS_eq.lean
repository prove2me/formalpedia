-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.supS_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:43.268198+00:00
-- url     : https://prove2.me/submissions/b857f36a-128a-4066-9a8d-21aaaf4781a1

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} (σ : Equiv.Perm (Fin m))
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
theorem _root_.solution (M : Matrix (Fin m) (Fin m) ℂ) : U.supS M = C2.simpleUp M := rfl
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
