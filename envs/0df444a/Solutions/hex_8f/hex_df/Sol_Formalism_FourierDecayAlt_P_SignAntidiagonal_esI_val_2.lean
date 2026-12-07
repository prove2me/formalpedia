-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SignAntidiagonal.esI_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:56.772486+00:00
-- url     : https://prove2.me/submissions/b72a6a5d-bb1e-43f9-aa0b-6886a23d4a5f

import Definitions.hex_51.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DpsiIsDerivation
import Definitions.hex_84.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangularFactorMiddleRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
noncomputable section
variable {k r : ℕ}
theorem solution (b : Fin r) : (esI k r b).val = 2 * r + k - b.val := by 
  rfl
