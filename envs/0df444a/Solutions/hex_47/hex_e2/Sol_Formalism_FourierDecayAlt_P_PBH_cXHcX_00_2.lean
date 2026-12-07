-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBH.cXHcX_00
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:40:52.607557+00:00
-- url     : https://prove2.me/submissions/be24e225-d699-4361-9c68-d229c2bd8517

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
theorem solution (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) :
    ((Matrix.of (XC x y).1)ᴴ * Hpk k ρ * Matrix.of (XC x y).1) 0 0 = nn y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
