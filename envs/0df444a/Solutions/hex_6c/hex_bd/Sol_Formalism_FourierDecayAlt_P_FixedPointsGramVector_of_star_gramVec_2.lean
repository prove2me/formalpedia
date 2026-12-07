-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.FixedPointsGramVector.of_star_gramVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:37.787015+00:00
-- url     : https://prove2.me/submissions/a4e9cdd2-d4fc-4958-9374-3d803d2d2e9b

import Definitions.hex_1f.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedFrameProperty
import Definitions.hex_34.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormBasics
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.FixedPointsGramVector
open C2x5 C2x6 C2x7 HermitianProjections
variable {k r : ℕ}
theorem solution (z z' : Fin (2 * r + k + 1) → ℂ) (γ : B.Mat k r) :
    (Matrix.of fun i j => star (gramVec k r z z' γ i j)) = (gnB k r z z' γ)ᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
