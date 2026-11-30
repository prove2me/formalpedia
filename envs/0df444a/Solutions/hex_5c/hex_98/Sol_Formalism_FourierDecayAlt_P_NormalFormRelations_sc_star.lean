-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.sc_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:45:47.591452+00:00
-- url     : https://prove2.me/submissions/4bdf0af1-b405-4089-a39e-3194c57eabe4

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (w : (MA.DQ P).Pr) : star (MA.sc P (MA.DQ P) w) = MA.sc P (MA.DQ P) (star w) := by
  rw [MA.sc, Matrix.scalar_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, MA.sc,
    Matrix.scalar_apply]
  rfl
end Formalism.FourierDecayAlt.P.NormalFormRelations
