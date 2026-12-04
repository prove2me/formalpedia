-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.reversed_adjoint_block_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:43:46.347252+00:00
-- url     : https://prove2.me/submissions/83734fe3-91c7-4078-a653-3b32200c573f

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_93.hex_28.Thm_Formalism_FourierDecayAlt_P_Ux2_wMat_mul_apply
import Theorems.hex_0a.hex_87.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_mul_apply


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
open Dx2.Split
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution {n m : ℕ} (c : Matrix (Fin m) (Fin n) ℂ) (H : Matrix (Fin m) (Fin m) ℂ) (a : Fin n) (p : Fin m) :
    (-(G.wMat n * cᴴ * H)) a p = -(cᴴ * H) a.rev p := by
  rw [Matrix.neg_apply, Matrix.mul_assoc, Ux3.wMat_mul_apply]
end Formalism.FourierDecayAlt.P.PBH
