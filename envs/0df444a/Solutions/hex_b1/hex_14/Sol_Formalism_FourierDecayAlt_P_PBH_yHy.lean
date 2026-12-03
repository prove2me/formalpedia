-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.yHy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:40.240681+00:00
-- url     : https://prove2.me/submissions/98159b4b-cbc8-4474-a204-841b4812a22b

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_f3.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBH_weyl_lift_eq_pair
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_48.hex_cd.Thm_Formalism_FourierDecayAlt_P_Ux2_skewOf_diag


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
theorem _root_.solution (y : U.RC k 1 ρ) :
    (G.wMat 1 * ((-(1 / 2 : ℂ)) • ((Matrix.of y.1)ᴴ * Hpk k ρ * Matrix.of y.1) + U.skewOf y.2)) 0 0 =
      -(1 / 2 : ℂ) * nn y + Complex.I * (dy y : ℂ) := by
  rw [weyl_lift_eq_pair, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Ux2.skewOf_diag]
  congr 2
end Formalism.FourierDecayAlt.P.PBH
