-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.int_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:53:15.954146+00:00
-- url     : https://prove2.me/submissions/7b0f5f43-85a6-4f5b-9ec8-852d48f181f9

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_c4.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ringSpec_normalisedCharacter_eq
import Theorems.hex_a0.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ext_val
import Theorems.hex_29.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ringSpec_normalisedCharacter_eq
import Theorems.hex_3f.hex_2e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ext_val
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution (f : S τ) : ∫ q, ev f q ∂mu0 0 τ = ∫ x, ext f.1 x := by
  rw [ringSpec_normalisedCharacter_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Qset 0 τ) (fun x hx => by simp [ext, hx]),
    ← integral_subtype_comap (Qset_open 0 τ).measurableSet]
  congr 1; funext q; exact (ext_val _ q).symm
end Formalism.FourierDecayAlt.P.MAx2.J0
