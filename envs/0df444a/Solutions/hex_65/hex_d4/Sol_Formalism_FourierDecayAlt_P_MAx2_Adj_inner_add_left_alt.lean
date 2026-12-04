-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.inner_add_left_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:29:23.808277+00:00
-- url     : https://prove2.me/submissions/b17dd2e3-4bb0-4bd4-969c-a5457a4bae58

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_22.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_inner_eq_integral_alt
import Theorems.hex_dd.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_inner_eq_integral_alt
import Theorems.hex_85.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_mul_right
import Theorems.hex_7a.hex_e4.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_eq_integral_alt
import Theorems.hex_b4.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_IE_add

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Adj
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.Adj
theorem _root_.solution {f₁ f₂ : SmQ r TT} (h₁ : f₁ ∈ Test r TT) (h₂ : f₂ ∈ Test r TT) (g : SmQ r TT) :
    ip0 (f₁ + f₂) g = ip0 f₁ g + ip0 f₂ g := by
  rw [inner_eq_integral_alt, inner_eq_integral_alt, inner_eq_integral_alt, add_mul, add_mul,
    IE_add (test_mul_right (test_mul_right h₁ _) _) (test_mul_right (test_mul_right h₂ _) _)]
end Formalism.FourierDecayAlt.P.MAx2.Adj
