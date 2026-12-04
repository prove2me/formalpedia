-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.inner_add_right_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:29:20.881529+00:00
-- url     : https://prove2.me/submissions/4431828e-63c1-445d-b555-c5d89fe444e8

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_22.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_inner_eq_integral_alt
import Theorems.hex_d4.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_cj_add
import Theorems.hex_dd.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_inner_eq_integral_alt
import Theorems.hex_85.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_mul_right
import Theorems.hex_7a.hex_e4.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_eq_integral_alt
import Theorems.hex_b4.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_IE_add
import Theorems.hex_16.hex_f7.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_add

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
theorem _root_.solution {f : SmQ r TT} (hf : f ∈ Test r TT) (g₁ g₂ : SmQ r TT) :
    ip0 f (g₁ + g₂) = ip0 f g₁ + ip0 f g₂ := by
  rw [inner_eq_integral_alt, inner_eq_integral_alt, inner_eq_integral_alt, cj_add, mul_add, add_mul,
    IE_add (test_mul_right (test_mul_right hf _) _) (test_mul_right (test_mul_right hf _) _)]
end Formalism.FourierDecayAlt.P.MAx2.Adj
