-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.isAdj_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:54:56.213152+00:00
-- url     : https://prove2.me/submissions/f60aa512-8f68-4265-a843-ff9adcaf824f

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_d0.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_alg_fst
import Theorems.hex_fd.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_alg_fst
import Theorems.hex_df.hex_62.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_smul
import Theorems.hex_5c.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_smul_left_alt
import Theorems.hex_98.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_smul_right_alt
import Theorems.hex_61.hex_38.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_alg_fst
import Theorems.hex_88.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_alg_snd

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
theorem _root_.solution (z : ℂ) : IsAdj (algebraMap ℂ (anQ r TT).Pr z) :=
  ⟨fun f hf => by rw [alg_fst]; exact test_smul z hf,
    fun g hg => by rw [alg_snd]; exact test_smul _ hg,
    fun f _ g _ => by rw [alg_fst, alg_snd, inner_smul_left_alt, inner_smul_right_alt, Complex.conj_conj]⟩
end Formalism.FourierDecayAlt.P.MAx2.Adj
