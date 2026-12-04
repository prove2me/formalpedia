-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.L2.square_integrable_gamma_zetabar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:11:50.225584+00:00
-- url     : https://prove2.me/submissions/6e981835-6f84-4fee-bef1-78bead616ed4

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_72.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zbi
import Theorems.hex_cb.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zbi
import Theorems.hex_ec.hex_7f.Thm_P2M_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le__73e4e83bee44
import Theorems.hex_aa.hex_2b.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ideleNorm_embedding_neg_one_real
import Theorems.hex_29.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_norm_gg
import Theorems.hex_2d.hex_5d.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_gg_div_le
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
namespace L2
theorem _root_.solution (hτ : 0 ≤ τ) {f : S τ} (h : L2 (z * f)) : L2 (gg * (zbi * f)) :=
  L2.of_le' h 1 fun q => by
    rw [ev_mul, ev_mul, ev_mul, norm_mul, norm_mul, norm_mul, ideleNorm_embedding_neg_one_real, norm_gg, ev_zbi hτ, norm_inv,
      Complex.norm_conj, one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gg_div_le hτ q) (norm_nonneg _)
end L2
end Formalism.FourierDecayAlt.P.MAx2.J0
