-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.bdd_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:04:56.287663+00:00
-- url     : https://prove2.me/submissions/20ae4073-a416-4400-9619-487c9f7b9cfe

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_66.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_ne
import Theorems.hex_b1.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zi
import Theorems.hex_72.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zbi
import Theorems.hex_27.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_eval_zeta
import Theorems.hex_5c.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zb
import Theorems.hex_72.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_z_ne
import Theorems.hex_b7.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zi
import Theorems.hex_cb.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zbi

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
theorem _root_.solution (hτ : 0 ≤ τ) (δ : ℝ) : Bdd δ ((z : S τ) * zbi) ∧ Bdd δ ((zb : S τ) * zi) := by
  constructor
  · refine ⟨1, zero_le_one, fun q _ => ?_⟩
    rw [ev_mul, eval_zeta, ev_zbi hτ, norm_mul, norm_inv, Complex.norm_conj, mul_inv_cancel₀ (norm_ne_zero_iff.2 (z_ne hτ q))]
  · refine ⟨1, zero_le_one, fun q _ => ?_⟩
    rw [ev_mul, ev_zb, ev_zi hτ, norm_mul, norm_inv, Complex.norm_conj, mul_inv_cancel₀ (norm_ne_zero_iff.2 (z_ne hτ q))]
end Formalism.FourierDecayAlt.P.MAx2.J0
