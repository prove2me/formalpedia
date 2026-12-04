-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.ev_thb_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:22.237647+00:00
-- url     : https://prove2.me/submissions/cb4b5c03-2c0f-46a9-9e77-abf147523c67

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_d2.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_thb_gg
import Theorems.hex_3e.hex_9a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_fd_phi
import Theorems.hex_27.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_eval_zeta
import Theorems.hex_5c.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zb
import Theorems.hex_19.hex_d2.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_thb_gg
import Theorems.hex_f7.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_wirt_zb
import Theorems.hex_6b.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_thb
import Theorems.hex_6b.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_fd_phi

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
theorem _root_.solution (hτ : 0 ≤ τ) {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) (q : Qp 0 τ) :
    ev (thb (phiS (τ := τ) hφ)) q = ((LE.ld 1 φ (Gf τ q.1) / Gf τ q.1 : ℝ) : ℂ) * (q.1.2 * conj q.1.2) := by
  have e := congrArg (fun f => ev f q) (thb_gg (τ := τ) hτ)
  simp only [ev_thb, ev_mul, eval_zeta, ev_zb, wirt_zb] at e
  rw [ev_thb, wirt_zb, fd_phi, fd_phi, ← e]; ring
end Formalism.FourierDecayAlt.P.MAx2.J0
