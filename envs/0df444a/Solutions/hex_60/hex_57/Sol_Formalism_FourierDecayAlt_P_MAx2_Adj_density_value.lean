-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.density_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:39.934915+00:00
-- url     : https://prove2.me/submissions/ecfc5a8e-cb78-427a-a21c-72157f00b56e

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_51.hex_7d.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_evq_apply
import Theorems.hex_51.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inv_val
import Theorems.hex_3e.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_coordE_vc
import Theorems.hex_4b.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_coordE_vcb
import Theorems.hex_27.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_coordE_vc_ne
import Theorems.hex_81.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_coordE_vcb_ne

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
theorem _root_.solution (q : Qp r TT) : ((d0Q : SmQ r TT) : Qp r TT → ℂ) q = ((dR q.1 : ℝ) : ℂ) := by
  rw [← evq_apply, d0Q, map_prod]
  unfold dR
  push_cast
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_mul, evq_apply, evq_apply, inv_val _ (fun q => coordE_vc_ne l q), inv_val _ (fun q => coordE_vcb_ne l q)]
  show (coordE (M.vc l) q.1)⁻¹ * (coordE (M.vcb l) q.1)⁻¹ = _
  rw [coordE_vc, coordE_vcb, ← mul_inv, Complex.mul_conj]
end Formalism.FourierDecayAlt.P.MAx2.Adj
