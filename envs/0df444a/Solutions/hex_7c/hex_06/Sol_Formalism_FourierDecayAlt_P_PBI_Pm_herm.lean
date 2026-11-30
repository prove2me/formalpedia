-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Pm_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:16:07.812962+00:00
-- url     : https://prove2.me/submissions/b830f46f-9ef9-49d3-bf91-2f02b35be4fd

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Theorems.hex_62.hex_99.Thm_Formalism_FourierDecayAlt_P_PBI_Qm_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution : (Pm Zm)ᴴ = Pm Zm := by
  rw [Pm, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Qm_herm]
end Formalism.FourierDecayAlt.P.PBI
