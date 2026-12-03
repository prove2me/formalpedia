-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.ms_Mf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:53:36.05406+00:00
-- url     : https://prove2.me/submissions/43661801-7a60-4280-97b9-11dbaaeb7efc

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_f2.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_mul
import Theorems.hex_6a.hex_84.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_Km
import Theorems.hex_19.hex_0b.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_iH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ)
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution : MS (fun Z : G.Mat (r + 1) => Mf T T' (Matrix.of Z)) Z0 := by
  unfold Mf
  exact ms_mul (ms_iH T T' Z0 hT hT' hU) (ms_Km T T' Z0 hT hT' hU)
end Formalism.FourierDecayAlt.P.PBI.Sm
