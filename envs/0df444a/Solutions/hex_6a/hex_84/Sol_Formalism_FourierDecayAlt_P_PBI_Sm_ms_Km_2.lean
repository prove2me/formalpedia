-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.ms_Km
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:23:47.371648+00:00
-- url     : https://prove2.me/submissions/083231fd-a562-462c-93cf-9a95ad2be585

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_93.hex_18.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_add
import Theorems.hex_f3.hex_97.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_smul
import Theorems.hex_f2.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_mul
import Theorems.hex_93.hex_73.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_Rm
import Theorems.hex_f8.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_Qm
import Theorems.hex_e9.hex_2a.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_Pm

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
theorem _root_.solution : MS (fun Z : G.Mat (r + 1) => Km T T' (Matrix.of Z)) Z0 := by
  have hP := ms_Pm T T' Z0 hT hT' hU
  have hR := ms_Rm T T' Z0 hT hT' hU
  have hQ := ms_Qm T T' Z0 hT hT' hU
  unfold Km
  exact ms_add (ms_smul contDiffAt_const (ms_mul (ms_mul hP hR) hP)) (ms_mul (ms_mul hP hR) hQ)
end Formalism.FourierDecayAlt.P.PBI.Sm
