-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_xco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:57:23.675735+00:00
-- url     : https://prove2.me/submissions/dc89557d-72f0-4629-8417-0dad290e48bf

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_4d.hex_91.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_of
import Theorems.hex_08.hex_a6.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_al
import Theorems.hex_b7.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_be
import Theorems.hex_75.hex_1c.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_Mf
import Theorems.hex_e1.hex_46.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_co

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
variable {r : ℕ} (T T' : ℝ) (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T')
  (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution (b : Fin (r + 1)) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => xco T T' (Matrix.of Z) b) Z0 := by
  refine cd_co (fun a => ?_) (fun a => ?_) ?_ ?_
  · exact ms_Mf T T' Z0 hT hT' hU a.castSucc b
  · exact ms_of Z0 a.castSucc b
  · exact cd_al T T' Z0 hT hT' hU b
  · exact cd_be T T' Z0 hT hT' hU b
end Formalism.FourierDecayAlt.P.PBI.Sm
