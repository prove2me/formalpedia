-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:51:44.465052+00:00
-- url     : https://prove2.me/submissions/3daedcc0-9617-47f2-bdf2-8c0852ea5346

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_24.hex_49.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_ofReal
import Theorems.hex_fc.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_div
import Theorems.hex_53.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_det_ne_of_gPoly
import Theorems.hex_29.hex_b9.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_detZ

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
theorem _root_.solution : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => ph (Matrix.of Z)) Z0 := by
  have hdet := det_ne_of_gPoly T T' hT hT' hU
  have hd := cd_detZ T T' Z0 hT hT' hU
  unfold ph
  exact cd_div hd (cd_ofReal (hd.norm ℝ hdet))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdet))
end Formalism.FourierDecayAlt.P.PBI.Sm
