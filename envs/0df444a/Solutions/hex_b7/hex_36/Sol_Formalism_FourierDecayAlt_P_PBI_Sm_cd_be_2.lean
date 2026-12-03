-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:51:05.132374+00:00
-- url     : https://prove2.me/submissions/a7c62e6d-1bb9-4d28-894c-3b3bb3be05dc

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_2c.hex_c1.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_conj
import Theorems.hex_24.hex_49.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_ofReal
import Theorems.hex_fc.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_div
import Theorems.hex_53.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_det_ne_of_gPoly
import Theorems.hex_2a.hex_8a.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_nk_pos_of_det
import Theorems.hex_70.hex_5e.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_kap
import Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_nk
import Theorems.hex_7a.hex_47.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_ph
import Theorems.hex_2e.hex_c4.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_sGT
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul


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
theorem _root_.solution (b : Fin (r + 1)) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => be T T' (Matrix.of Z) b) Z0 := by
  have hnk : ((nk (Matrix.of Z0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (nk_pos_of_det (det_ne_of_gPoly T T' hT hT' hU)).ne'
  unfold be
  exact ((cd_div (cd_conj (cd_kap T T' Z0 hT hT' hU b)) (cd_ofReal (cd_nk T T' Z0 hT hT' hU)) hnk).mul
    (cd_ofReal (cd_sGT T T' Z0 hT hT' hU))).mul (cd_ph T T' Z0 hT hT' hU)
end Formalism.FourierDecayAlt.P.PBI.Sm
