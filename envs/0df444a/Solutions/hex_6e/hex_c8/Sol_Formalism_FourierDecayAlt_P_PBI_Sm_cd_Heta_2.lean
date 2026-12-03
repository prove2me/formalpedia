-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_Heta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:03:09.627286+00:00
-- url     : https://prove2.me/submissions/d920ed58-78b4-490e-8e54-1266a2f6ea63

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_2c.hex_c1.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_conj
import Theorems.hex_08.hex_a6.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_al
import Theorems.hex_b7.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_be
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add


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
theorem _root_.solution (b c : Fin (r + 1)) :
    ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => Heta T T' (Matrix.of Z) b c) Z0 := by
  unfold Heta
  exact ((contDiffAt_const.mul (cd_al T T' Z0 hT hT' hU b)).mul (cd_conj (cd_al T T' Z0 hT hT' hU c))).add
    ((cd_be T T' Z0 hT hT' hU b).mul (cd_conj (cd_be T T' Z0 hT hT' hU c)))
end Formalism.FourierDecayAlt.P.PBI.Sm
