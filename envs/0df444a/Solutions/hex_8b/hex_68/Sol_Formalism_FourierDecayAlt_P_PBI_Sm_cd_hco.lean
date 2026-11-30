-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_hco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:01:07.207461+00:00
-- url     : https://prove2.me/submissions/342eb110-3b9b-461f-ac26-6b5303aca421

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_2c.hex_c1.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_conj
import Theorems.hex_9e.hex_bf.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_contDiffAt_first_coordinate
import Theorems.hex_50.hex_03.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_contDiffAt_second_coordinate
import Theorems.hex_21.hex_25.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_contDiffAt_third_coordinate
import Theorems.hex_72.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_contDiffAt_fourth_coordinate
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum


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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution (T' : ℝ) {c d : E → Co r} (hc : ContDiffAt ℝ ∞' c x) (hd : ContDiffAt ℝ ∞' d x) :
    ContDiffAt ℝ ∞' (fun y => hco T' (c y) (d y)) x := by
  unfold hco
  exact (((ContDiffAt.sum fun a _ => (contDiffAt_first_coordinate hc a).mul (cd_conj (contDiffAt_second_coordinate hd a))).add
    (ContDiffAt.sum fun a _ => (contDiffAt_second_coordinate hc a).mul (cd_conj (contDiffAt_first_coordinate hd a)))).sub
    ((contDiffAt_const.mul (contDiffAt_third_coordinate hc)).mul (cd_conj (contDiffAt_third_coordinate hd)))).add
    ((contDiffAt_fourth_coordinate hc).mul (cd_conj (contDiffAt_fourth_coordinate hd)))
end Formalism.FourierDecayAlt.P.PBI.Sm
