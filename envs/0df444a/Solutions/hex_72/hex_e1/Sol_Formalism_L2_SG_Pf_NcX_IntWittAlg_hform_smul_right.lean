-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.IntWittAlg.hform_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:20:54.546156+00:00
-- url     : https://prove2.me/submissions/236bffa5-62cb-478a-b403-28314e36b874

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
import Theorems.hex_cb.hex_c6.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_eq_dot
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (s : S →+* S) {n : ℕ} (J : Matrix (Fin n) (Fin n) S)
namespace Formalism.L2.SG.Pf.NcX.IntWittAlg
theorem _root_.solution (a : S) (x y : Fin n → S) :
    hform s J x (a • y) = a * hform s J x y := by
  rw [hform_eq_dot, hform_eq_dot, mulVec_smul, dotProduct_smul, smul_eq_mul]
end Formalism.L2.SG.Pf.NcX.IntWittAlg
