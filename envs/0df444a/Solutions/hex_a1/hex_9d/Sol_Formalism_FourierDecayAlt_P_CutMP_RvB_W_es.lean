-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RvB.W_es
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:49:36.63014+00:00
-- url     : https://prove2.me/submissions/14c72222-c533-4c81-baf9-6e43d1b94650

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_5a.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_wl_es
import Theorems.hex_bf.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_wc_list
import Theorems.hex_49.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_wc_nodup
import Theorems.hex_70.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_wc_mem
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RvB
theorem _root_.solution (c : Fin r → ℂ) (a : Fin r) :
    Q.wCell k r (Fin.last r) c *ᵥ bvec (esI k r a) = (star (c a))⁻¹ • bvec (eI k r a) := by
  rw [wc_list, wl_es c _ wc_nodup, if_pos (wc_mem a)]
end Formalism.FourierDecayAlt.P.CutMP.RvB
