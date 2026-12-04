-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.lv_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:28:37.538453+00:00
-- url     : https://prove2.me/submissions/26913ff7-1c39-4ea4-ac46-453fe478de51

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Theorems.hex_20.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_zeta_mem_self_adjoint
import Theorems.hex_38.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_zb
import Theorems.hex_9b.hex_81.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_gg
import Theorems.hex_fd.hex_54.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_ggi
import Theorems.hex_24.hex_00.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_nab
import Theorems.hex_2f.hex_33.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_nabs
import Theorems.hex_43.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_Dr
import Theorems.hex_30.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_Drb
import Theorems.hex_ce.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_Tprod
import Theorems.hex_8b.hex_74.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_Tvprod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
variable (P : M.Par)
variable {P}
variable (hτ : 0 ≤ P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hτ hL
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution {X : A P (DQ P)} (hX : X ∈ hatSet P L) : X ∈ MSa P := by
  have hl0 : ∀ Y, L.l0 Y ∈ MSa P := fun Y => by
    unfold LevelData.l0
    exact sub_mem (neg_mem (lv_nab hτ hL)) (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (lv_zb hτ hL) (lv_ggi hτ hL)))
  have hm0 : ∀ Y, L.m0 Y ∈ MSa P := fun Y => by
    unfold LevelData.m0
    exact sub_mem (neg_mem (lv_nabs hτ hL)) (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (zeta_mem_self_adjoint hτ hL) (lv_ggi hτ hL)))
  rcases hX with ((⟨Y, rfl⟩ | ⟨Y, rfl⟩) | ⟨Y, rfl⟩) | ⟨Y, rfl⟩
  · exact mul_mem (lv_Dr hτ hL) (lv_Tprod hτ hL Y 0 0)
  · exact mul_mem (mul_mem (lv_Drb hτ hL) (lv_gg hτ hL))
      (add_mem (mul_mem (hl0 Y) (lv_Tprod hτ hL Y 0 0)) (lv_Tprod hτ hL Y 1 0))
  · exact mul_mem (lv_Drb hτ hL) (lv_Tvprod hτ hL Y 0 0)
  · exact mul_mem (mul_mem (lv_Dr hτ hL) (lv_gg hτ hL))
      (add_mem (mul_mem (hm0 Y) (lv_Tvprod hτ hL Y 0 0)) (lv_Tvprod hτ hL Y 1 0))
end Formalism.FourierDecayAlt.P.CutMP.JA
