-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RvB.alJ_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:30.847812+00:00
-- url     : https://prove2.me/submissions/1b1ec1cf-f35f-4ad1-b582-fed36ed8f29a

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_08.hex_f5.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_det_arow_colsV
import Theorems.hex_c7.hex_80.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_det_arow_ne
import Theorems.hex_37.hex_11.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_alJ_cell
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm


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
variable {c : Fin r → ℂ} {g : Q.Mx k r}
namespace Formalism.FourierDecayAlt.P.CutMP.RvB
theorem _root_.solution (hc : c ∈ OmX r) (hg : g ∈ Q.Glev k r (Fin.last r)) {z : Fin (2 * r + k + 1) → ℂ}
    (hz : inWb k r z) (J : Fin (r + k) → Fin (2 * r + k + 1)) (hJ : StrictMono J) :
    alJ k r z (Q.wCell k r (Fin.last r) c * g) J =
      ∑ s : Fin (k + 1), (herm (Hpk k r) (g *ᵥ bvec (wI k r s)) z * ((-1) ^ (s : ℕ) * ∏ a, c a)) *
        (if J = colsV k r s then 1 else 0) := by
  rw [alJ_cell hc hg hz]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : J = colsV k r s
  · subst h
    have hd : (Arow c (colsV k r s) s).det = (-1) ^ (s : ℕ) * ∏ a, c a := det_arow_colsV c s.val s.isLt
    rw [hd, if_pos rfl, mul_one]
  · rw [det_arow_ne c J hJ s h, if_neg h, mul_zero, mul_zero]
end Formalism.FourierDecayAlt.P.CutMP.RvB
