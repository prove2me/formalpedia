-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapInv.post_qm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:11:50.036417+00:00
-- url     : https://prove2.me/submissions/0510df50-f515-4d20-a3a3-42116ed7bdc0

import Definitions.hex_2b.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAGrp
import Definitions.hex_0c.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
import Theorems.hex_4c.hex_6e.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_one
import Theorems.hex_da.hex_3b.Thm_Formalism_FourierDecayAlt_P_JFxB_EH_ck
import Theorems.hex_37.hex_ab.Thm_Formalism_FourierDecayAlt_P_JFxB_EH_congr
import Theorems.hex_84.hex_84.Thm_Formalism_FourierDecayAlt_P_JFxB_EH_trn
import Theorems.hex_f9.hex_28.Thm_Formalism_FourierDecayAlt_P_JFxB_EHc_one
import Theorems.hex_d3.hex_b9.Thm_Formalism_FourierDecayAlt_P_JFxB_qminor_trn
import Theorems.hex_7c.hex_3d.Thm_Formalism_FourierDecayAlt_P_JFxB_trn_one_one
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapInv
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JFxB Formalism.FourierDecayAlt.P.JFxE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutMP.CapInv
theorem _root_.solution (L : E →L[ℂ] E) (F : Mat k r → E) {t : ℕ} (hF : CkOn ((t : ℕ) : ℕ∞) (GV k r) F)
    (a b : Fin t → Fin (2 * r + k + 1)) (u : ℂ) {g : Mat k r} (hg : g ∈ GV k r) :
    qminorOp (EabH (Hpk k r)) a b u (fun x => L (F x)) g = L (qminorOp (EabH (Hpk k r)) a b u F g) := by
  have h1 := qminor_trn (k := k) (r := r) L gv_one gv_one (Q.EH k r) (Q.EH k r)
    (fun c d f hf => by
      intro g hg
      rw [EH_trn L gv_one gv_one c d f hf g hg, EHc_one])
    (fun c d f f₂ h => EH_congr c d f f₂ h) (fun c d m f hf => EH_ck c d m f hf) a b u F hF g hg
  rw [trn_one_one, trn_one_one] at h1
  exact h1
end Formalism.FourierDecayAlt.P.CutMP.CapInv
