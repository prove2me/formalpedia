-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gp_capLft_post
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:02.141531+00:00
-- url     : https://prove2.me/submissions/39372347-87b5-45c5-8fc0-3978d7210716

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_9c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupEquationsPostHolds
import Theorems.hex_ec.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_LZ
import Theorems.hex_b2.hex_a9.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_qmFrev
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {m : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution (ℓ : E →L[ℂ] ℂ) (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (w : ℂ) (f : B.Mat k r → E)
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) :
    (fun g => ℓ (Q.capLft k r Bs w f g)) = Q.capLft k r Bs w (fun g => ℓ (f g)) := by
  unfold Q.capLft
  exact gp_qmFrev ℓ (fun a b => Q.LZ (Hpk k r) (Q.unitB (Hpk k r) Bs a b))
    (fun a b => Q.LZ (Hpk k r) (Q.unitB (Hpk k r) Bs a b))
    (fun a b j f hf => gp_LZ ℓ (Hpk k r) (Q.unitB (Hpk k r) Bs a b) j f hf) id id w f hf
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
