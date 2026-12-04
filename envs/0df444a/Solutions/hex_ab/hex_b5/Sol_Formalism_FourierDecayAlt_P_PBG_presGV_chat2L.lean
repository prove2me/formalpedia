-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.presGV_chat2L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:20:33.269445+00:00
-- url     : https://prove2.me/submissions/d6f06fe6-5fb5-4c5e-9c1f-04e7fc4b9f44

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_91.hex_27.Thm_Formalism_FourierDecayAlt_P_PBG_presGV_qminorOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {t : ℕ} (pos : Fin t → Fin (2 * ρ + k + 1)) (u : ℂ) (a a' β β' : B.Mat k ρ → Fin t → ℂ) :
    PresGV (Q.chat2L (Q.EH k ρ) pos u a a' β β' : (B.Mat k ρ → V) → (B.Mat k ρ → V)) := by
  intro f f₂ h g hg
  unfold Q.chat2L
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun j' _ => ?_
  split_ifs
  · rw [presGV_qminorOp _ _ u f f₂ h g hg]
  · rfl
end Formalism.FourierDecayAlt.P.PBG
