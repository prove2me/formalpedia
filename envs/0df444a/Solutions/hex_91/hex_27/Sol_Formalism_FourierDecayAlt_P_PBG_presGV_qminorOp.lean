-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.presGV_qminorOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:01:08.561284+00:00
-- url     : https://prove2.me/submissions/697ac770-3770-4af4-bfe2-b8fa656b5f1d

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_ed.hex_38.Thm_Formalism_FourierDecayAlt_P_PBG_presGV_foldr
import Theorems.hex_37.hex_ab.Thm_Formalism_FourierDecayAlt_P_JFxB_EH_congr
import Theorems.hex_b3.hex_d6.Thm_Formalism_FourierDecayAlt_P_JFxB_top_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {t : ℕ} (p q : Fin t → Fin (2 * ρ + k + 1)) (u : ℂ) :
    PresGV (qminorOp (Q.EH k ρ) p q u : (B.Mat k ρ → V) → (B.Mat k ρ → V)) := by
  intro f f₂ h g hg
  unfold qminorOp
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine presGV_foldr _ ?_ f f₂ h g hg
  intro T hT
  rw [List.mem_ofFn] at hT
  obtain ⟨i, rfl⟩ := hT
  exact fun f f₂ h g hg => JFxB.top_congr (Q.EH k ρ) (fun c d f f₂ h => JFxB.EH_congr c d f f₂ h) _ _ _ h g hg
end Formalism.FourierDecayAlt.P.PBG
