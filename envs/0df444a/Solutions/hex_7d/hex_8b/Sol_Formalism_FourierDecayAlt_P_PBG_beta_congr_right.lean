-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.beta_congr_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:30:03.816705+00:00
-- url     : https://prove2.me/submissions/c5c9ead7-ec2f-4ea5-9e5e-4e4ff16871a3

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_cd.hex_1f.Thm_Formalism_FourierDecayAlt_P_B7_ae_mem_good_set_or_weight_zero
import Theorems.hex_b0.hex_d6.Thm_Formalism_FourierDecayAlt_P_B7_gq_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_05.hex_31.Thm_Formalism_FourierDecayAlt_P_Qx8_JF_congr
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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) {F H₁ H₂ : B.Mat k r → (Wq →L[ℂ] Wp)}
    (h : ∀ g ∈ B.GV k r, H₁ g = H₂ g) : B.beta Bs F H₁ = B.beta Bs F H₂ := by
  unfold B.beta Formalism.QuantumDeterminants.betaBig
  apply MeasureTheory.integral_congr_ae
  filter_upwards [Formalism.FourierDecayAlt.P.B7.ae_mem_good_set_or_weight_zero Bs] with q hq
  rcases hq with hq | hq
  · have hg := Formalism.FourierDecayAlt.P.B7.gq_mem Bs hq
    have e := Formalism.FourierDecayAlt.P.Qx8.JF_congr Bs (F := H₁) (F' := H₂) (a := 1)
      (fun g hg => by rw [h g hg, one_smul]) hg
    rw [one_smul] at e
    unfold B.gq at e
    rw [e]
  · simp [hq]
end Formalism.FourierDecayAlt.P.PBG
