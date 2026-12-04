-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.beta_congrGV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:21:18.362717+00:00
-- url     : https://prove2.me/submissions/5fdedd6e-731b-4fcb-8b25-28ebf237fbea

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_7d.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBG_beta_congr_right
import Theorems.hex_e3.hex_de.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_beta_congr_left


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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) {F₁ F₂ H₁ H₂ : B.Mat k r → (Wq →L[ℂ] Wp)}
    (hF : ∀ g ∈ B.GV k r, F₁ g = F₂ g) (hH : ∀ g ∈ B.GV k r, H₁ g = H₂ g) :
    B.beta Bs F₁ H₁ = B.beta Bs F₂ H₂ := by
  rw [Formalism.FourierDecayAlt.P.Dx1.LZ.beta_congr_left Bs hF, beta_congr_right Bs hH]
end Formalism.FourierDecayAlt.P.PBG
