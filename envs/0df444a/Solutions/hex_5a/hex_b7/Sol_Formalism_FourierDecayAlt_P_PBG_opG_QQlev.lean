-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.opG_QQlev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:43:43.204386+00:00
-- url     : https://prove2.me/submissions/3af313b5-a668-4337-946c-83039e5f91cd

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_f2.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBG_presGV_tL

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
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (T : D.LevTower k r Wp Wq) (s : ℂ) (j : Fin (r + 1)) (Y : ℂ) (p q : Fin 2) :
    OpG (D.QQlev T s j Y p q) := by
  intro f f₂ h g hg
  show (s • Q.tL k (r - j) (T.bs j).z (T.bs j).z' 0 Y p q f) g = (s • Q.tL k (r - j) (T.bs j).z (T.bs j).z' 0 Y p q f₂) g
  rw [Pi.smul_apply, Pi.smul_apply, presGV_tL _ _ _ _ p q f f₂ h g hg]
end Formalism.FourierDecayAlt.P.PBG
