-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.matrix_good_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:54:07.110672+00:00
-- url     : https://prove2.me/submissions/4f774c31-c275-46f2-81ee-62f4abcf7663

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_32.hex_21.Thm_Formalism_FourierDecayAlt_P_PBG_opG_zero
import Theorems.hex_a1.hex_59.Thm_Formalism_FourierDecayAlt_P_PBG_opG_one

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
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution : SlopeTestChoicesGrowth (1 : Wd.SlopeTestRemainingChoices S (D.Op (B.Mat k ρ → V))) := by
  intro a b
  rw [Matrix.one_apply]
  split_ifs
  · exact opG_one
  · exact opG_zero
end Formalism.FourierDecayAlt.P.PBG
