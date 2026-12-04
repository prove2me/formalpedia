-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.matrix_good_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:16:33.273387+00:00
-- url     : https://prove2.me/submissions/c9216260-5142-4f55-bf3c-9f0a0bf5f1fa

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_7b.hex_d2.Thm_Formalism_FourierDecayAlt_P_PBG_matrix_good_mul
import Theorems.hex_30.hex_37.Thm_Formalism_FourierDecayAlt_P_PBG_matrix_good_sum
import Theorems.hex_ed.hex_1e.Thm_Formalism_FourierDecayAlt_P_PBG_matrix_good_scalar_map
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
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (a : S) {M : Wd.M2 (Wd.SlopeTestRemainingChoices S (D.Op (B.Mat k ρ → V)))} (hM : EntrywiseGood M) : SlopeTestChoicesGrowth (D.insOp a M) := by
  simp only [D.insOp]
  exact matrix_good_sum _ _ fun i _ => matrix_good_sum _ _ fun j _ => matrix_good_mul (matrix_good_scalar_map _) (hM i j)
end Formalism.FourierDecayAlt.P.PBG
