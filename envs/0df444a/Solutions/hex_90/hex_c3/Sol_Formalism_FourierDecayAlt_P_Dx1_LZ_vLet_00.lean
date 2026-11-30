-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.vLet_00
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:57:32.864885+00:00
-- url     : https://prove2.me/submissions/f1f2c523-a213-4647-bf0e-5491c3dff7b6

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_71.hex_11.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_aaop_zero
import Theorems.hex_35.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_aavop_zero
import Theorems.hex_04.hex_cc.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_dmin_zero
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
open Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (hj : 0 ≤ r) (l : C.Letter) (f : B.Mat k r → E) :
    vLet k r z z' 0 hj l 0 f = f := by
  funext g
  unfold vLet
  rw [if_neg (by simp)]
  split_ifs
  · rw [dmin_zero, inv_one, one_smul, aaop_zero _ _ _ _ (by simp)]
  · rw [dmin_zero, map_one, inv_one, one_smul, aavop_zero _ _ _ _ (by simp)]
end Formalism.FourierDecayAlt.P.Dx1.LZ
