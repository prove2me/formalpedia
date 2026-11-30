-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.TTop_minus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:44:42.223098+00:00
-- url     : https://prove2.me/submissions/f6751c8b-5c51-4c37-8147-4808f634b560

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_a4.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_scal
import Theorems.hex_10.hex_e6.Thm_PI_QnCovHatW_scal
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_3e.hex_11.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_scal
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
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {S : Type} [Fintype S] [DecidableEq S]
variable (QQ : ℂ → Wd.M2 (Op X))
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (l : Wd.Letter ℂ S) (w : List (Wd.Letter ℂ S)) (Y : ℂ) (hl : l.plus = false)
    (i j : Fin 2) (x y : Wd.Ix S) :
    TTop QQ (l :: w) Y i j x y =
      ∑ m, ∑ u, cOp ((Wd.Rht0 l.intersection_update_fsHerm_neg_one (l.pt - Y) : Wd.M2 (Wd.SlopeTestRemainingChoices S ℂ)) i m x u) * TTop QQ w Y m j u y := by
  simp only [TTop, hl, Bool.false_eq_true, if_false, Matrix.mul_apply, Matrix.sum_apply, scal, Matrix.map_apply]
end Formalism.FourierDecayAlt.P.Dx1.LZ
