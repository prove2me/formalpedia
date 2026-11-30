-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.z0_TTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:33:36.948932+00:00
-- url     : https://prove2.me/submissions/d68ab1ba-e86a-4eae-a6e3-738a668b19bb

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_a8.hex_0c.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_operator_zero
import Theorems.hex_32.hex_51.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_cOp
import Theorems.hex_07.hex_9e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_mul
import Theorems.hex_ee.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_sum
import Theorems.hex_d4.hex_35.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_nil
import Theorems.hex_6b.hex_75.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_plus
import Theorems.hex_af.hex_05.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_minus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {S : Type} [Fintype S] [DecidableEq S]
variable (QQ : ℂ → Wd.M2 (Op X))
variable {QQ}
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (hQ : ∀ Y a b, Z0 (QQ Y a b)) :
    ∀ (w : List (Wd.Letter ℂ S)) (Y : ℂ) (i j : Fin 2) (x y : Wd.Ix S), Z0 (TTop QQ w Y i j x y)
  | [], Y, i, j, x, y => by
    rw [TTop_nil]; split_ifs
    · exact hQ _ _ _
    · exact zero_operator_zero
  | l :: w, Y, i, j, x, y => by
    cases hl : l.plus
    · rw [TTop_minus QQ l w Y hl]
      exact z0_sum _ _ fun m _ => z0_sum _ _ fun u _ => z0_mul (z0_cOp _) (solution hQ w Y _ _ _ _)
    · rw [TTop_plus QQ l w Y hl]
      exact z0_sum _ _ fun m _ => z0_sum _ _ fun u _ => z0_mul (solution hQ w Y _ _ _ _) (z0_cOp _)
end Formalism.FourierDecayAlt.P.Dx1.LZ
