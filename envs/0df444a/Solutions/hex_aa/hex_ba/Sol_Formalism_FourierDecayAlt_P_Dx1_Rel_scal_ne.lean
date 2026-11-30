-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.Rel.scal_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:13:05.492213+00:00
-- url     : https://prove2.me/submissions/51bab7c9-3480-412e-a719-26b171fb462f

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_49.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx1_ptSize_cons
import Theorems.hex_43.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_ptSize_cons
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
theorem _root_.solution : ∀ (p : C.LPt), (∀ b ∈ p, 1 ≤ b.1 ∧ b.2 ≠ 0) → ∀ a, a < ptSize p → ptScal p a ≠ 0
  | [], _, a, h => by simp [ptSize] at h
  | (s, t) :: rest, hb, a, h => by
    rw [ptSize_cons] at h
    by_cases ha : a < s
    · simp only [ptScal, ha, if_true]; exact (hb (s, t) (by simp)).2
    · simp only [ptScal, ha, if_false]
      exact solution rest (fun b hb' => hb b (by simp [hb'])) (a - s) (by omega)
end Formalism.FourierDecayAlt.P.Dx1.Rel
