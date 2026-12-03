-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.LZ.residue_matrix_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:27:55.141477+00:00
-- url     : https://prove2.me/submissions/ec0124f4-c90d-4463-b8ba-c62bfd00d707

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_a7.hex_76.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_unit_matrix_first_column
import Theorems.hex_aa.hex_1d.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_residue_matrix_apply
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
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (b : S) {D : ℂ} (hD : D ≠ 1) (m : Fin 2) (u : Wd.Ix S) :
    (Wd.Rh0 b D : Wd.M2 (Wd.SlopeTestRemainingChoices S ℂ)) m 0 u Wd.e1 = if m = 0 ∧ u = Wd.e1 then 1 else 0 := by
  rw [residue_matrix_apply, unit_matrix_first_column]
  by_cases h : m = 0 ∧ u = Wd.e1
  · rw [if_pos h, mul_one]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hD)
  · rw [if_neg h]
    simp
end Formalism.FourierDecayAlt.P.Dx1.LZ
