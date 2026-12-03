-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.SN.Rn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:42.728461+00:00
-- url     : https://prove2.me/submissions/54d19b31-e4a5-4cb3-919c-3d8b260f4867

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.SN
noncomputable section
namespace Formalism.FourierDecayAlt.P.Dx1.SN
theorem _root_.solution (k j ρ : ℕ) (hj : j = 0) (x : U.RC k j ρ) : U.Rn k j ρ x = 1 := by
  subst hj
  ext i i'
  obtain ⟨a, rfl⟩ := (U.eB k 0 ρ).surjective i
  obtain ⟨b, rfl⟩ := (U.eB k 0 ρ).surjective i'
  rcases a with ((a | a) | a) <;> rcases b with ((b | b) | b) <;>
    first | exact a.elim0 | exact b.elim0 | skip
  simp [U.Rn, U.blk3, Matrix.reindex_apply, Matrix.one_apply, (U.eB k 0 ρ).injective.eq_iff]
end Formalism.FourierDecayAlt.P.Dx1.SN
