-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.SN.mMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:11:44.062346+00:00
-- url     : https://prove2.me/submissions/a6109f42-bf6a-42d5-97db-cdc805cd4586

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_1d.hex_a1.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_eB_val
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
theorem _root_.solution (k j ρ : ℕ) (hj : j = 0) (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k ρ) :
    U.mMap k j ρ Z γ = castM (by omega : ρ = j + ρ) γ := by
  subst hj
  ext i i'
  obtain ⟨a, rfl⟩ := (U.eB k 0 ρ).surjective i
  obtain ⟨b, rfl⟩ := (U.eB k 0 ρ).surjective i'
  rcases a with ((a | a) | a) <;> rcases b with ((b | b) | b) <;>
    first | exact a.elim0 | exact b.elim0 | skip
  simp only [U.mMap, U.blk3, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, castM]
  congr 1 <;> ext <;> simp [eB_val]
end Formalism.FourierDecayAlt.P.Dx1.SN
