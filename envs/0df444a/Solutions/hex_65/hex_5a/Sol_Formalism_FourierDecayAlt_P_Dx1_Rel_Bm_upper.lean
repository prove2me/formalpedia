-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.Rel.Bm_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:38:29.179871+00:00
-- url     : https://prove2.me/submissions/8aaae97c-72d9-4b42-a2b1-e120d93af0f7

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_c3.hex_61.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_mulVec_bvec
import Theorems.hex_4b.hex_82.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_fvec_lt
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_39.hex_09.Thm_Formalism_FourierDecayAlt_P_Qx8_mulVec_bvec
import Theorems.hex_0d.hex_45.Thm_Formalism_FourierDecayAlt_Q_EabGlW_mulVec_bvec
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec
import Theorems.hex_35.hex_8d.Thm_PI_QnLevBasicsW_mulVec_bvec
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_0c.hex_39.Thm_QnGlevImageW_mulVec_bvec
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
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ)
    (ρ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hρ : ρ ∈ Nset k r)
    (i a : Fin (r + 1)) (h : a < i) : Bm k r z ρ i a = 0 := by
  have h' : a.val < i.val := h
  obtain ⟨-, hN2, hN3⟩ := hρ
  simp only [Bm, Matrix.of_apply]
  split_ifs with h1 h2
  · have ha : a.val < r := by omega
    rw [fvec_lt z a ha, mulVec_bvec, hN2 ⟨a.val, ha⟩ ⟨i.val, by omega⟩ (by show a.val ≤ i.val; omega)]
    rw [if_neg]
    intro h3
    have h4 := congrArg Fin.val h3
    simp [eI] at h4
    omega
  · exfalso
    omega
  · rfl
end Formalism.FourierDecayAlt.P.Dx1.Rel
