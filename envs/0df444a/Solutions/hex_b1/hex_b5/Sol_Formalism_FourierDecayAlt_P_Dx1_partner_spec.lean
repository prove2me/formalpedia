-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.partner_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:59:51.025156+00:00
-- url     : https://prove2.me/submissions/f18edb61-b50b-446a-8c3f-7fecd82ccc6d

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_49.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx1_ptSize_cons
import Theorems.hex_47.hex_ab.Thm_Formalism_FourierDecayAlt_P_Dx1_pp_lt
import Theorems.hex_53.hex_1f.Thm_Formalism_FourierDecayAlt_P_Dx1_pp_ge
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution : ∀ (p : C.LPt) (a : ℕ), a < ptSize p →
    ptPartner p a < ptSize p ∧ ptPartner p (ptPartner p a) = a := by
  intro p
  induction p with
  | nil =>
    intro a ha
    simp [ptSize] at ha
  | cons b rest ih =>
    obtain ⟨s, t⟩ := b
    intro a ha
    rw [ptSize_cons] at ha
    by_cases h : a < s
    · rw [pp_lt h, ptSize_cons]
      refine ⟨by omega, ?_⟩
      rw [pp_lt (by omega)]
      omega
    · rw [pp_ge h, ptSize_cons]
      obtain ⟨h1, h2⟩ := ih (a - s) (by omega)
      refine ⟨by omega, ?_⟩
      rw [pp_ge (by omega), Nat.add_sub_cancel_left, h2]
      omega
end Formalism.FourierDecayAlt.P.Dx1
