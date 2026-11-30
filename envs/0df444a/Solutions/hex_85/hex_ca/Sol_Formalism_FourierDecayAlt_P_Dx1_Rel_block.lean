-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.Rel.block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:15:38.184767+00:00
-- url     : https://prove2.me/submissions/fd0db593-0495-479c-887c-5a794ceabc1d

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
theorem _root_.solution : ∀ (p : C.LPt) (a : ℕ), a + 1 < ptSize p →
    (ptPartner p (a + 1) + 1 = ptPartner p a ∧ ptScal p (a + 1) = ptScal p a) ∨
      ptPartner p a < ptPartner p (a + 1)
  | [], a, h => by simp [ptSize] at h
  | (s, t) :: rest, a, h => by
    rw [ptSize_cons] at h
    by_cases ha : a + 1 < s
    · left
      simp only [ptPartner, ptScal, ha, show a < s by omega, if_true, and_true]
      omega
    · by_cases ha' : a < s
      · right
        simp only [ptPartner, ha', ha, if_true, if_false]
        omega
      · have ih := solution rest (a - s) (by omega)
        simp only [ptPartner, ptScal, ha, ha', if_false]
        rw [show a + 1 - s = a - s + 1 by omega]
        rcases ih with ⟨h1, h2⟩ | h1
        · left; exact ⟨by omega, h2⟩
        · right; omega
end Formalism.FourierDecayAlt.P.Dx1.Rel
