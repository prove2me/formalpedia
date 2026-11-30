-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurves_hyps_e15dd6bc43ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:18:30.063134+00:00
-- url     : https://prove2.me/submissions/ad6df08b-1072-44a7-bf6c-410ed899583f

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BaseComap
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_cd.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiProjPrime_bot_dfd17cf75014
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelCurves
theorem _root_.solution (F : Type) [Field F] :
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1) () ∧
      NumbersDVR.IsMultiProjPrime (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1)) ∧
      relDim (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1)) = ((1 : ℕ) : WithBot (WithTop ℤ)) ∧
      baseComap F () (Equiv.refl (Fin (1 + 1))) (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1)) = ⊥ := by
  refine ⟨IndefiniteRowSideFullHecke.Kleiman2.isModelWithBase_pnPt F 1, ?_, IndefiniteRowSideFullHecke.Kleiman2.relDim_pnPt F 1, ?_⟩
  · rw [IndefiniteRowSideFullHecke.Kleiman2.mIdealOver_pnPt]
    exact NumbersDVR.isMultiProjPrime_bot
  · rw [IndefiniteRowSideFullHecke.Kleiman2.mIdealOver_pnPt, baseComap]
    refine Ideal.comap_bot_of_injective _ (rename_injective _ ?_)
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ h
    simpa using h
end ModelCurves
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
