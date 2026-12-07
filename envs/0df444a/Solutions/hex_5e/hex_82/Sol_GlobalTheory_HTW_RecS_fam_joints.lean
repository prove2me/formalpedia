-- Prove2me | solution 1 for GlobalTheory.HTW.RecS.fam_joints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:40.056237+00:00
-- url     : https://prove2.me/submissions/bf3f5cb5-8857-4ed4-8412-3abca488fb6f

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HodgeTateJumpsAtModulesForSign
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertLongOrbitWordConditionsOfLargeScaleStatement
import Definitions.hex_bb.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeWordConditionsOfLargeScaleStatement
import Definitions.hex_4f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamJEpsPos
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_HTW_RecS_famJ_CLw_eq
import Theorems.hex_c1.hex_8c.Thm_GlobalTheory_HTW_RecS_famJ_eps_pos
import Theorems.hex_2c.hex_74.Thm_GlobalTheory_HTW_RecS_famJ_ez_pos
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_T_inertLongOrbitWordConditions_of_large_scale
import Theorems.hex_30.hex_7f.Thm_GlobalTheory_T_inertPrimeWordConditions_of_large_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.RecS
namespace GlobalTheory.HTW.RecS
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps) (C₂ : ℝ), (∀ D : D7, LocalSituation.adm7 D) →
    (∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i) →
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) (HW : HWOf (Fm.D x i).loc),
      LJ.ConclusionJa (Fm.D x i) → RecS.JointB (Fm.L x i) HW C₂ ∧ RecS.JointCD (Fm.L x i) HW := by
  intro eps Fm C₂ h7 hF
  obtain ⟨xB, hB⟩ := GlobalTheory.T.inertLongOrbitWordConditions_of_large_scale eps Fm.ez C₂ (Fm.PK.getD 7 0) (famJ_eps_pos Fm) (famJ_ez_pos Fm)
  obtain ⟨xC, hC⟩ := GlobalTheory.T.inertPrimeWordConditions_of_large_scale eps Fm.ez (Fm.PK.getD 7 0) (famJ_eps_pos Fm) (famJ_ez_pos Fm)
  refine ⟨max xB xC, fun x hx h1 i HW hJ => ⟨?_, ?_⟩⟩
  · refine hB _ _ (Fm.params x h1 i) HW (Fm.L_eps x i) (Fm.L_ez x i) (famJ_CLw_eq Fm x h1 i).le ?_ (h7 _) (hF _) hJ
    rw [Fm.L_x x i h1]
    exact (le_max_left _ _).trans hx
  · refine hC _ _ (Fm.params x h1 i) HW (Fm.L_eps x i) (Fm.L_ez x i) (famJ_CLw_eq Fm x h1 i).le ?_ (h7 _) (hF _) hJ
    rw [Fm.L_x x i h1]
    exact (le_max_right _ _).trans hx
end GlobalTheory.HTW.RecS
