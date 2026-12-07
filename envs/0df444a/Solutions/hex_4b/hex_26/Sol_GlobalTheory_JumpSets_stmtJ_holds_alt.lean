-- Prove2me | solution 1 for GlobalTheory.JumpSets.stmtJ_holds_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:58:54.50593+00:00
-- url     : https://prove2.me/submissions/b7c84658-88f9-4c25-8cd9-c68352155572

import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DeRhamFamilyAway
import Definitions.hex_82.hex_39.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JumpLemmaAOfAdmissible
import Definitions.hex_05.hex_58.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_StmtJHolds
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_71.hex_99.Thm_GlobalTheory_JumpSets_jFacts_of
import Theorems.hex_9f.hex_b9.Thm_GlobalTheory_JumpSets_jumpLemma_a_of_admissible_alt_alt
import Theorems.hex_bd.hex_da.Thm_GlobalTheory_JumpSets_jumpSetBound_of_realPlaceFacts
import Theorems.hex_7d.hex_10.Thm_GlobalTheory_JumpSets_jumpSetCloud_of_realPlaceFacts
import Theorems.hex_6e.hex_65.Thm_GlobalTheory_JumpSets_jumpSetDistinct_of_realPlaceFacts
import Theorems.hex_f0.hex_f5.Thm_GlobalTheory_JumpSets_jumpSetEta_of_realPlaceFacts
import Theorems.hex_04.hex_a0.Thm_GlobalTheory_JumpSets_jumpSetFinal_of_realPlaceFacts
import Theorems.hex_7d.hex_ed.Thm_GlobalTheory_JumpSets_jumpSetGap_of_realPlaceFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
namespace GlobalTheory.JumpSets
theorem _root_.solution (D : D7) : _root_.Formalism.MainNotions.AdmissibleParameterJ.JumpClosed D := by
  intro L hA
  obtain ⟨hG2, hCr, hG2g, hDi, hRd, hP⟩ := hA
  have hF : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ ρ, JFacts L j ρ := fun j h1 h2 ρ => jFacts_of hP j h1 h2 ρ
  have hpar : L.etaSz + D.R.t + L.Sc ≤ L.sc.b := by
    have := L.Sc_pos; have := L.etaSz_pos
    have : (0 : ℝ) ≤ D.R.t := by positivity
    linarith [hP.1, hP.2.1]
  exact ⟨_root_.GlobalTheory.JumpSets.jumpLemma_a_of_admissible_alt_alt hP hG2 hCr hG2g hDi hRd, jumpSetBound_of_realPlaceFacts hF, jumpSetCloud_of_realPlaceFacts hF, jumpSetDistinct_of_realPlaceFacts hF,
    jumpSetEta_of_realPlaceFacts hF hpar D.R.t_odd.pos L.Sc_pos L.etaSz_pos, jumpSetFinal_of_realPlaceFacts hF, jumpSetGap_of_realPlaceFacts hF⟩
end GlobalTheory.JumpSets
