-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.isIso_pullbackTransitionMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:36:43.605487+00:00
-- url     : https://prove2.me/submissions/8afd7ee1-592d-478b-a95f-9c178c409c6f

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_31.hex_c0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceTransitions
import Theorems.hex_02.hex_65.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_pullbackTransitionMap_self_eq_id
import Theorems.hex_f7.hex_c1.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_pullbackTransitionMap_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
namespace FunctorialResolution.EmbeddedResolution
namespace SequenceOfBlowups
variable {X : Scheme.{u}}
private theorem isIso_pullbackTransitionMap_add (s : SequenceOfBlowups X) {X' : Scheme.{u}} (φ : X' ⟶ X) (n : ℕ) :
    ∀ (k : ℕ) (h : n ≤ n + k),
      (∀ m, n ≤ m → m < n + k → IsIso (s.pullbackTransitionMap φ (Nat.le_succ m))) →
      IsIso (s.pullbackTransitionMap φ h) := by
  intro k
  induction k with
  | zero =>
      intro h _
      have hid : s.pullbackTransitionMap φ h = 𝟙 (pullback φ (s.projectionToBase n)) := s.pullbackTransitionMap_self_eq_id φ h
      rw [hid]
      infer_instance
  | succ k ih =>
      intro h hstep
      have h1 : IsIso (s.pullbackTransitionMap φ (Nat.le_add_right n k)) :=
        ih (Nat.le_add_right n k) (fun m hm hmk => hstep m hm (by omega))
      have h2 : IsIso (s.pullbackTransitionMap φ (Nat.le_succ (n + k))) :=
        hstep (n + k) (Nat.le_add_right n k) (by omega)
      have key : IsIso (s.pullbackTransitionMap φ (Nat.le_succ (n + k)) ≫
          s.pullbackTransitionMap φ (Nat.le_add_right n k)) := inferInstance
      rw [s.pullbackTransitionMap_trans φ (Nat.le_add_right n k) (Nat.le_succ (n + k))] at key
      exact key
end SequenceOfBlowups
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.SequenceOfBlowups
variable {X : Scheme.{u}}
namespace FunctorialResolution.EmbeddedResolution.SequenceOfBlowups
theorem _root_.solution (s : SequenceOfBlowups X) {X' : Scheme.{u}} (φ : X' ⟶ X) {n n' : ℕ}
    (h : n ≤ n') (hstep : ∀ m, n ≤ m → m < n' → IsIso (s.pullbackTransitionMap φ (Nat.le_succ m))) :
    IsIso (s.pullbackTransitionMap φ h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact isIso_pullbackTransitionMap_add s φ n k h hstep
end FunctorialResolution.EmbeddedResolution.SequenceOfBlowups
