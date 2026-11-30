-- Prove2me | solution 1 for FBDDUnreachability.crossCutCertificate_sound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T11:00:27.300049+00:00
-- url     : https://prove2.me/submissions/bff99856-d112-46ff-8ab5-d2afd6a5264d

import Definitions.hex_2e.hex_ce.Def_T69FbddCrossCut

open FBDDUnreachability

/-- A complete-state-graph cross-cut certificate is sound: its root cannot
    reach its target. This is certificate soundness only; it makes no claim
    about certificate size or efficient construction. -/
theorem solution
    {V : Type} (edge : V → V → Prop) (after front back : V → Prop)
    (root target : V)
    (cert : CrossCutCertificate edge after front back root target) :
    ¬ Path edge root target := by
  change ¬ PathTo edge target root
  have backward : ∀ {x : V}, PathTo edge target x → after x → back x := by
    intro x p
    induction p with
    | nil =>
      intro _
      exact cert.targetInBack
    | @cons x y hxy hyz ih =>
      intro hx
      have hy : after y := cert.topologicalCut hxy hx
      exact cert.backClosed (ih hy) hxy hx
  have forward : ∀ {x : V}, PathTo edge target x → front x → ¬ after x → False := by
    intro x p
    induction p with
    | nil =>
      intro _ hbefore
      exact hbefore cert.targetAfterCut
    | @cons x y hxy hyz ih =>
      intro hx hbefore
      by_cases hy : after y
      · exact cert.noFrontToBackCrossing hx hbefore (backward hyz hy) hy hxy
      · exact ih (cert.frontClosed hx hxy hy) hy
  intro p
  exact forward p cert.rootInFront cert.rootBeforeCut

