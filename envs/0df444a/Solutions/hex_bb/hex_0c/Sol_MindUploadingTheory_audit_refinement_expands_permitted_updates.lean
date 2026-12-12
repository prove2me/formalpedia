-- Prove2me | solution 1 for MindUploadingTheory.audit_refinement_expands_permitted_updates
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:14:14.714071+00:00
-- url     : https://prove2.me/submissions/7c40e61e-7666-4d02-b484-a622aab8d9ba

import Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates

open MindUploadingTheory

theorem solution
    {B V A O O' : Type}
    (G : (B × V) → A → B × V)
    (coarse : (B × V) → A → O) (fine : (B × V) → A → O')
    (forget : O' → O) (hobs : ∀ state action,
      coarse state action = forget (fine state action))
    (K : Set V) (state : B × V) (action : A) :
    coarse state action ∈ mutSafeAudit G coarse K →
      fine state action ∈ mutSafeAudit G fine K := by
  intro hcoarse other act hstate hfine
  apply hcoarse other act hstate
  rw [hobs, hobs, hfine]
