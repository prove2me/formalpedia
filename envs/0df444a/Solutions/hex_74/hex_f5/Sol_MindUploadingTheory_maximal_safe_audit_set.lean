-- Prove2me | solution 1 for MindUploadingTheory.maximal_safe_audit_set
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:11:24.565619+00:00
-- url     : https://prove2.me/submissions/fbb59926-d8da-4496-9b9b-49775611d8d2

import Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates

open MindUploadingTheory

theorem solution {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (K : Set V) (permit : Set O) :
    MUTUpdateSafe G observe K permit ↔ permit ⊆ mutSafeAudit G observe K := by
  constructor
  · intro h o ho state action hstate hobs
    apply h state action hstate
    rw [hobs]
    exact ho
  · intro h state action hstate ho
    exact h ho state action hstate rfl
