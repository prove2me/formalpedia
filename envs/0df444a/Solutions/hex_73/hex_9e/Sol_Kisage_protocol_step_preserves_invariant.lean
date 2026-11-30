-- Prove2me | solution 1 for Kisage.protocol_step_preserves_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:49:11.225841+00:00
-- url     : https://prove2.me/submissions/4e27bda7-9ab3-4eb3-bf87-24816efaadfd

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
import Theorems.hex_1d.hex_0e.Thm_Kisage_recovery_authorized_shape
section
namespace Kisage
private theorem intent_provenance (ex : EnvExecution) (w : Option ActorID)
    (h : EntryProvenance w ex.beforeOwner) : EntryProvenance w (some ex.intentEntry) := by
  cases ex <;> simp_all [EntryProvenance, EnvExecution.beforeOwner, EnvExecution.intentEntry]
  all_goals intro p v hp
  all_goals cases hp
  all_goals simp_all
private theorem apply_provenance (ex : EnvExecution) (w : Option ActorID)
    (h : EntryProvenance w (some ex.intentEntry)) :
    EntryProvenance (if ex.isCreate then some ex.actor else w) (some ex.intentEntry) := by
  cases ex <;> simp_all [EntryProvenance, EnvExecution.intentEntry, EnvExecution.isCreate, EnvExecution.actor]
private theorem commit_provenance (ex : EnvExecution) (w : Option ActorID)
    (h : EntryProvenance w (some ex.intentEntry))
    (hCreate : ex.isCreate = true → w = some ex.actor) :
    EntryProvenance w ex.afterOwner := by
  cases ex <;> simp_all [EntryProvenance, EnvExecution.intentEntry,
    EnvExecution.afterOwner, EnvExecution.isCreate, EnvExecution.actor]
private theorem recovery_provenance (actor : ActorID) (owner : Option OwnerEntry)
    (obs : Observed) (anc : AncestorStatus) (granted : PermSet) (w : Option ActorID)
    (h : EntryProvenance w owner)
    (hAuth : (pureRecoverPath actor owner obs anc granted).authorized = true) :
    EntryProvenance w (pureRecoverPath actor owner obs anc granted).virtualOwner := by
  intro e' he'
  obtain ⟨hm, hp, hprev⟩ := recovery_authorized_shape actor owner obs anc granted hAuth e' he'
  refine ⟨?_, ?_⟩
  · intro hc
    obtain ⟨e, p, v, he, hMgr, hPend, hPrev⟩ := hprev hc
    exact ((h e he).2 p v hPend hPrev).trans (by rw [hMgr, hm])
  · intro p v hePend _
    rw [hp] at hePend
    contradiction
end Kisage
end

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s s' : ProtocolState} {lbl : StepLabel}
    (hInv : ProtocolInvariant s) (hStep : Step s lbl s') : ProtocolInvariant s' := by
  obtain ⟨hProv, hExclusive, hActiveInv, hAppliedInv, hCreateInv, hValidatedInv,
    hStabilizedInv, hGateInv, hForeignInv⟩ := hInv
  cases hStep with
  | observe => exact ⟨hProv, hExclusive, hActiveInv, hAppliedInv, hCreateInv,
      hValidatedInv, hStabilizedInv, hGateInv, hForeignInv⟩
  | plan inp others mode unresolved quarantined hIdle hOwner hObs hAnc hForeign =>
    constructor <;> simp_all
  | intent ex inp hIdle hPlanned hGate hMember hActor hPlan hOwner hInputOwner hObs hInputObs hForeign =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hStabilizedInv, ?_, hForeignInv⟩
    · exact intent_provenance ex _ (hOwner ▸ hProv)
    · simp [hForeign]
    · simp
    · simp
    · simp
    · simp
    · simp [hGate]
  | providerApply ex hActive hNotApplied hIntent hExpected hGate =>
    refine ⟨?_, hExclusive, hActiveInv, ?_, ?_, ?_, ?_, hGateInv, hForeignInv⟩
    · exact hIntent ▸ apply_provenance ex _ (hIntent ▸ hProv)
    · simp [hActive]
    · intro other hOther _ hIsCreate
      have hEq : other = ex := Option.some.inj (hOther.symm.trans hActive)
      subst other
      simp [hIsCreate]
    · simp
    · simp
  | validate ex hActive hApplied hResult =>
    refine ⟨hProv, hExclusive, hActiveInv, hAppliedInv, hCreateInv, ?_, hStabilizedInv, hGateInv, hForeignInv⟩
    intro _
    exact ⟨hApplied, ex, hActive, hResult⟩
  | stabilize =>
    exact ⟨hProv, hExclusive, hActiveInv, hAppliedInv, hCreateInv, hValidatedInv,
      fun _ => rfl, hGateInv, hForeignInv⟩
  | commit ex hActive hValidated hApplied hResult hStab hGate =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hStabilizedInv, ?_, hForeignInv⟩
    · exact commit_provenance ex _ ((hActiveInv ex hActive) ▸ hProv)
        (hCreateInv ex hActive hApplied)
    · intro hReserved
      have hNone := hExclusive hReserved
      have hSome := hActiveInv ex hActive
      rw [hNone] at hSome
      contradiction
    all_goals simp
  | commitIndeterminate => exact ⟨hProv, hExclusive, hActiveInv, hAppliedInv, hCreateInv,
      hValidatedInv, hStabilizedInv, hGateInv, hForeignInv⟩
  | crash powerLoss =>
    constructor <;> simp_all
    cases powerLoss <;> simp_all
  | recover actor anc granted hIdle hAnc hAuth hStab =>
    refine ⟨recovery_provenance actor _ _ anc granted _ hProv hAuth, ?_, ?_, ?_, ?_, ?_, hStabilizedInv, ?_, hForeignInv⟩
    · intro hReserved
      have hNone := hExclusive hReserved
      simp [hNone, pureRecoverPath] at hAuth
    all_goals simp [hIdle]
  | metadataAdopt path actor val inp hPlanned hInputOwner hInputObs hActor hPlan hIdle hOwner hObs hStab hForeign hGate hUpdate =>
    constructor <;> simp_all [EntryProvenance]
  | metadataRemove path inp hPlanned hInputOwner hInputObs hPlan hIdle hStab hSettled hGate hUpdate =>
    constructor <;> simp_all [EntryProvenance]
  | adopt actor val granted hIdle hObs hAnc hPerm hStab hForeign hOwner =>
    constructor <;> simp_all [EntryProvenance]
  | release actor granted e hIdle hOwner hMgr hNoPend hKnown hPerm hStab =>
    constructor <;> simp_all [EntryProvenance]
  | externalWrite =>
    constructor <;> simp_all
end Kisage
