-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_boot_parked_specifications_part
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T01:15:34.807106+00:00
-- url     : https://prove2.me/submissions/9fb44c6a-0982-4237-8665-e1bd57a4ac6d

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch
import Theorems.hex_c6.hex_fc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_replay_entry_specifications_part
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_7e.hex_ec.Thm_AdaptiveRefresh_Main_Reduction_scheduler_program_entry_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction



set_option linter.defProp false in
private abbrev bernsteinInitialized_firstReplay := @scheduler_initial_replay_entry_specifications_part.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_replay_reach_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayReach.start := @scheduler_replay_reach_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayReach.advance := @scheduler_replay_reach_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinScheduler_coordinator_le_length := @scheduler_program_entry_specifications.2.2.2.2.2.1

private theorem bernstein59_boot_parked
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits time : ℕ} {ε φ η : ℝ} {G : Graph}
    {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (allocated : 1 < s.machine.nr 59)
    (onlyRoot : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i]
        (({G := G} : InteractionState),full)).1
      q.machine.pc = pieceEntry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 ≤ 1)
    (parameters : BernsteinReplayParameters bits true η s.machine)
    (buffers : BernsteinRootBuffers decomposer rootEntry regs n m φ G origin root)
    (rootFrame : BernsteinRootBufferFrame buffers.buffer origin s.machine)
    (above : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ buffers.buffer.nr j)
    (reservation : BernsteinRootReservation buffers.buffer (s.machine.nr 58)) :
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      true ε φ η G S full origin root s unread := by
  have initial := BernsteinReplayReach.start (P := P) (slots := slots) (entry := pieceEntry)
    (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S) (full := full)
  have reach : BernsteinReplayReach P slots pieceEntry n m T ε G S full time s unread := by
    have step := initial.advance (ticks := time)
    dsimp only at step
    rw [position.reached] at step
    have r := step (Nat.zero_le _) (fun i within hit => (onlyRoot i within hit).trans_lt allocated)
    simpa using r
  exact ⟨time,⟨⟨reach,parameters,buffers,rootFrame,above,reservation⟩⟩⟩

private theorem bernstein59_boot_to_first_pass
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (full : Fin (slots+1) → BucketTape)
    (hasRoot : 1 ≤ slots) (positive : 0 < n) (dense : n < m)
    (capacity : G.length ≤ m) (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (accuracy : η = schedulerAccuracy C (schedulerConductance K m) ε)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy
      (full ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)) :
    bernstein59_boot_to_first_passSpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy full hasRoot := by
  unfold bernstein59_boot_to_first_passSpec
  let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
  let step := bernsteinRoutedStep slots P n m T ε G S
  let bits := (d+1)*capacityBits m
  obtain ⟨arrival,childPC,nativeTicks,pieces,first,origin,parked,normalizer,ready,
    _,mem,arch,empty,graph,_,nativeYield,firstGraph,parkedGraph,decomposition,continuation,decoded,legal,related,buffers,
    _,streams,rootOutput,work,normalize,records,nativeBudget,reportBudget,savedRows,registers,_,cursor,tolerance,unallocated,onlyRoot,rootObserved,calibration⟩ :=
      bernsteinInitialized_firstReplay (authority := authority) C K samplingK d n m T slots limit strength maxBirth
        decomposer ε η B G S strategy ω full hasRoot positive dense capacity unit limitPos configuredStrength success arena
  let t := step^[arrival] (({G := G} : InteractionState),full)
  have time : BernsteinCheckpointTime P slots n m T ε G S full arrival t := ⟨rfl⟩
  obtain ⟨buffer,rootFrame,above,ending⟩ := buffers
  have allocated : 1 < t.1.machine.nr 59 := mem.allocation.1
  change t.1.machine.nr 58 = 18*2^bits+childInputCells n G.length at cursor
  have inputBase : 18*2^bits ≤ t.1.machine.nr 58 := by rw [cursor]; omega
  let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
  let pieceEntry := entry+schedulerBodyLength decomposer
  have before : pieceEntry < (bernsteinSchedulerProgram C K samplingK d decomposer true).length+4 := by
    have coord := bernsteinScheduler_coordinator_le_length C K samplingK d decomposer
    dsimp [pieceEntry,entry,schedulerBodyLength] at *
    omega
  have «prefix» := onlyRoot pieceEntry
    (by simp [pieceEntry,entry,schedulerBodyLength,schedulerChildEntry] <;> omega) before
  have keep := bernstein59_boot_parked time allocated «prefix» ⟨registers,tolerance.trans accuracy.symm,inputBase⟩
    buffer rootFrame above ending
  exact ⟨arrival,childPC,nativeTicks,pieces,first,origin,parked,normalizer,ready,time,keep,mem,arch,empty,
    graph,nativeYield,firstGraph,parkedGraph,decomposition,continuation,decoded,legal,related,rootOutput,work,normalize,records,
    nativeBudget,reportBudget,savedRows,unallocated,cursor,by rw [streams,Function.update_self],onlyRoot,rootObserved,calibration⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction



theorem solution :
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits time : ℕ} {ε φ η : ℝ} {G : Graph}
    {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (allocated : 1 < s.machine.nr 59)
    (onlyRoot : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i]
        (({G := G} : InteractionState),full)).1
      q.machine.pc = pieceEntry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 ≤ 1)
    (parameters : BernsteinReplayParameters bits true η s.machine)
    (buffers : BernsteinRootBuffers decomposer rootEntry regs n m φ G origin root)
    (rootFrame : BernsteinRootBufferFrame buffers.buffer origin s.machine)
    (above : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ buffers.buffer.nr j)
    (reservation : BernsteinRootReservation buffers.buffer (s.machine.nr 58)),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      true ε φ η G S full origin root s unread) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (full : Fin (slots+1) → BucketTape)
    (hasRoot : 1 ≤ slots) (positive : 0 < n) (dense : n < m)
    (capacity : G.length ≤ m) (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (accuracy : η = schedulerAccuracy C (schedulerConductance K m) ε)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy
      (full ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)),
    bernstein59_boot_to_first_passSpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy full hasRoot) :=
  ⟨@bernstein59_boot_parked,
    @bernstein59_boot_to_first_pass⟩

#print axioms solution
