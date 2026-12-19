-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_repair_height_charge
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:05:37.992813+00:00
-- url     : https://prove2.me/submissions/89aac34f-e8e4-4cb7-bc36-a3c40fc07022

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate
import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
import Theorems.hex_3b.hex_8e.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_edge_deletion
import Theorems.hex_2f.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_04
import Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05
import Theorems.hex_84.hex_1f.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_06
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_64.hex_d1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_incident_removal_specifications
import Theorems.hex_1e.hex_da.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_repair_stage_specifications
import Theorems.hex_13.hex_d9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_vertex_refresh_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation
namespace AdaptiveRefresh.Main.Reduction

private def repairSuffix684 : OnlineProgram :=
  [.core (.natAdd 10 150 0)] ++
  refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
  [.core (.jump 532)] ++ yieldSubroutine

set_option linter.defProp false in
private abbrev repairSubroutine_part1a1 := @And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05)))

set_option linter.defProp false in
private abbrev repairSubroutine_part1a2 := @scheduler_sampler_repair_stage_specifications.2.2.1

set_option linter.defProp false in
private abbrev repairSubroutine_part1b := @scheduler_sampler_repair_stage_specifications.2.2.2

set_option linter.defProp false in
private abbrev canonicalSampledBases_disjoint := @scheduler_sampler_vertex_refresh_specifications.2.1

set_option linter.defProp false in
private abbrev removeIncidentKernel_correct := @And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))

set_option linter.defProp false in
private abbrev removeIncident_to_exit93 := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))

set_option linter.defProp false in
private abbrev refresh_len_152 := @scheduler_sampler_vertex_refresh_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev refresh_placed_remove := @scheduler_sampler_vertex_refresh_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev removeIncidentLoopCode_length := @scheduler_sampler_vertex_refresh_specifications.2.2.1

set_option linter.defProp false in
private abbrev repair_placed684 := @scheduler_sampler_repair_stage_specifications.2.1

set_option linter.defProp false in
private abbrev repairBefore684_len := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))

set_option linter.defProp false in
private abbrev repairSubroutine_part2 := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06))))))

set_option linter.defProp false in
private abbrev removeIncident_step_lt93 := @scheduler_sampler_incident_removal_specifications.1

set_option linter.defProp false in
private abbrev removeIncident_halt_at93 := @scheduler_sampler_incident_removal_specifications.2.1

set_option linter.defProp false in
private abbrev removeIncident_base_case := @scheduler_sampler_incident_removal_specifications.2.2.1

set_option linter.defProp false in
private abbrev sampledDeleteKernel_length := @scheduler_sampler_incident_removal_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev removeIncident_step_header := @scheduler_sampler_incident_removal_specifications.2.2.2.2

set_option linter.defProp false in
private abbrev sampledDeleteKernel_correct := @AdaptiveRefresh.Main.RAMImplementation.ram_sampled_edge_deletion

set_option linter.defProp false in
private abbrev DrawTick.extend := @scheduler_sampler_repair_stage_specifications.1


private theorem swapPopAt_length (H : List ℕ) (hole : ℕ) :
    (swapPopAt H hole).length = H.length - 1 := by
  simp [swapPopAt]

private theorem heightRepair_arithmeticRun_live_prefix : (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false) :=
  instruction_block_specifications.2.2.2.2.2.1

private theorem heightRepair_arithmeticRun_live_addresses : (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :=
  instruction_block_specifications.2.2.2.2.2.2.1

private theorem arithmeticRun_halted (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ) : (arithmeticStep block)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, arithmeticStep, hh]

/-- Every removed row uses an iteration of the incident-edge deletion
loop. The bound also applies if the caller observes a later halted state. -/
theorem removeIncidentKernel_shrink_le_work (b : SampledBases) (separate : DisjointSampledBases b)
    (G : Graph) (v : ℕ) (inside : v < b.n) (steps : ℕ) (H : List ℕ) (halves : ℕ → List ℕ)
    (w : ℕ → ℝ) (s : ArithmeticState)
    (inv : SampledGraphInv b G H halves w s.nm s.rm) (bases : SampledBaseRegs b s.nr)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (vertex : s.nr 10 = v)
    (halted : ((arithmeticStep removeIncidentKernel)^[steps] s).halted = true) :
    s.nm 0 ≤ ((arithmeticStep removeIncidentKernel)^[steps] s).nm 0+steps := by
  let f := arithmeticStep removeIncidentKernel
  induction steps using Nat.strong_induction_on generalizing H halves s with
  | h steps ih =>
    let last := f^[steps] s
    cases head : halves v with
    | nil =>
      have cleared : s.nm (b.headHBase+v) = 0 := by rw [(inv.half_inv v inside).head_eq,head]; rfl
      obtain ⟨t,run,done,mem,_,_,_,_,_,_⟩ :=
        removeIncident_base_case b s v pc live zero vertex bases.hheadH cleared
      have same : f^[5] s = last := by
        have after (i j : ℕ) (hle : i ≤ j) (endRun : (f^[i] s).halted = true) : f^[j] s = f^[i] s := by
          rw [show j = (j-i)+i by omega,Function.iterate_add_apply]
          exact arithmeticRun_halted _ _ endRun _
        by_cases early : steps ≤ 5
        · exact after steps 5 early halted
        · exact (after 5 steps (by omega) (by rw [show f^[5] s = t from run]; exact done)).symm
      change s.nm 0 ≤ last.nm 0+steps
      rw [← same,show f^[5] s = t from run,mem]
      omega
    | cons h hs =>
      have member : h ∈ halves v := by simp [head]
      have first : s.nm (b.headHBase+v) = h := by rw [(inv.half_inv v inside).head_eq,head]; rfl
      obtain ⟨idx,inH,inGraph,side⟩ := (inv.half_spec v inside h).mp member
      have cell : s.nm (b.halfEdgeIdxBase+h) = idx := by
        have edge := inv.edge_tables idx inGraph
        rcases side with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact edge.2.2.2.1
        · exact edge.2.2.2.2
      obtain ⟨t,setup,tpc,tLive,tNat,tReal,_,small,tVertex,_,large,index⟩ :=
        removeIncident_step_header b s v h idx pc live zero vertex bases.hheadH bases.hhalfIdx first
          ((inv.half_inv v inside).pos h member) cell
      let u : ArithmeticState := {t with pc := 0}
      have uInv : SampledGraphInv b G H halves w u.nm u.rm := by simpa [u,tNat,tReal] using inv
      have uBases : SampledBaseRegs b u.nr := by
        constructor <;> first
        | exact (large _ (by omega)).trans bases.hSlotIdx
        | exact (large _ (by omega)).trans bases.hhSlot1
        | exact (large _ (by omega)).trans bases.hdegH
        | exact (large _ (by omega)).trans bases.hheadH
        | exact (large _ (by omega)).trans bases.hnextH
        | exact (large _ (by omega)).trans bases.hprevH
        | exact (large _ (by omega)).trans bases.hedgeId
        | exact (large _ (by omega)).trans bases.hedgeU
        | exact (large _ (by omega)).trans bases.hedgeV
        | exact (large _ (by omega)).trans bases.hhalfIdx
      obtain ⟨k,_,hole,_,_,qPC,qLive,low,_,high,_,_,_,_,qInv⟩ :=
        sampledDeleteKernel_correct b separate G H halves w u idx uInv uBases inGraph inH rfl tLive
          ((small 0 (by omega)).trans zero) index
      let q := (arithmeticStep sampledDeleteKernel)^[k] u
      let q' : ArithmeticState := {q with pc := 0}
      have mount : t = arithmeticAt 7 u := by
        cases t
        simp_all [arithmeticAt,u]
      have shape : removeIncidentKernel =
          placedArithBlock removeIncidentHeaderCode sampledDeleteKernel [.jump 0,.halt] := by
        simp [removeIncidentKernel,placedArithBlock,removeIncidentHeaderCode]
      have deletion : f^[k] t = arithmeticAt 7 q := by
        rw [mount]
        simpa only [f,shape,show removeIncidentHeaderCode.length = 7 by rfl,q] using
          placed_arith_iterate removeIncidentHeaderCode sampledDeleteKernel [.jump 0,.halt] k u qLive
      have loop : f (arithmeticAt 7 q) = q' := by
        have jump : removeIncidentKernel[92]? = some (.jump 0) := by
          simp [removeIncidentKernel,removeIncidentHeaderCode,sampledDeleteKernel_length]
        change q.pc = 85 at qPC
        change q.halted = false at qLive
        simp [f,arithmeticStep,arithmeticAt,qPC,qLive,q',jump]
      let spent := 1+(k+7)
      have reached : f^[spent] s = q' := by
        rw [show spent = 1+(k+7) from rfl,Function.iterate_add_apply f 1 (k+7),
          Function.iterate_add_apply f k 7,Function.iterate_one,setup,deletion,loop]
      have budget : spent ≤ steps := by
        by_contra! short
        have liveEnd : (f^[spent] s).halted = false := by rw [reached]; exact qLive
        have livePrefix := heightRepair_arithmeticRun_live_prefix removeIncidentKernel s spent liveEnd steps short.le
        rw [halted] at livePrefix
        contradiction
      let e := G[idx]
      let remaining := Function.update (Function.update halves e.u ((halves e.u).erase (2*idx+1)))
        e.v ((halves e.v).erase (2*idx+2))
      have nextBases : SampledBaseRegs b q'.nr := by
        constructor <;> first
        | exact (high _ (by omega)).trans uBases.hSlotIdx
        | exact (high _ (by omega)).trans uBases.hhSlot1
        | exact (high _ (by omega)).trans uBases.hdegH
        | exact (high _ (by omega)).trans uBases.hheadH
        | exact (high _ (by omega)).trans uBases.hnextH
        | exact (high _ (by omega)).trans uBases.hprevH
        | exact (high _ (by omega)).trans uBases.hedgeId
        | exact (high _ (by omega)).trans uBases.hedgeU
        | exact (high _ (by omega)).trans uBases.hedgeV
        | exact (high _ (by omega)).trans uBases.hhalfIdx
      have rest : f^[steps-spent] q' = last := by
        rw [← reached,← Function.iterate_add_apply,show steps-spent+spent = steps by omega]
      have missing : s.nm 0 ≤ q'.nm 0+1 := by
        rw [inv.len_eq,qInv.len_eq,swapPopAt_length]; omega
      have cost := ih (steps-spent) (by dsimp [spent]; omega) (swapPopAt H hole) remaining q' qInv
        nextBases rfl qLive ((low 0 (by omega)).trans ((small 0 (by omega)).trans zero))
        ((low 10 (by omega)).trans tVertex) (by rwa [rest])
      change s.nm 0 ≤ last.nm 0+steps
      rw [rest] at cost
      dsimp [spent] at budget ⊢
      omega

theorem removeIncidentLoop_shrink_le_work (b : SampledBases) (separate : DisjointSampledBases b)
    (G : Graph) (v : ℕ) (inside : v < b.n) (steps : ℕ) (H : List ℕ) (halves : ℕ → List ℕ)
    (w : ℕ → ℝ) (s : ArithmeticState)
    (inv : SampledGraphInv b G H halves w s.nm s.rm) (bases : SampledBaseRegs b s.nr)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (vertex : s.nr 10 = v)
    (exit : ((arithmeticStep removeIncidentLoopCode)^[steps] s).pc = 93)
    (through : ((arithmeticStep removeIncidentLoopCode)^[steps] s).halted = false) :
    s.nm 0 ≤ ((arithmeticStep removeIncidentLoopCode)^[steps] s).nm 0+(steps+1) := by
  let f := arithmeticStep removeIncidentLoopCode
  let g := arithmeticStep removeIncidentKernel
  have agree (i : ℕ) (inside : i ≤ steps) : g^[i] s = f^[i] s := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have fetch := heightRepair_arithmeticRun_live_addresses removeIncidentLoopCode s steps through i (by omega)
      have alive := heightRepair_arithmeticRun_live_prefix removeIncidentLoopCode s steps through i (by omega)
      rw [removeIncidentLoopCode_length] at fetch
      rw [Function.iterate_succ_apply' g,Function.iterate_succ_apply' f,ih (by omega)]
      exact (removeIncident_step_lt93 _ fetch alive).2.2.symm
  let q := f^[steps] s
  have finish : g^[steps+1] s = {q with halted := true} := by
    rw [Nat.add_comm steps 1,Function.iterate_add_apply,agree steps le_rfl]
    exact removeIncident_halt_at93 q exit through 1 le_rfl
  have charge := removeIncidentKernel_shrink_le_work b separate G v inside (steps+1) H halves w s
    inv bases pc live zero vertex (by rw [show g^[steps+1] s = _ from finish])
  change s.nm 0 ≤ (g^[steps+1] s).nm 0+(steps+1) at charge
  rw [finish] at charge
  exact charge

/-- Exiting the placed removal loop costs at least one instruction
per discarded row, independently of the surrounding refresh code. -/
private theorem placedIncidentRemoval_filtered_rows_le_work (pre post : OnlineProgram) (b : SampledBases)
    (separate : DisjointSampledBases b) (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ)
    (w : ℕ → ℝ) (s : InteractionState) (v n m T : ℕ) (inside : v < b.n) (η : ℝ)
    (S : Strategy) (ω : ℕ → ℝ)
    (inv : SampledGraphInv b G H halves w s.machine.nm s.machine.rm) (bases : SampledBaseRegs b s.machine.nr)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 0 = 0) (vertex : s.machine.nr 10 = v) (ticks : ℕ)
    (outside : let P := placedOnlineBlock pre removeIncidentLoopCode post
      let t := (onlineStep P n m 0 T η G true S ω)^[ticks] s
      t.machine.pc < pre.length ∨ pre.length+removeIncidentLoopCode.length ≤ t.machine.pc) :
    H.length ≤ (H.filter (fun idx =>
      let e := G.getD idx ⟨0,0,0,0⟩
      e.u ≠ v ∧ e.v ≠ v)).length+(ticks+1) := by
  let core : ArithmeticState := {s.machine with pc := 0}
  obtain ⟨budget,_,kept,_,halted,representation,_,survives,_,_,_,_,_,_,_,_⟩ :=
    removeIncidentKernel_correct b separate G H halves w core v inside inv bases rfl live zero vertex
  obtain ⟨spent,_,atExit,alive,_,_,memory,_⟩ :=
    removeIncident_to_exit93 budget core (by change 0 ≤ 93; decide) live halted
  have lower : spent ≤ ticks := by
    by_contra! tooShort
    have active := heightRepair_arithmeticRun_live_prefix removeIncidentLoopCode core spent alive ticks tooShort.le
    have inBlock := heightRepair_arithmeticRun_live_addresses removeIncidentLoopCode core spent alive ticks tooShort
    have placed := placed_online_iterate pre post removeIncidentLoopCode
      n m 0 T ticks η G true S ω s core running active
    have start : arithmeticAt pre.length core = s.machine := by
      change {s.machine with pc := pre.length} = s.machine
      rw [← pc]
    rw [start] at placed
    rw [show ({s with machine := s.machine} : InteractionState) = s by cases s; rfl] at placed
    have same := congrArg (fun t : InteractionState => t.machine.pc) placed
    change ((onlineStep (placedOnlineBlock pre removeIncidentLoopCode post)
      n m 0 T η G true S ω)^[ticks] s).machine.pc =
        pre.length+((arithmeticStep removeIncidentLoopCode)^[ticks] core).pc at same
    dsimp only at outside
    rw [same] at outside
    omega
  have charged := removeIncidentLoop_shrink_le_work b separate G v inside spent H halves w core inv bases
    rfl live zero vertex atExit alive
  rw [memory,representation.len_eq,survives.length_eq] at charged
  have old := inv.len_eq
  change s.machine.nm 0 ≤ _ at charged
  omega

private def incidentRemovalLead : OnlineProgram :=
  gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
    refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
    sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
    [.core (.jump 250)]

private def incidentRemovalTail (tail : OnlineProgram) : OnlineProgram :=
  refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++ [.core (.jump 32)] ++ tail

private theorem incidentRemovalLead_length : incidentRemovalLead.length = 152 := refresh_len_152

private theorem incidentRemoval_layout (tail : OnlineProgram) :
    placedOnlineBlock incidentRemovalLead removeIncidentLoopCode (incidentRemovalTail tail) =
      vertexRefreshProgram tail := refresh_placed_remove tail

theorem vertexRefresh_filtered_rows_le_work (tail : OnlineProgram) (b : SampledBases)
    (separate : DisjointSampledBases b) (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ)
    (w : ℕ → ℝ) (s : InteractionState) (v n m T : ℕ) (inside : v < b.n) (η : ℝ)
    (S : Strategy) (ω : ℕ → ℝ)
    (inv : SampledGraphInv b G H halves w s.machine.nm s.machine.rm) (bases : SampledBaseRegs b s.machine.nr)
    (pc : s.machine.pc = 152) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 0 = 0) (vertex : s.machine.nr 10 = v) (ticks : ℕ)
    (endPC : ((onlineStep (vertexRefreshProgram tail) n m 0 T η G true S ω)^[ticks] s).machine.pc = 250) :
    H.length ≤ (H.filter (fun idx =>
      let e := G.getD idx ⟨0,0,0,0⟩
      e.u ≠ v ∧ e.v ≠ v)).length+(ticks+1) := by
  apply placedIncidentRemoval_filtered_rows_le_work incidentRemovalLead (incidentRemovalTail tail)
    b separate G H halves w s v n m T inside η S ω inv bases (pc.trans incidentRemovalLead_length.symm)
    live running zero vertex ticks
  dsimp only
  right
  rw [incidentRemoval_layout,incidentRemovalLead_length,removeIncidentLoopCode_length,endPC]
  decide

/-- The removal prefix is reused at address 836 of the full sampler.
The comparison can use any later point known to be outside that loop. -/
theorem sampledRepair_filtered_rows_le_work (K n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ)
    (w : ℕ → ℝ) (v ticks : ℕ) (inside : v < n)
    (inv : SampledGraphInv (canonicalSampledBases n m) G H halves w s.machine.nm s.machine.rm)
    (bases : SampledBaseRegs (canonicalSampledBases n m) s.machine.nr)
    (pc : s.machine.pc = 836) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 0 = 0) (vertex : s.machine.nr 10 = v)
    (outside : let t := (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω)^[ticks] s
      t.machine.pc < 836 ∨ 929 ≤ t.machine.pc) :
    H.length ≤ (H.filter (fun idx =>
      let e := G.getD idx ⟨0,0,0,0⟩
      e.u ≠ v ∧ e.v ≠ v)).length+(ticks+1) := by
  let pre := repairBefore684 K ++ incidentRemovalLead.map (OnlinePlacement.relocateOnline 684)
  let post := (incidentRemovalTail []).map (OnlinePlacement.relocateOnline 684) ++ repairSuffix684
  have length : pre.length = 836 := by
    simpa only [pre,List.length_append,List.length_map,repairBefore684_len,incidentRemovalLead_length] using
      (rfl : 684+152 = 836)
  have relocated (ins : ArithmeticInstruction) :
      OnlinePlacement.relocateOnline 684 (.core (relocateArithmetic 152 ins)) =
        .core (relocateArithmetic 836 ins) := by
    cases ins <;> simp [OnlinePlacement.relocateOnline,relocateArithmetic,Nat.add_assoc] <;> omega
  have layout : placedOnlineBlock pre removeIncidentLoopCode post = RAMImplementation.sampledRefreshProgram K := by
    rw [← repair_placed684 K,← incidentRemoval_layout []]
    unfold placedOnlineBlock
    rw [length,incidentRemovalLead_length]
    simp only [pre,post,List.map_append,List.map_map,List.append_assoc]
    congr 2
  apply placedIncidentRemoval_filtered_rows_le_work pre post (canonicalSampledBases n m)
    (canonicalSampledBases_disjoint n m) G H halves w s v n m T inside η S ω inv bases
    (pc.trans length.symm) live running zero vertex ticks
  simpa only [length,layout,removeIncidentLoopCode_length] using outside

/-- Charge row removals in the native repair execution. -/
theorem sampledRepair_correct_with_charge (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hpc : s.machine.pc = 544) (h10 : s.machine.nr 10 = u.val)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (hheap_deg : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score s.machine.nm s.machine.rm)
    (hscore_cover : ∀ v : Fin n, v ≠ u →
      (∀ x ∈ halves u.val,
        let idx := s.machine.nm ((canonicalSampledBases n m).halfEdgeIdxBase + x)
        (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val) →
      score v = if η * initialMaxDegree n G / 2 < |degree n ref.H v - degree n ref.live v| then 1 else 0) :
    let d := (max 2 m).log2 + 1
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let len := (incident ref.live u.val).length
    let drawCtr := ω s.history.2.2.length
    let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
    let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let workBound := 1 + (30 * (d + 1) + 9 * d + 52) +
      (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
      ((5 + 93 * (halves u.val).length) + 5 +
        (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
        (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
      1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1
    ∃ k ≤ workBound, RepairDrawTrace (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len ∧ ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
      let t := (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω)^[k] s
      let ref' := { ref with
        H := readOutput t.machine
        estimated := est' }
      SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
      t.work = s.work + k ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
      t.outputs = s.outputs ∧ t.message = s.message ∧
      H'.Perm (H_rem ++ selectedEdges) ∧
      H_rem.Perm (H.filter (fun idx =>
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
      selectedEdges.length = selected.length ∧
      (selectedEdges.map (fun i => G.getD i ⟨0,0,0,0⟩) =
        selected.map (fun r => (incident ref.live u.val).getD r ⟨0,0,0,0⟩)) ∧
      (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
      (est' = (contract u true false drawCtr ref).estimated) ∧
      H.length ≤ t.machine.nm 0+2*k := by
  dsimp only
  obtain ⟨k1a1, hk1a1, hcounterTrace, est', t2, ht2_step, ht2_pc, ht2_hh, ht2_hd, ht2_wk, ht2_hist, ht2_G, ht2_out,
    ht2_msg, ht2_nr, ht2_10, ht2_150, ht2_rr, ht2_below, hest'_eq, hest'_nonneg, hheap1, ht2_degHeap⟩ :=
    repairSubroutine_part1a1 K n m T η G S ω s H halves w liveBool ref u score
      hK hg hm hw hη hdense hω hpc h10 hinv_base hheap_deg
  obtain ⟨k1a2, hk1a2, t4, ht4_step, ht4_pc, ht4_hh, ht4_hd, ht4_wk, ht4_hist, ht4_G, ht4_out,
    ht4_msg, ht4_inv, ht4_bases, ht4_valid, ht4_nr0, ht4_nr10, ht4_nr40, ht4_nr41, ht4_nr55,
    ht4_nr56, ht4_nr57, ht4_nr58, ht4_nr147, ht4_nr150, ht4_nr100, ht4_rr20, ht4_rr40, ht4_rr131,
    ht4_rr140, ht4_rr141, hheap1_t4, hheap_deg_t4, hbuf_t4, ht4_nm_lo, ht4_rm_lo⟩ :=
    repairSubroutine_part1a2 K n m T η G S ω s t2 H halves w liveBool ref u score est'
      hK hg hm hw hη hdense hω hinv_base ht2_pc ht2_hh ht2_hd ht2_hist ht2_G ht2_out ht2_msg
      ht2_nr ht2_10 ht2_150 ht2_rr ht2_below hheap1 ht2_degHeap
  obtain ⟨k1b, hk1b, hgapsTrace, H_rem, selectedEdges, halves', w', t6, ht6_step, ht6_pc, ht6_hh, ht6_hd,
    ht6_wk, ht6_hist1, ht6_hist21, ht6_hist22, ht6_G, ht6_out, ht6_msg, ht6_nr0, ht6_nr10, ht6_147,
    ht6_nr100, ht6_rr20, ht6_rr131, ht6_rr140, ht6_rr141, hinv3, hperm3, hw3_sel, hw3_out,
    hsel_len, hedge_match, hsel_spec, hheap1_t6, hheap_deg_t6, hbuf_t6, ht6_nm_lo, ht6_rm_lo⟩ :=
    repairSubroutine_part1b K n m T η G S ω s t4 H halves w liveBool ref u score est'
      hK hg hm hw hη hdense hnp hω hinv_base ht4_pc ht4_hh ht4_hd (ht4_hist.trans ht2_hist)
      ht4_G ht4_out ht4_msg ht4_inv ht4_bases ht4_valid ht4_nr0 ht4_nr10 ht4_nr40 ht4_nr41 ht4_nr55
      ht4_nr56 ht4_nr57 ht4_nr58 ht4_nr147 ht4_nr150 ht4_nr100 ht4_rr20 ht4_rr40 ht4_rr131
      ht4_rr140 ht4_rr141 hheap1_t4 hheap_deg_t4 hbuf_t4 ht4_nm_lo ht4_rm_lo
  obtain ⟨k34, hk34, hinv_fin, hwk_fin, hhist_fin, hout_fin, hmsg_fin⟩ :=
    repairSubroutine_part2 K n m T η G S ω s t6 H H_rem selectedEdges halves halves' w w'
      liveBool ref u score est' hK hg hm hw hη hdense hinv_base hscore_cover
      ht6_pc ht6_hh ht6_hd ht6_G ht6_nr0 ht6_nr10 ht6_147 ht6_nr100
      ht6_rr20 ht6_rr131 ht6_rr140 ht6_rr141 hinv3 hperm3 hw3_sel hw3_out
      hsel_len hsel_spec hest'_eq hest'_nonneg hheap1_t6 hheap_deg_t6 hbuf_t6 ht6_nm_lo ht6_rm_lo
  have removed := sampledRepair_filtered_rows_le_work K n m T η G S ω t4 H halves w u.val k1b
    u.isLt ht4_inv ht4_bases ht4_pc ht4_hh ht4_hd ht4_nr0 ht4_nr10 (by
      dsimp only
      rw [← ht6_step,ht6_pc]
      omega)
  rw [← hperm3.length_eq] at removed
  have removalTookTime : 0 < k1b := by
    by_contra! stopped
    have noSteps : k1b = 0 := by omega
    have same : t6 = t4 := by simpa only [noSteps,Function.iterate_zero_apply] using ht6_step
    rw [same,ht4_pc] at ht6_pc
    contradiction
  have lower : H.length ≤
      ((onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω)^[k34] t6).machine.nm 0+
        2*(k34+(k1b+(k1a2+k1a1))) := by
    rw [hinv_fin.inv.len_eq,List.length_append]
    omega
  refine ⟨k34 + (k1b + (k1a2 + k1a1)), by omega, ?_, H_rem ++ selectedEdges, halves', w', est', H_rem, selectedEdges, ?_⟩
  · have counterTrace : DrawTick (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)
        s k1a1 s.history.2.2.length 582 (fun _ => True) := hcounterTrace
    refine ⟨DrawTick.extend counterTrace (before := 0) rfl (by omega),?_⟩
    intro j rem hj
    have gapTrace : DrawTick (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)
        t4 k1b j 717 (fun z => z.machine.nr 40 = rem) := hgapsTrace j rem hj
    apply DrawTick.extend gapTrace (before := k1a2+k1a1) _ (by omega)
    rw [Function.iterate_add_apply,← ht2_step,← ht4_step]
  iterate 3 rw [Function.iterate_add_apply]
  rw [← ht2_step, ← ht4_step, ← ht6_step]
  exact ⟨hinv_fin, by omega, hhist_fin ▸ ht6_hist1, hhist_fin ▸ ht6_hist21,
    by rw [hhist_fin, ht6_hist22], hout_fin.trans ht6_out, hmsg_fin.trans ht6_msg,
    List.Perm.refl _, hperm3, hsel_len, hedge_match, hsel_spec, hest'_eq, lower⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false
set_option maxRecDepth 4096

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem solution :
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hpc : s.machine.pc = 544) (h10 : s.machine.nr 10 = u.val)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (hheap_deg : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score s.machine.nm s.machine.rm)
    (hscore_cover : ∀ v : Fin n, v ≠ u →
      (∀ x ∈ halves u.val,
        let idx := s.machine.nm ((canonicalSampledBases n m).halfEdgeIdxBase + x)
        (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val) →
      score v = if η * initialMaxDegree n G / 2 < |degree n ref.H v - degree n ref.live v| then 1 else 0),
    let d := (max 2 m).log2 + 1
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let len := (incident ref.live u.val).length
    let drawCtr := ω s.history.2.2.length
    let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
    let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let workBound := 1 + (30 * (d + 1) + 9 * d + 52) +
      (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
      ((5 + 93 * (halves u.val).length) + 5 +
        (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
        (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
      1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1
    ∃ k ≤ workBound, RepairDrawTrace (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len ∧ ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
      let t := (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω)^[k] s
      let ref' := { ref with
        H := readOutput t.machine
        estimated := est' }
      SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
      t.work = s.work + k ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
      t.outputs = s.outputs ∧ t.message = s.message ∧
      H'.Perm (H_rem ++ selectedEdges) ∧
      H_rem.Perm (H.filter (fun idx =>
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
      selectedEdges.length = selected.length ∧
      (selectedEdges.map (fun i => G.getD i ⟨0,0,0,0⟩) =
        selected.map (fun r => (incident ref.live u.val).getD r ⟨0,0,0,0⟩)) ∧
      (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
      (est' = (contract u true false drawCtr ref).estimated) ∧
      H.length ≤ t.machine.nm 0+2*k) :=
  @AdaptiveRefresh.Main.Reduction.sampledRepair_correct_with_charge

#print axioms solution
