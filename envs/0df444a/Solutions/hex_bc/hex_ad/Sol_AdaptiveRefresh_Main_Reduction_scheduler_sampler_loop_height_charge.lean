-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_loop_height_charge
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:11:44.455244+00:00
-- url     : https://prove2.me/submissions/cd3869cc-b759-4df3-b472-67212aa5fecc

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_d1.hex_53.Thm_AdaptiveRefresh_Main_RAMImplementation_IncidentForestInv_after_delete_edge
import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running
import Theorems.hex_72.hex_62.Thm_AdaptiveRefresh_Main_RAMImplementation_heapUpdatePath_marks
import Theorems.hex_9c.hex_d0.Thm_AdaptiveRefresh_Main_RAMImplementation_maxHeapInv_root
import Theorems.hex_5c.hex_86.Thm_AdaptiveRefresh_Main_RAMImplementation_packed_sampled_degree
import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
import Theorems.hex_33.hex_2d.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_01
import Theorems.hex_fb.hex_bb.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_02
import Theorems.hex_2f.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_04
import Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05
import Theorems.hex_84.hex_1f.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_06
import Theorems.hex_64.hex_d1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_incident_removal_specifications
import Theorems.hex_4d.hex_2c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_loop_height_specifications
import Theorems.hex_57.hex_51.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_repair_height_charge

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation
open AdaptiveRefresh.Main.Reduction
namespace AdaptiveRefresh.Main.RAMImplementation

set_option linter.defProp false in
private abbrev repairChoiceCode_correct := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))

set_option linter.defProp false in
private abbrev heapInitFront_nil_length := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev sampledRefreshProgram_split_tail := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev arithmeticAt_pc_zero_eq := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev sampledGraph_readOutput := @scheduler_sampler_loop_height_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev repairSubroutine_length := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))))

set_option linter.defProp false in
private abbrev deliver_dec_some := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev filter_getD_sublist := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev heapUpdatePath_head := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev heapUpdatePath_nodup := @scheduler_sampler_loop_height_specifications.2.1

set_option linter.defProp false in
private abbrev heapUpdatePath_le := @scheduler_sampler_loop_height_specifications.1

set_option linter.defProp false in
private abbrev canonicalSampledBases_disjoint := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev heapUpdatePath_chain := @scheduler_sampler_loop_height_specifications.2.2.1

set_option linter.defProp false in
private abbrev onlineDeletion_full := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))

set_option linter.defProp false in
private abbrev vertexTreeBase_separate := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev filter_liveBool_erase := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev vertexTreeBase_end_le := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev activeLeaves_live_degree := @And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)

set_option linter.defProp false in
private abbrev halves_length_lt_pow := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev degreeVertexUpdateCode_correct := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02))

set_option linter.defProp false in
private abbrev degreeVertexUpdateCode_length := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ValidActiveTree.of_agree_below := @scheduler_sampler_loop_height_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev degree_filter_id_ne_eq := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev RepairDrawTrace.extend := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev withDrawTrace_intro := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev sampledBatchPost_of_match := @scheduler_sampler_loop_height_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev sampledRepair_correct_with_charge := @scheduler_sampler_repair_height_charge

set_option linter.defProp false in
private abbrev sampledGraphInv_congr_below := @ram_sampled_execution_bundle_05.2.2.2.2

set_option maxHeartbeats 3000000 in
/-- A single logical iteration of `sampledRefreshProgram K` starting from PC `532`:
- If `counterChoice` or `degreeChoice` is `some u`, runs `repairSubroutine` on `u`.
- Otherwise (`Completed`), executes `.yield`; either terminates (`done = true`), or
  reads deletion `id`, updates incident trees and `v`'s degree score, and runs
  `repairSubroutine` on `u`. -/
theorem sampledLoop_step_with_charge (withEdges withTrace : Bool) (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv : SampledLoopInv K n m T η G s H halves w liveBool ref)
    (houts : s.outputs.length = ref.deletions) :
    let d := (max 2 m).log2 + 1
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let P := sampledRefreshProgram K
    match counterChoice Δ false ref with
    | some u =>
      let len := (incident ref.live u.val).length
      let drawCtr := ω s.history.2.2.length
      let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
      let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
      let wb := 8 + (1 + (30 * (d + 1) + 9 * d + 52) +
        (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
        ((5 + 93 * (halves u.val).length) + 5 +
          (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
          (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
        1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
      ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
        let t := (onlineStep P n m 0 T η G true S ω)^[k] s
        let ref' := { ref with H := readOutput t.machine, estimated := est' }
        SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
        t.work = s.work + k ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
        t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
        t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
        H'.Perm (H_rem ++ selectedEdges) ∧
        H_rem.Perm (H.filter (fun idx =>
          let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
        withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident ref.live u.val) selectedEdges selected) ∧
        (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
          let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
        est' = (contract u true false drawCtr ref).estimated ∧ H.length ≤ t.machine.nm 0+2*k
    | none => match degreeChoice η Δ ref with
      | some u =>
        let len := (incident ref.live u.val).length
        let drawCtr := ω s.history.2.2.length
        let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
        let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
        let wb := 8 + (1 + (30 * (d + 1) + 9 * d + 52) +
          (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
          ((5 + 93 * (halves u.val).length) + 5 +
            (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
            (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
          1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
        ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
          let t := (onlineStep P n m 0 T η G true S ω)^[k] s
          let ref' := { ref with H := readOutput t.machine, estimated := est' }
          SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
          t.work = s.work + k ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
          t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
          t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
          H'.Perm (H_rem ++ selectedEdges) ∧
          H_rem.Perm (H.filter (fun idx =>
            let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
          withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident ref.live u.val) selectedEdges selected) ∧
          (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
            let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
          est' = (contract u false false drawCtr ref).estimated ∧ H.length ≤ t.machine.nm 0+2*k
      | none =>
        ∃ ky ≤ 8,
          let sY := (onlineStep P n m 0 T η G true S ω)^[ky] s
          let next := onlineStep P n m 0 T η G true S ω sY
          sY.work = s.work + ky ∧ sY.history = s.history ∧ sY.G = s.G ∧
          sY.outputs = s.outputs ∧ sY.message = s.message ∧
          next.outputs = s.outputs ++ [⟨ref.live, ref.H, sY.work + 1⟩] ∧
          (if T ≤ ref.deletions ∨ deliver n m 0 true ref.live (S (queryPacket sY)) = none then
            next.done = true
          else
            ∃ (id idx : ℕ) (e : Edge) (hu : e.u < n),
              S (queryPacket sY) = ([1, id], []) ∧ e ∈ ref.live ∧ e.id = id ∧
              ∃ hidx : idx < G.length, G[idx] = e ∧ liveBool idx = true ∧
              let live' := ref.live.filter (fun x => decide (x.id ≠ id))
              let liveBool' := Function.update liveBool idx false
              let u : Fin n := ⟨e.u, hu⟩
              let len := (incident live' u.val).length
              let drawCtr := ω s.history.2.2.length
              let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
              let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
              let wb := (6 * (2 * (d + 1)) + 22) + (4 + stepDeg) +
                (1 + (30 * (d + 1) + 9 * d + 52) +
                  (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
                  ((5 + 93 * (halves u.val).length) + 5 +
                    (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
                    (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
                  1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
              ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
                let t := (onlineStep P n m 0 T η G true S ω)^[k] next
                let ref' := { ref with live := live', H := readOutput t.machine, estimated := est', deletions := ref.deletions + 1 }
                SampledLoopInv K n m T η G t H' halves' w' liveBool' ref' ∧
                t.work = next.work + k ∧ t.outputs = next.outputs ∧
                t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
                H'.Perm (H_rem ++ selectedEdges) ∧
                H_rem.Perm (H.filter (fun idx =>
                  let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
                withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) next k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident live' u.val) selectedEdges selected) ∧
                (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool' idx = true ∧
                  let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
                est' = (contract u false false drawCtr { ref with live := live', deletions := ref.deletions + 1 }).estimated ∧
                H.length ≤ t.machine.nm 0+2*k) := by
  dsimp only
  let P := sampledRefreshProgram K
  let b := canonicalSampledBases n m
  let d := (max 2 m).log2 + 1
  let width := 2 ^ d
  let stride := 2 * width
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  have hcap_m : m < width := (le_max_right 2 m).trans_lt Nat.lt_log2_self
  have hcap_G : G.length ≤ width := hm.trans hcap_m.le
  have hle_n : n ≤ width := hdense.le.trans hcap_G
  have hpos_n : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'; have hG_ne : G ≠ [] := by rintro rfl; simp at hdense
    rcases List.exists_mem_of_ne_nil G hG_ne with ⟨e, he⟩; exact Nat.not_lt_zero _ (hg.2 e he).1
  obtain ⟨uMax, hcu_val, hcu_win, hcu_le, hcu_min⟩ :=
    maxHeapInv_root hpos_n hle_n hinv.est_nonneg hinv.counter_heap
  obtain ⟨vMax, hdv_val, hdv_win, hdv_le, hdv_min⟩ :=
    maxHeapInv_root hpos_n hle_n (fun _ => by unfold degreeViolationScore; split_ifs <;> norm_num) hinv.degree_heap
  let a0 : ArithmeticState := { s.machine with pc := 0 }
  obtain ⟨k0, hk0, hh0, hnm0, hrm0, hnr0, hrr0, hbranch⟩ :=
    repairChoiceCode_correct ref η Δ a0 uMax vMax hcu_le hcu_min hdv_le hdv_min
      rfl hinv.halted_eq hinv.rr140 (hinv.nr140.symm ▸ hcu_val) (hinv.nr140.symm ▸ hcu_win)
      (hinv.nr141.symm ▸ hdv_val) (hinv.nr141.symm ▸ hdv_win)
  let before532 := heapInitFront K []
  have hlen532 : before532.length = 532 := heapInitFront_nil_length K
  let suffix532 := [.core (.jump 544), .core (.jump 544), .core (.jump 1270)] ++ repairSubroutine ++ yieldSubroutine
  have hP532 : placedOnlineBlock before532 repairChoiceCode suffix532 = P := by
    simp [placedOnlineBlock, before532, suffix532, P, sampledRefreshProgram_split_tail,
      sampledLoopTail, List.append_assoc, hlen532]
  have hpl0 := placed_online_iterate before532 suffix532 repairChoiceCode n m 0 T k0 η G true S ω
    s a0 hinv.done_eq hh0
  rw [hP532, hlen532, arithmeticAt_pc_zero_eq 532 s.machine hinv.pc_eq] at hpl0
  let s0 := { s with machine := arithmeticAt 532 ((arithmeticStep repairChoiceCode)^[k0] a0), work := s.work + k0 }
  have hs0_eq : (onlineStep P n m 0 T η G true S ω)^[k0] s = s0 := hpl0
  have hs0_hh : s0.machine.halted = false := hh0
  have hs0_hd : s0.done = false := hinv.done_eq
  have hs0_nr (r : ℕ) (hr : r ≠ 10) : s0.machine.nr r = s.machine.nr r := hnr0 r hr
  have hs0_rr (r : ℕ) (h80 : r ≠ 80) (h81 : r ≠ 81) : s0.machine.rr r = s.machine.rr r := hrr0 r h80 h81
  have hs0_nm : s0.machine.nm = s.machine.nm := hnm0
  have hs0_rm : s0.machine.rm = s.machine.rm := hrm0
  have hs0_inv : SampledGraphInv b G H halves w s0.machine.nm s0.machine.rm := by
    change SampledGraphInv b G H halves w s0.machine.nm s0.machine.rm
    rw [hs0_nm, hs0_rm]
    exact hinv.inv
  have hs0_ro : readOutput s0.machine = ref.H :=
    (sampledGraph_readOutput hs0_inv).trans ((sampledGraph_readOutput hinv.inv).symm.trans hinv.ro_eq)
  cases hcc : counterChoice Δ false ref with
  | some u =>
    rw [hcc] at hbranch
    have hpc541 : s0.machine.pc = 541 := by change 532 + _ = 541; rw [hbranch.1]
    have hget541 : P[541]? = some (.core (.jump 544)) := by
      dsimp only [P]
      rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
        heapInitFront_nil_length]
      simp [sampledLoopTail, repairChoiceCode]
    let sJump : InteractionState := { s0 with machine := { s0.machine with pc := 544 }, work := s0.work + 1 }
    have hsJ : onlineStep P n m 0 T η G true S ω s0 = sJump := by
      simp [P, onlineStep, hs0_hh, hs0_hd, hpc541, hget541, arithmeticStep, sJump]
    have hinv_sJ : SampledLoopCore K n m T η G { sJump with machine := { sJump.machine with pc := 532 } }
        H halves w liveBool ref := by
      dsimp only [sJump]
      refine ⟨rfl, hs0_hh, hinv.done_eq, hs0_inv, hinv.weights, ?_,
        hs0_ro, hinv.live_eq, hinv.live_sub, hinv.liveBool_hi, hinv.liveBool_spec,
        hinv.pending_empty, hinv.stopped_false, hinv.est_nonneg,
        ⟨(hs0_nr 119 (by decide)).trans hinv.dir_le.1,
         (hs0_nr 119 (by decide)).symm ▸ (hs0_nr 151 (by decide)).symm ▸ hinv.dir_le.2⟩,
        fun j hj => by rw [hs0_nr 119 (by decide), hs0_nr 151 (by decide), hs0_nm]; exact hinv.dir_map j hj,
        by rw [hs0_nr 120 (by decide), hs0_nr 151 (by decide)]; exact hinv.table_eq,
        (hs0_nr 0 (by decide)).trans hinv.nr0, (hs0_nr 100 (by decide)).trans hinv.nr100,
        (hs0_nr 111 (by decide)).trans hinv.nr111, (hs0_nr 112 (by decide)).trans hinv.nr112,
        (hs0_nr 113 (by decide)).trans hinv.nr113, (hs0_nr 114 (by decide)).trans hinv.nr114,
        by rw [hs0_nr 117 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr117,
        by rw [hs0_nr 118 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr118,
        by rw [hs0_nr 121 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr121,
        by rw [hs0_nr 122 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr122,
        (hs0_nr 133 (by decide)).trans hinv.nr133, (hs0_nr 134 (by decide)).trans hinv.nr134,
        by rw [hs0_nr 135 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr135,
        by rw [hs0_nr 136 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr136,
        by rw [hs0_nr 137 (by decide), hs0_nr 136 (by decide)]; exact hinv.nr137,
        by rw [hs0_nr 138 (by decide), hs0_nr 137 (by decide)]; exact hinv.nr138,
        by rw [hs0_nr 139 (by decide), hs0_nr 138 (by decide)]; exact hinv.nr139,
        by rw [hs0_nr 140 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr140,
        by rw [hs0_nr 141 (by decide), hs0_nr 136 (by decide)]; exact hinv.nr141,
        by rw [hs0_nr 153 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr153,
        by rw [hs0_nr 156 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr156,
        (hs0_rr 20 (by decide) (by decide)).trans hinv.rr20,
        (hs0_rr 131 (by decide) (by decide)).trans hinv.rr131,
        (hs0_rr 140 (by decide) (by decide)).trans hinv.rr140,
        (hs0_rr 141 (by decide) (by decide)).trans hinv.rr141,
        fun j hj => by rw [hs0_nr 151 (by decide), hs0_nr 153 (by decide), hs0_nm]; exact hinv.table_ptrs j hj,
        fun x hx => by rw [hs0_nr 118 (by decide), hs0_nm]; exact hinv.links_ok x hx,
        fun j hj => by rw [hs0_nr 117 (by decide), hs0_nr 121 (by decide), hs0_nm]; exact hinv.leaves_ok j hj,
        by rw [hs0_nr 153 (by decide), hs0_nm, hs0_rm]; exact hinv.forest_inv,
        by rw [hs0_nr 135 (by decide), hs0_nm, hs0_rm]; exact hinv.counter_heap⟩
      · exact ⟨(hs0_nr 101 (by decide)).trans hinv.bases.hSlotIdx,
          (hs0_nr 102 (by decide)).trans hinv.bases.hhSlot1,
          (hs0_nr 103 (by decide)).trans hinv.bases.hdegH,
          (hs0_nr 104 (by decide)).trans hinv.bases.hheadH,
          (hs0_nr 105 (by decide)).trans hinv.bases.hnextH,
          (hs0_nr 106 (by decide)).trans hinv.bases.hprevH,
          (hs0_nr 107 (by decide)).trans hinv.bases.hedgeId,
          (hs0_nr 108 (by decide)).trans hinv.bases.hedgeU,
          (hs0_nr 109 (by decide)).trans hinv.bases.hedgeV,
          (hs0_nr 110 (by decide)).trans hinv.bases.hhalfIdx⟩
    obtain ⟨k1, hk1, htrace, H', halves', w', est', H_rem, selectedEdges, hrep⟩ :=
      sampledRepair_correct_with_charge K n m T η G S ω sJump H halves w liveBool ref u
        (degreeViolationScore ref η Δ) hK hg hm hw hη hdense hnp hω rfl hbranch.2
        hinv_sJ (by dsimp only [sJump]; rw [hs0_nr 136 (by decide), hs0_nm, hs0_rm]; exact hinv.degree_heap)
        (fun v _ _ => rfl)
    have hsJ_hist : sJump.history = s.history := rfl
    rw [hsJ_hist] at hk1 hrep
    have hentry : (onlineStep P n m 0 T η G true S ω)^[1+k0] s = sJump := by
      rw [Function.iterate_add_apply,Function.iterate_one,hs0_eq,hsJ]
    have htr := RepairDrawTrace.extend htrace (total := k1+(1+k0)) hentry le_rfl
    rw [hsJ_hist] at htr
    refine ⟨k1 + (1 + k0), by omega, H', halves', w', est', H_rem, selectedEdges, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, hs0_eq, hsJ]
    rcases hrep with ⟨hinv_fin, hwk_fin, hh1_fin, hh2_fin, hlen_fin, hout_fin, hmsg_fin,
      hperm_fin, hrem_fin, hsel_len, hedge, hsel_mem, hest_fin, shrink⟩
    exact ⟨hinv_fin, by rw [hwk_fin]; dsimp only [sJump, s0]; omega, hout_fin, hmsg_fin,
      hh1_fin, hh2_fin, hlen_fin, hperm_fin, hrem_fin, withDrawTrace_intro withTrace htr (sampledBatchPost_of_match withEdges hsel_len hedge), hsel_mem, hest_fin, by omega⟩
  | none =>
    rw [hcc] at hbranch
    cases hdc : degreeChoice η Δ ref with
    | some u =>
      rw [hdc] at hbranch
      have hpc542 : s0.machine.pc = 542 := by change 532 + _ = 542; rw [hbranch.1]
      have hget542 : P[542]? = some (.core (.jump 544)) := by
        dsimp only [P]
        rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
          heapInitFront_nil_length]
        simp [sampledLoopTail, repairChoiceCode]
      let sJump : InteractionState := { s0 with machine := { s0.machine with pc := 544 }, work := s0.work + 1 }
      have hsJ : onlineStep P n m 0 T η G true S ω s0 = sJump := by
        simp [P, onlineStep, hs0_hh, hs0_hd, hpc542, hget542, arithmeticStep, sJump]
      have hinv_sJ : SampledLoopCore K n m T η G { sJump with machine := { sJump.machine with pc := 532 } }
          H halves w liveBool ref := by
        dsimp only [sJump]
        refine ⟨rfl, hs0_hh, hinv.done_eq, hs0_inv, hinv.weights, ?_,
          hs0_ro, hinv.live_eq, hinv.live_sub, hinv.liveBool_hi, hinv.liveBool_spec,
          hinv.pending_empty, hinv.stopped_false, hinv.est_nonneg,
          ⟨(hs0_nr 119 (by decide)).trans hinv.dir_le.1,
           (hs0_nr 119 (by decide)).symm ▸ (hs0_nr 151 (by decide)).symm ▸ hinv.dir_le.2⟩,
          fun j hj => by rw [hs0_nr 119 (by decide), hs0_nr 151 (by decide), hs0_nm]; exact hinv.dir_map j hj,
          by rw [hs0_nr 120 (by decide), hs0_nr 151 (by decide)]; exact hinv.table_eq,
          (hs0_nr 0 (by decide)).trans hinv.nr0, (hs0_nr 100 (by decide)).trans hinv.nr100,
          (hs0_nr 111 (by decide)).trans hinv.nr111, (hs0_nr 112 (by decide)).trans hinv.nr112,
          (hs0_nr 113 (by decide)).trans hinv.nr113, (hs0_nr 114 (by decide)).trans hinv.nr114,
          by rw [hs0_nr 117 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr117,
          by rw [hs0_nr 118 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr118,
          by rw [hs0_nr 121 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr121,
          by rw [hs0_nr 122 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr122,
          (hs0_nr 133 (by decide)).trans hinv.nr133, (hs0_nr 134 (by decide)).trans hinv.nr134,
          by rw [hs0_nr 135 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr135,
          by rw [hs0_nr 136 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr136,
          by rw [hs0_nr 137 (by decide), hs0_nr 136 (by decide)]; exact hinv.nr137,
          by rw [hs0_nr 138 (by decide), hs0_nr 137 (by decide)]; exact hinv.nr138,
          by rw [hs0_nr 139 (by decide), hs0_nr 138 (by decide)]; exact hinv.nr139,
          by rw [hs0_nr 140 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr140,
          by rw [hs0_nr 141 (by decide), hs0_nr 136 (by decide)]; exact hinv.nr141,
          by rw [hs0_nr 153 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr153,
          by rw [hs0_nr 156 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr156,
          (hs0_rr 20 (by decide) (by decide)).trans hinv.rr20,
          (hs0_rr 131 (by decide) (by decide)).trans hinv.rr131,
          (hs0_rr 140 (by decide) (by decide)).trans hinv.rr140,
          (hs0_rr 141 (by decide) (by decide)).trans hinv.rr141,
          fun j hj => by rw [hs0_nr 151 (by decide), hs0_nr 153 (by decide), hs0_nm]; exact hinv.table_ptrs j hj,
          fun x hx => by rw [hs0_nr 118 (by decide), hs0_nm]; exact hinv.links_ok x hx,
          fun j hj => by rw [hs0_nr 117 (by decide), hs0_nr 121 (by decide), hs0_nm]; exact hinv.leaves_ok j hj,
          by rw [hs0_nr 153 (by decide), hs0_nm, hs0_rm]; exact hinv.forest_inv,
          by rw [hs0_nr 135 (by decide), hs0_nm, hs0_rm]; exact hinv.counter_heap⟩
        · exact ⟨(hs0_nr 101 (by decide)).trans hinv.bases.hSlotIdx,
            (hs0_nr 102 (by decide)).trans hinv.bases.hhSlot1,
            (hs0_nr 103 (by decide)).trans hinv.bases.hdegH,
            (hs0_nr 104 (by decide)).trans hinv.bases.hheadH,
            (hs0_nr 105 (by decide)).trans hinv.bases.hnextH,
            (hs0_nr 106 (by decide)).trans hinv.bases.hprevH,
            (hs0_nr 107 (by decide)).trans hinv.bases.hedgeId,
            (hs0_nr 108 (by decide)).trans hinv.bases.hedgeU,
            (hs0_nr 109 (by decide)).trans hinv.bases.hedgeV,
            (hs0_nr 110 (by decide)).trans hinv.bases.hhalfIdx⟩
      obtain ⟨k1, hk1, htrace, H', halves', w', est', H_rem, selectedEdges, hrep⟩ :=
        sampledRepair_correct_with_charge K n m T η G S ω sJump H halves w liveBool ref u
          (degreeViolationScore ref η Δ) hK hg hm hw hη hdense hnp hω rfl hbranch.2
          hinv_sJ (by dsimp only [sJump]; rw [hs0_nr 136 (by decide), hs0_nm, hs0_rm]; exact hinv.degree_heap)
          (fun v _ _ => rfl)
      have hsJ_hist : sJump.history = s.history := rfl
      rw [hsJ_hist] at hk1 hrep
      have hentry : (onlineStep P n m 0 T η G true S ω)^[1+k0] s = sJump := by
        rw [Function.iterate_add_apply,Function.iterate_one,hs0_eq,hsJ]
      have htr := RepairDrawTrace.extend htrace (total := k1+(1+k0)) hentry le_rfl
      rw [hsJ_hist] at htr
      refine ⟨k1 + (1 + k0), by omega, H', halves', w', est', H_rem, selectedEdges, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, hs0_eq, hsJ]
      rcases hrep with ⟨hinv_fin, hwk_fin, hh1_fin, hh2_fin, hlen_fin, hout_fin, hmsg_fin,
        hperm_fin, hrem_fin, hsel_len, hedge, hsel_mem, hest_fin, shrink⟩
      exact ⟨hinv_fin, by rw [hwk_fin]; dsimp only [sJump, s0]; omega, hout_fin, hmsg_fin,
        hh1_fin, hh2_fin, hlen_fin, hperm_fin, hrem_fin, withDrawTrace_intro withTrace htr (sampledBatchPost_of_match withEdges hsel_len hedge), hsel_mem, hest_fin, by omega⟩
    | none =>
      rw [hdc] at hbranch
      have hpc543 : s0.machine.pc = 543 := by change 532 + _ = 543; rw [hbranch]
      have hget543 : P[543]? = some (.core (.jump 1270)) := by
        dsimp only [P]
        rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
          heapInitFront_nil_length]
        simp [sampledLoopTail, repairChoiceCode]
      let sY : InteractionState := { s0 with machine := { s0.machine with pc := 1270 }, work := s0.work + 1 }
      have hsY_eq : onlineStep P n m 0 T η G true S ω s0 = sY := by
        simp [P, onlineStep, hs0_hh, hs0_hd, hpc543, hget543, arithmeticStep, sY]
      have hyield_get : P[1270]? = some .yield := by
        dsimp only [P]
        rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
          heapInitFront_nil_length]
        have hrlen : repairSubroutine.length = 726 := repairSubroutine_length
        simp [sampledLoopTail, repairChoiceCode, hrlen, yieldSubroutine]
      have hro_Y : readOutput sY.machine = ref.H := by
        dsimp only [sY]
        exact hs0_ro
      have hnext_eq : onlineStep P n m 0 T η G true S ω sY =
          (let H_out := readOutput sY.machine
           let outs := sY.outputs ++ [⟨sY.G, H_out, sY.work + 1⟩]
           let hist : History :=
             (sY.history.1 ++ [sY.work + 1, H_out.length] ++ H_out.flatMap (fun e => [e.id, e.u, e.v]),
              sY.history.2.1 ++ H_out.map Edge.weight, sY.history.2.2)
           if T + 1 ≤ outs.length then
             { sY with machine := { sY.machine with pc := 1271 }, history := hist, outputs := outs, work := sY.work + 1, done := true }
           else match deliver n m 0 true sY.G (S hist) with
           | none => { sY with machine := { sY.machine with pc := 1271 }, history := hist, outputs := outs, work := sY.work + 1, done := true }
           | some G' => { sY with machine := { sY.machine with pc := 1271 }, G := G', message := S hist, outputs := outs, work := sY.work + 1, history := (hist.1 ++ (S hist).1, hist.2.1 ++ (S hist).2, hist.2.2) }) := by
        have hsY_hh : sY.machine.halted = false := hh0
        have hsY_hd : sY.done = false := hinv.done_eq
        have hsY_pc : sY.machine.pc = 1270 := rfl
        unfold onlineStep
        dsimp only
        rw [if_neg (by simp [hsY_hd, hsY_hh]), hsY_pc, hyield_get]
        rfl
      let snap : Snapshot := ⟨sY.G, readOutput sY.machine, sY.work + 1⟩
      have hyG : sY.G = ref.live := hinv.live_eq
      have hys : sY.outputs = s.outputs := rfl
      have hnext := hnext_eq
      dsimp only at hnext
      change onlineStep P n m 0 T η G true S ω sY =
        (if T + 1 ≤ (sY.outputs ++ [snap]).length then _
         else match deliver n m 0 true sY.G (S (queryPacket sY)) with
         | none => _
         | some _ => _) at hnext
      refine ⟨1 + k0, by omega, ?_⟩
      have hsY_it : (onlineStep P n m 0 T η G true S ω)^[1 + k0] s = sY := by
        rw [Function.iterate_add_apply, Function.iterate_one, hs0_eq, hsY_eq]
      rw [hsY_it]
      refine ⟨by simp [sY, s0]; omega, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · rw [hnext]
        split
        · change sY.outputs ++ [snap] = _
          simp only [hys, snap, hyG, hro_Y]
        · split <;> change sY.outputs ++ [snap] = _ <;> simp only [hys, snap, hyG, hro_Y]
      · split_ifs with hstop
        · rw [hnext]
          split
          · rfl
          · rename_i ht
            have htime : ¬ T ≤ ref.deletions := by simpa [hys, houts] using ht
            rw [hyG, hstop.resolve_left htime]
        · push Not at hstop
          obtain ⟨hT_gt, hdel_ne⟩ := hstop
          obtain ⟨G', hdel⟩ := Option.ne_none_iff_exists'.mp hdel_ne
          have hdel_sY : deliver n m 0 true sY.G (S (queryPacket sY)) = some G' := by
            simpa [sY, s0, hinv.live_eq] using hdel
          have hmsg_shape : ∃ id, S (queryPacket sY) = ([1, id], []) ∧
              (∃ e ∈ ref.live, e.id = id) ∧ G' = ref.live.filter (fun x => decide (x.id ≠ id)) := by
            exact deliver_dec_some hdel
          obtain ⟨id, hS_eq, ⟨e, he_mem, hid⟩, rfl⟩ := hmsg_shape
          have he_sub := (filter_getD_sublist G liveBool).subset (hinv.live_sub ▸ he_mem)
          have hvg_e := hg.2 e he_sub
          have he_live : e ∈ ((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) :=
            hinv.live_sub ▸ he_mem
          rw [List.mem_map] at he_live
          obtain ⟨idx, hidx_mem, hidx_eq⟩ := he_live
          obtain ⟨hidx_range, hidx_live⟩ := List.mem_filter.mp hidx_mem
          have hidx_lt : idx < G.length := List.mem_range.mp hidx_range
          have hG_idx : G[idx] = e := by simpa [List.getD_eq_getElem?_getD, hidx_lt] using hidx_eq
          refine ⟨id, idx, e, hvg_e.1, hS_eq, he_mem, hid, hidx_lt, hG_idx, hidx_live, ?_⟩
          let next := onlineStep P n m 0 T η G true S ω sY
          have hnext_run : next = { sY with
              machine := { sY.machine with pc := 1271 }
              G := ref.live.filter (fun x => decide (x.id ≠ id))
              message := ([1, id], [])
              outputs := sY.outputs ++ [⟨ref.live, ref.H, sY.work + 1⟩]
              work := sY.work + 1
              history := ((queryPacket sY).1 ++ [1, id], (queryPacket sY).2.1, (queryPacket sY).2.2) } := by
            rw [show next = onlineStep P n m 0 T η G true S ω sY from rfl, hnext, if_neg (by simpa [hys, houts] using hT_gt), hdel_sY]
            change { sY with machine := { sY.machine with pc := 1271 }, G := _, message := S (queryPacket sY), outputs := sY.outputs ++ [snap], work := sY.work + 1, history := ((queryPacket sY).1 ++ (S (queryPacket sY)).1, (queryPacket sY).2.1 ++ (S (queryPacket sY)).2, (queryPacket sY).2.2) } = _
            simp only [hS_eq, snap, hyG, hro_Y, List.append_nil]
          -- Phase Y1: onlineDeletion (1271 -> 1305)
          let table := s.machine.nr 151
          let leaf := table + n
          let dense := leaf + stride
          let links := dense + m
          let arena := links + stride
          let counterHeapBase := arena + n * stride
          let degreeHeapBase := counterHeapBase + stride
          let bu := vertexTreeBase arena d e.u
          let bv := vertexTreeBase arena d e.v
          let luv := width + idx
          let pu := heapUpdatePath luv
          have hluv_lo : width ≤ luv := by dsimp [luv]; omega
          have hluv_hi : luv < width * 2 := by dsimp [luv]; omega
          have hpu_ne : pu ≠ [] := List.ne_nil_of_mem (heapUpdatePath_head ((Nat.two_pow_pos d).trans_le hluv_lo))
          have hpu_nd : pu.Nodup := heapUpdatePath_nodup luv
          have hArena : s.machine.nr 153 = arena := hinv.nr153
          have hDis := canonicalSampledBases_disjoint n m
          obtain ⟨h119_eq, h119_le⟩ := hinv.dir_le
          have hdisj : DisjointSampledBases b := hDis
          have hactive (v : ℕ) (hv : e.u = v ∨ e.v = v) :
              incidentForestMask G d liveBool v luv = true := by
            simp [incidentForestMask, luv, width, hidx_lt, hidx_live, List.getD_eq_getElem?_getD, hG_idx, hv]
          have hparents (v : ℕ) (hv : v < n) (he : e.u = v ∨ e.v = v)
              (x : ℕ) (hx : x ∈ pu) :
              next.machine.nm (vertexTreeBase arena d v + x) = x / 2 := by
            rw [hnext_run]
            change s0.machine.nm _ = _
            rw [hs0_nm, ← hArena]
            exact hinv.forest_inv.parents v hv luv hluv_lo hluv_hi (hactive v he) x hx
          have hparU := hparents e.u hvg_e.1 (Or.inl rfl)
          have hparV := hparents e.v hvg_e.2.1 (Or.inr rfl)
          have hpu_chainU := heapUpdatePath_chain next.machine.nm bu luv hparU
          have hpu_chainV := heapUpdatePath_chain next.machine.nm bv luv hparV
          have hmark (v : ℕ) (hv : e.u = v ∨ e.v = v) :
              MarksActiveAncestors (incidentForestMask G d liveBool v) luv pu d 1 :=
            heapUpdatePath_marks _ luv d 1 1 (hactive v hv)
              (by decide) le_rfl (by decide) (by simpa using hluv_lo) (by simpa using hluv_hi)
          have hmarkU := hmark e.u (Or.inl rfl)
          have hmarkV := hmark e.v (Or.inr rfl)
          let aY : InteractionState := { next with machine := { next.machine with pc := 0 } }
          have haY_nm : aY.machine.nm = s.machine.nm := by change next.machine.nm = _; rw [hnext_run]; exact hs0_nm
          have haY_rm : aY.machine.rm = s.machine.rm := by change next.machine.rm = _; rw [hnext_run]; exact hs0_rm
          have haY_nr (r : ℕ) (h10n : r ≠ 10) : aY.machine.nr r = s.machine.nr r := by
            change next.machine.nr r = _
            rw [hnext_run]; exact hs0_nr r h10n
          have hbu : vertexTreeBase (s.machine.nr 153) d e.u = bu := by rw [hArena]
          have hbv : vertexTreeBase (s.machine.nr 153) d e.v = bv := by rw [hArena]
          let kd := 6 * (pu.length + pu.length) + 22
          have hdel_ok := onlineDeletion_full [] n m T η G S ω aY id idx e.u e.v bu bv luv luv d d
            pu pu (incidentForestMask G d liveBool e.u) (incidentForestMask G d liveBool e.v)
            rfl (by change next.machine.halted = false; rw [hnext_run]; exact hh0) (by change next.done = false; rw [hnext_run]; exact hinv.done_eq)
            ((haY_nr 0 (by decide)).trans hinv.nr0) (by change next.message = _; rw [hnext_run])
            (by rw [haY_nr 119 (by decide), haY_nm, ← hid, ← hG_idx]; exact (hinv.dir_map idx hidx_lt).1)
            (by rw [haY_nr 108 (by decide), haY_nm, hinv.bases.hedgeU, ← hG_idx]; exact (hinv.inv.edge_tables idx hidx_lt).2.1)
            (by rw [haY_nr 109 (by decide), haY_nm, hinv.bases.hedgeV, ← hG_idx]; exact (hinv.inv.edge_tables idx hidx_lt).2.2.1)
            (by rw [haY_nr 120 (by decide), haY_nm, hinv.table_eq, ← hbu]; exact hinv.table_ptrs e.u hvg_e.1)
            (by rw [haY_nr 120 (by decide), haY_nm, hinv.table_eq, ← hbv]; exact hinv.table_ptrs e.v hvg_e.2.1)
            (by rw [haY_nr 121 (by decide), haY_nm]; exact (hinv.leaves_ok idx hidx_lt).2)
            (by rw [haY_nr 122 (by decide), haY_nm, hinv.nr122, ← hinv.nr121]; exact (hinv.leaves_ok idx hidx_lt).2)
            hpu_ne hpu_ne hpu_nd hpu_nd hpu_chainU hpu_chainV
            hparU hparV
            (by rw [haY_rm, ← hbu]; exact hinv.forest_inv.tree e.u hvg_e.1)
            (by rw [haY_rm, ← hbv]; exact hinv.forest_inv.tree e.v hvg_e.2.1)
            hmarkU hmarkV
            (fun x hx y _ => vertexTreeBase_separate hvg_e.2.2.1 hx ((heapUpdatePath_le (by assumption)).trans_lt hluv_hi))
            (fun x hx y _ => vertexTreeBase_separate hvg_e.2.2.1.symm hx ((heapUpdatePath_le (by assumption)).trans_lt hluv_hi))
          obtain ⟨hkd, pc_d, hh_d, hd_d, nm_d, wk_d, hist_d, G_d, msg_d, out_d,
            htU_d, htV_d, rm_d, d_0, d_10, d_11, d_100, d_rr⟩ := hdel_ok
          have hkd_bd : kd ≤ 6 * (2 * (d + 1)) + 22 := by
            have hll : luv.log2 ≤ d := by
              rw [Nat.log2_eq_log_two]
              have : luv < 2 ^ (d + 1) := by simpa [pow_succ, width] using hluv_hi
              exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by dsimp [luv]; omega)).mpr this)
            omega
          let before1271 : OnlineProgram :=
            heapInitFront K [] ++ repairChoiceCode.map (OnlineInstruction.core ∘ relocateArithmetic 532) ++
            [.core (.jump 544), .core (.jump 544), .core (.jump 1270)] ++ repairSubroutine ++ [.yield]
          let suffix1271 : OnlineProgram :=
            [.core (.natAdd 150 10 0), .core (.natAdd 21 11 0)] ++
            degreeVertexUpdateCode.map (OnlineInstruction.core ∘ relocateArithmetic 1307) ++
            [.core (.natAdd 10 150 0), .core (.jump 544)]
          have hlen1271 : before1271.length = 1271 := by
            simp [before1271, heapInitFront_nil_length, repairChoiceCode, repairSubroutine_length]
          have hP1271 : before1271 ++ (onlineDeletion []).map (OnlinePlacement.relocateOnline 1271) ++ suffix1271 = P := by
            simp [before1271, suffix1271, P, sampledRefreshProgram_split_tail, sampledLoopTail,
              yieldSubroutine, List.append_assoc]
          have hpl_d := OnlinePlacement.iterate_of_running before1271 (onlineDeletion []) suffix1271
            n m 0 T kd η G true S ω aY hh_d
          dsimp only at hpl_d
          rw [hlen1271, hP1271] at hpl_d
          have hst_d : { aY with machine := arithmeticAt 1271 aY.machine } = next := by
            simp [aY, next, hnext_run, arithmeticAt]
          rw [hst_d] at hpl_d
          let tD := { (onlineStep (onlineDeletion []) n m 0 T η G true S ω)^[kd] aY with
            machine := arithmeticAt 1271 ((onlineStep (onlineDeletion []) n m 0 T η G true S ω)^[kd] aY).machine }
          have htD_step : (onlineStep P n m 0 T η G true S ω)^[kd] next = tD := hpl_d
          have htD_pc : tD.machine.pc = 1305 := by change 1271 + _ = 1305; rw [pc_d]
          -- Phase Y2: [natAdd 150 10 0, natAdd 21 11 0] (1305 -> 1307), degreeVertexUpdateCode (1307 -> 1369),
          -- [natAdd 10 150 0, jump 544] (1369 -> 544)
          have htD_nm : tD.machine.nm = s.machine.nm := nm_d.trans haY_nm
          have htD_hh : tD.machine.halted = false := hh_d
          have htD_hd : tD.done = false := hd_d
          have htD_0 : tD.machine.nr 0 = 0 := d_0
          have htD_10 : tD.machine.nr 10 = e.u := d_10
          have htD_11 : tD.machine.nr 11 = e.v := d_11
          have htD_rr (r : ℕ) (h70 : r ≠ 70) (h71 : r ≠ 71) (h80 : r ≠ 80) (h81 : r ≠ 81) :
              tD.machine.rr r = s.machine.rr r := by
            change ((onlineStep (onlineDeletion []) n m 0 T η G true S ω)^[kd] aY).machine.rr r = _
            rw [d_rr r h70 h71]
            change next.machine.rr r = _
            rw [hnext_run]
            exact hs0_rr r h80 h81
          have htD_frame (addr : ℕ) (hU : ∀ y ∈ pu, addr ≠ bu + y)
              (hV : ∀ y ∈ pu, addr ≠ bv + y) : tD.machine.rm addr = s.machine.rm addr :=
            (rm_d addr hU hV).trans (congrFun haY_rm addr)
          let liveBool' := Function.update liveBool idx false
          let live' := ref.live.filter (fun x => decide (x.id ≠ id))
          have hlive'_sub_eq : live' = ((List.range G.length).filter liveBool').map (fun j => G.getD j ⟨0, 0, 0, 0⟩) := by
            dsimp only [live', liveBool']
            rw [filter_liveBool_erase G liveBool idx id hg.1 hidx_lt (by simp [hG_idx, hid]), hinv.live_sub]
          have hforest : IncidentForestInv n arena d (incidentForestMask G d liveBool) s.machine.nm s.machine.rm := hArena ▸ hinv.forest_inv
          have htD_forest : IncidentForestInv n arena d (incidentForestMask G d liveBool') tD.machine.nm tD.machine.rm := by
            rw [htD_nm]
            apply hforest.after_delete_edge hidx_lt (by simpa only [hG_idx] using hvg_e.2.2.1) (hidx_lt.trans_le hcap_G)
            · rw [hG_idx]; exact htU_d
            · rw [hG_idx]; exact htV_d
            · simpa only [hG_idx] using htD_frame
          have h135 : s.machine.nr 135 = counterHeapBase := hinv.nr135
          have h136 : s.machine.nr 136 = degreeHeapBase := hinv.nr136.trans (by rw [h135])
          have h118 : s.machine.nr 118 = links := hinv.nr118
          have hEnd (v : ℕ) (hv : v < n) : vertexTreeBase arena d v + 2^(d+1) ≤ counterHeapBase :=
            vertexTreeBase_end_le arena d n v hv
          have hsep (v : ℕ) (hv : v < n) (addr : ℕ) (ha : counterHeapBase ≤ addr) (y : ℕ) (hy : y ∈ pu) :
              addr ≠ vertexTreeBase arena d v + y := by
            have hb := hEnd v hv
            have hy' : y < 2^(d+1) := (heapUpdatePath_le hy).trans_lt (by simpa [width, pow_succ] using hluv_hi)
            omega
          -- Execute [natAdd 150 10 0, natAdd 21 11 0] (2 steps)
          let before1305 : OnlineProgram := before1271 ++ (onlineDeletion []).map (OnlinePlacement.relocateOnline 1271)
          have hlen1305 : before1305.length = 1305 := by
            have hod : (onlineDeletion []).length = 34 := by
              simp [onlineDeletion, placedOnlineBlock, deletionLookup, deleteEndpointPaths, rankUpdateKernel]
            simp [before1305, hlen1271, hod]
          have hP1305 : P = before1305 ++ [.core (.natAdd 150 10 0), .core (.natAdd 21 11 0)] ++
              (degreeVertexUpdateCode.map (OnlineInstruction.core ∘ relocateArithmetic 1307) ++
                [.core (.natAdd 10 150 0), .core (.jump 544)]) := by
            simpa only [before1305, suffix1271, List.append_assoc] using hP1271.symm
          have hg1305 : P[1305]? = some (.core (.natAdd 150 10 0)) := by
            rw [hP1305, List.append_assoc, List.getElem?_append_right (by omega), hlen1305]; simp
          have hg1306 : P[1306]? = some (.core (.natAdd 21 11 0)) := by
            rw [hP1305, List.append_assoc, List.getElem?_append_right (by omega), hlen1305]; simp
          let tD1 : InteractionState :=
            { tD with machine := { tD.machine with pc := 1307, nr := Function.update (Function.update tD.machine.nr 150 e.u) 21 e.v }, work := tD.work + 2 }
          have htD1_step : (onlineStep P n m 0 T η G true S ω)^[2] tD = tD1 := by
            simp [Function.iterate_succ_apply', onlineStep, htD_hh, htD_hd, htD_pc, hg1305, hg1306,
              arithmeticStep, htD_0, htD_10, htD_11, tD1]
          -- Run degreeVertexUpdateCode (1307 -> 1369)
          let aD1 : ArithmeticState := { tD1.machine with pc := 0 }
          let vFin : Fin n := ⟨e.v, hvg_e.2.1⟩
          let degG_v := degree n live' vFin
          let degH_v := degree n ref.H vFin
          have haD1_nr (r : ℕ) (h150 : r ≠ 150) (h21 : r ≠ 21) : aD1.nr r = tD.machine.nr r := by
            change (Function.update (Function.update tD.machine.nr 150 e.u) 21 e.v) r = _
            simp [h150, h21]
          have haD1_100 (r : ℕ) (hr : 100 ≤ r) (h150 : r ≠ 150) : aD1.nr r = s.machine.nr r := by
            rw [haD1_nr r h150 (by omega)]
            exact (d_100 r hr).trans (haY_nr r (by omega))
          have haD1_nm : aD1.nm = s.machine.nm := by exact htD_nm
          have haD1_degG : aD1.rm (aD1.nm (table + vFin.val) + 1) = degG_v := by
            rw [haD1_nm, hinv.table_ptrs vFin.val vFin.isLt, hArena]
            exact activeLeaves_live_degree n d G live' liveBool' aD1.rm (vertexTreeBase arena d vFin.val)
              hg hw hcap_G hlive'_sub_eq (hlive'_sub_eq ▸ filter_getD_sublist G liveBool') vFin
              (htD_forest.tree vFin.val vFin.isLt)
          have haD1_count : aD1.nm (b.degHBase + vFin.val) < 2 ^ (d + 1) ∧
              (aD1.nm (b.degHBase + vFin.val) : ℝ) * p⁻¹ = degH_v := by
            rw [haD1_nm, hinv.inv.deg_eq vFin.val vFin.isLt]
            have hbd := halves_length_lt_pow hinv.inv vFin
            refine ⟨by change (halves vFin.val).length ≤ 2 * m at hbd; rw [pow_succ']; change m < 2^d at hcap_m; omega, ?_⟩
            rw [← hinv.inv.deg_eq vFin.val vFin.isLt,
              ← packed_sampled_degree b G H halves w s.machine vFin p⁻¹ hinv.inv hinv.weights, hinv.ro_eq]
            rfl
          have haD1_heap : MaxHeapInv n width degreeHeapBase (degreeViolationScore ref η Δ) aD1.nm aD1.rm := by
            rw [haD1_nm]
            intro j hj
            have ha : counterHeapBase ≤ degreeHeapBase + j := by dsimp [degreeHeapBase]; omega
            change tD.machine.rm _ = _ ∧ s.machine.nm _ = _
            rw [htD_frame _ (hsep _ hvg_e.1 _ ha) (hsep _ hvg_e.2.1 _ ha), ← h136]
            exact hinv.degree_heap j hj
          have hd_v := degreeVertexUpdateCode_correct aD1 d b.degHBase links table degreeHeapBase p⁻¹ (η * Δ / 2)
            degH_v degG_v vFin (degreeViolationScore ref η Δ) rfl hh_d hle_n
            ((haD1_nr 0 (by decide) (by decide)).trans d_0)
            (by simp [aD1, tD1, vFin])
            ((haD1_100 103 (by decide) (by decide)).trans hinv.bases.hdegH)
            ((haD1_100 113 (by decide) (by decide)).trans hinv.nr113)
            ((haD1_100 114 (by decide) (by decide)).trans hinv.nr114)
            ((haD1_100 118 (by decide) (by decide)).trans h118)
            ((haD1_100 120 (by decide) (by decide)).trans hinv.table_eq)
            ((haD1_100 133 (by decide) (by decide)).trans hinv.nr133)
            ((haD1_100 136 (by decide) (by decide)).trans h136)
            ((htD_rr 20 (by decide) (by decide) (by decide) (by decide)).trans hinv.rr20)
            ((htD_rr 141 (by decide) (by decide) (by decide) (by decide)).trans hinv.rr141)
            haD1_count haD1_degG
            (fun x hx => by rw [haD1_nm, ← h118]; exact hinv.links_ok x hx)
            (by dsimp [degreeHeapBase, counterHeapBase, arena, stride, width]; omega)
            haD1_heap
          obtain ⟨kv, hkv, pcv, hhv, hheap_v, nrv, rrv, hframe_v⟩ := hd_v
          let before1307 := before1305 ++ [.core (.natAdd 150 10 0), .core (.natAdd 21 11 0)]
          let suffix1307 : OnlineProgram := [.core (.natAdd 10 150 0), .core (.jump 544)]
          have hlen1307 : before1307.length = 1307 := by simp [before1307, hlen1305]
          have hP1307 : placedOnlineBlock before1307 degreeVertexUpdateCode suffix1307 = P := by
            rw [hP1305]; simp [placedOnlineBlock, before1307, suffix1307, hlen1305, List.append_assoc]
          have hpl_v := placed_online_iterate before1307 suffix1307 degreeVertexUpdateCode n m 0 T kv η G true S ω tD1 aD1 hd_d hhv
          rw [hP1307, hlen1307, arithmeticAt_pc_zero_eq 1307 tD1.machine rfl] at hpl_v
          let mV := (arithmeticStep degreeVertexUpdateCode)^[kv] aD1
          let tV : InteractionState := { tD1 with machine := arithmeticAt 1307 mV, work := tD1.work + kv }
          have htV_step : (onlineStep P n m 0 T η G true S ω)^[kv] tD1 = tV := hpl_v
          have htV_pc : tV.machine.pc = 1369 := by change 1307 + mV.pc = 1369; rw [pcv]
          -- Final 2 steps: [natAdd 10 150 0, jump 544]
          have h163 : P = (before1307 ++ degreeVertexUpdateCode.map
              (OnlineInstruction.core ∘ relocateArithmetic 1307)) ++ suffix1307 := by
            simpa only [placedOnlineBlock, hlen1307, List.append_assoc] using hP1307.symm
          have hlast : (before1307 ++ degreeVertexUpdateCode.map
              (OnlineInstruction.core ∘ relocateArithmetic 1307)).length = 1369 := by
            simp [hlen1307, degreeVertexUpdateCode_length]
          have hg1369 : P[1369]? = some (.core (.natAdd 10 150 0)) := by
            rw [h163, List.getElem?_append_right (by omega), hlast]; rfl
          have hg1370 : P[1370]? = some (.core (.jump 544)) := by
            rw [h163, List.getElem?_append_right (by omega), hlast]; rfl
          have htV_hh : tV.machine.halted = false := hhv
          have htV_hd : tV.done = false := hd_d
          have htV_0 : tV.machine.nr 0 = 0 := (nrv 0 (Or.inl (by decide)) (by decide)).trans ((haD1_nr 0 (by decide) (by decide)).trans d_0)
          have htV_150 : tV.machine.nr 150 = e.u := (nrv 150 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans (by simp [aD1, tD1])
          let sR : InteractionState :=
            { tV with machine := { tV.machine with pc := 544, nr := Function.update tV.machine.nr 10 e.u }, work := tV.work + 2 }
          have hsR_step : (onlineStep P n m 0 T η G true S ω)^[2] tV = sR := by
            simp [Function.iterate_succ_apply', onlineStep, htV_hh, htV_hd, htV_pc, hg1369, hg1370,
              arithmeticStep, htV_0, htV_150, sR]
          -- Build `SampledLoopInv` at `sR` (at PC 532) for `ref_mid` and call `repairSubroutine_correct`
          let uFin : Fin n := ⟨e.u, hvg_e.1⟩
          let ref_mid := { ref with live := live', deletions := ref.deletions + 1 }
          let score_mid := Function.update (degreeViolationScore ref η Δ) vFin
            (if η * Δ / 2 < |degH_v - degG_v| then (1 : ℝ) else 0)
          have hsR_nr100 (r : ℕ) (hr : 100 ≤ r) (h150 : r ≠ 150) : sR.machine.nr r = s.machine.nr r := by
            change (Function.update tV.machine.nr 10 e.u) r = s.machine.nr r
            rw [Function.update_of_ne (by omega)]
            exact (nrv r (Or.inr ⟨by omega, Or.inr (by omega)⟩) (by omega)).trans (haD1_100 r hr h150)
          have hsR_rr (r : ℕ) (h60 : r ≠ 60) (h61 : r ≠ 61) (h62 : r ≠ 62) (h63 : r ≠ 63)
              (h64 : r ≠ 64) (h70 : r ≠ 70) (h71 : r ≠ 71) (h80 : r ≠ 80) (h81 : r ≠ 81) :
              sR.machine.rr r = s.machine.rr r := by
            exact (rrv r h60 h61 h62 h63 h64 h80 h81).trans (htD_rr r h70 h71 h80 h81)
          have hsR_nm_below (addr : ℕ) (ha : addr < degreeHeapBase) : sR.machine.nm addr = s.machine.nm addr := by
            change mV.nm addr = s.machine.nm addr
            rw [(hframe_v addr (Or.inl ha)).1, haD1_nm]
          change s.machine.nr 119 = b.halfEdgeIdxBase + 2*m+n+1 at h119_eq
          change s.machine.nr 119 ≤ table at h119_le
          have hTab : b.halfEdgeIdxBase + (2*m+1) ≤ table := by omega
          have hmTab : m ≤ table := by omega
          have htArena : table ≤ arena := by dsimp [arena, links, dense, leaf]; omega
          have haCounter : arena ≤ counterHeapBase := Nat.le_add_right _ _
          have hcDeg : counterHeapBase ≤ degreeHeapBase := Nat.le_add_right _ _
          have hsR_inv : SampledGraphInv b G H halves w sR.machine.nm sR.machine.rm := by
            apply sampledGraphInv_congr_below hdisj hinv.inv
            · intro addr ha
              change addr < b.halfEdgeIdxBase + (2*m+1) at ha
              exact hsR_nm_below addr (ha.trans_le (hTab.trans (htArena.trans (haCounter.trans hcDeg))))
            · intro addr ha
              change addr < m at ha
              have hlt := ha.trans_le (hmTab.trans htArena)
              change mV.rm addr = _
              rw [(hframe_v addr (Or.inl (hlt.trans_le (haCounter.trans hcDeg)))).2]
              exact htD_frame addr (fun y _ => by dsimp [bu, vertexTreeBase]; omega)
                (fun y _ => by dsimp [bv, vertexTreeBase]; omega)
          have hsR_ro : readOutput sR.machine = ref.H := by
            rw [sampledGraph_readOutput hsR_inv, ← sampledGraph_readOutput hinv.inv, hinv.ro_eq]
          have hinv_sR : SampledLoopCore K n m T η G { sR with machine := { sR.machine with pc := 532 } }
              H halves w liveBool' ref_mid := by
            refine ⟨rfl, hhv, hd_d, hsR_inv, hinv.weights, ?_, hsR_ro, ?_, hlive'_sub_eq, ?_, ?_,
              hinv.pending_empty, hinv.stopped_false, hinv.est_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact ⟨(hsR_nr100 101 (by decide) (by decide)).trans hinv.bases.hSlotIdx,
                (hsR_nr100 102 (by decide) (by decide)).trans hinv.bases.hhSlot1,
                (hsR_nr100 103 (by decide) (by decide)).trans hinv.bases.hdegH,
                (hsR_nr100 104 (by decide) (by decide)).trans hinv.bases.hheadH,
                (hsR_nr100 105 (by decide) (by decide)).trans hinv.bases.hnextH,
                (hsR_nr100 106 (by decide) (by decide)).trans hinv.bases.hprevH,
                (hsR_nr100 107 (by decide) (by decide)).trans hinv.bases.hedgeId,
                (hsR_nr100 108 (by decide) (by decide)).trans hinv.bases.hedgeU,
                (hsR_nr100 109 (by decide) (by decide)).trans hinv.bases.hedgeV,
                (hsR_nr100 110 (by decide) (by decide)).trans hinv.bases.hhalfIdx⟩
            · have hgD : tD.G = next.G := G_d
              change tD.G = live'
              rw [hgD, hnext_run]
            · intro j hj
              change Function.update liveBool idx false j = false
              rw [Function.update_of_ne (by omega)]
              exact hinv.liveBool_hi j hj
            · intro j hj
              change Function.update liveBool idx false j = true ↔ G[j] ∈ ref.live.filter _
              by_cases hji : j = idx
              · subst j
                simp [hG_idx, hid]
              · rw [Function.update_of_ne hji, hinv.liveBool_spec j hj, List.mem_filter]
                simp only [decide_eq_true_eq]
                have hne : G[j].id ≠ id := by
                  intro heq
                  apply hji
                  apply (List.Nodup.getElem_inj_iff (i := j) (j := idx) hg.1 (hi := by simpa using hj) (hj := by simpa using hidx_lt)).mp
                  simpa [hG_idx, hid] using heq
                simp [hne]
            · constructor
              · exact (hsR_nr100 119 (by decide) (by decide)).trans hinv.dir_le.1
              · rw [hsR_nr100 119 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]
                exact hinv.dir_le.2
            · intro j hj
              rw [hsR_nr100 119 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide),
                  hsR_nm_below _ (by have := (hinv.dir_map j hj).2; dsimp [degreeHeapBase, counterHeapBase, arena, links, dense, leaf, table, stride, width] at this ⊢; omega)]
              exact hinv.dir_map j hj
            · rw [hsR_nr100 120 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.table_eq
            · change (Function.update tV.machine.nr 10 e.u) 0 = 0
              rw [Function.update_of_ne (by decide)]; exact htV_0
            · exact (hsR_nr100 100 (by decide) (by decide)).trans hinv.nr100
            · exact (hsR_nr100 111 (by decide) (by decide)).trans hinv.nr111
            · exact (hsR_nr100 112 (by decide) (by decide)).trans hinv.nr112
            · exact (hsR_nr100 113 (by decide) (by decide)).trans hinv.nr113
            · exact (hsR_nr100 114 (by decide) (by decide)).trans hinv.nr114
            · rw [hsR_nr100 117 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr117
            · rw [hsR_nr100 118 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr118
            · rw [hsR_nr100 121 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr121
            · rw [hsR_nr100 122 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr122
            · exact (hsR_nr100 133 (by decide) (by decide)).trans hinv.nr133
            · exact (hsR_nr100 134 (by decide) (by decide)).trans hinv.nr134
            · rw [hsR_nr100 135 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr135
            · rw [hsR_nr100 136 (by decide) (by decide), hsR_nr100 135 (by decide) (by decide)]; exact hinv.nr136
            · rw [hsR_nr100 137 (by decide) (by decide), hsR_nr100 136 (by decide) (by decide)]; exact hinv.nr137
            · rw [hsR_nr100 138 (by decide) (by decide), hsR_nr100 137 (by decide) (by decide)]; exact hinv.nr138
            · rw [hsR_nr100 139 (by decide) (by decide), hsR_nr100 138 (by decide) (by decide)]; exact hinv.nr139
            · rw [hsR_nr100 140 (by decide) (by decide), hsR_nr100 135 (by decide) (by decide)]; exact hinv.nr140
            · rw [hsR_nr100 141 (by decide) (by decide), hsR_nr100 136 (by decide) (by decide)]; exact hinv.nr141
            · rw [hsR_nr100 153 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr153
            · rw [hsR_nr100 156 (by decide) (by decide), hsR_nr100 135 (by decide) (by decide)]; exact hinv.nr156
            · exact (hsR_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv.rr20
            · exact (hsR_rr 131 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv.rr131
            · exact (hsR_rr 140 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv.rr140
            · exact (hsR_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv.rr141
            · intro j hj
              rw [hsR_nr100 151 (by decide) (by decide), hsR_nr100 153 (by decide) (by decide),
                  hsR_nm_below _ (by dsimp [table, degreeHeapBase, counterHeapBase, arena, links, dense, leaf, stride, width]; omega)]
              exact hinv.table_ptrs j hj
            · intro x hx
              rw [hsR_nr100 118 (by decide) (by decide)]
              apply (hsR_nm_below _ ?_).trans (hinv.links_ok x hx)
              rw [h118]
              apply lt_of_lt_of_le _ (haCounter.trans hcDeg)
              change x < width*2 at hx
              dsimp [arena, stride]; omega
            · intro j hj
              rw [hsR_nr100 117 (by decide) (by decide), hsR_nr100 121 (by decide) (by decide)]
              refine ⟨(hsR_nm_below _ ?_).trans (hinv.leaves_ok j hj).1,
                (hsR_nm_below _ ?_).trans (hinv.leaves_ok j hj).2⟩
              · apply lt_of_lt_of_le _ (haCounter.trans hcDeg)
                change s.machine.nr 117 + (width+j) < arena
                have h117 : s.machine.nr 117 = leaf := hinv.nr117
                rw [h117]; dsimp [arena, links, dense, stride]; omega
              · apply lt_of_lt_of_le _ (haCounter.trans hcDeg)
                have h121 : s.machine.nr 121 = dense := hinv.nr121
                rw [h121]; dsimp [arena, links]; omega
            · rw [hsR_nr100 153 (by decide) (by decide), hArena]
              have hbelow (v x : ℕ) (hv : v < n) (hx : x < width*2) :
                  vertexTreeBase arena d v + x < degreeHeapBase := by
                have hend := (hEnd v hv).trans hcDeg
                rw [pow_succ] at hend
                change x < 2^d*2 at hx
                omega
              constructor
              · intro w hw
                apply ValidActiveTree.of_agree_below d 1 (htD_forest.tree w hw)
                intro x hx
                exact (hframe_v _ (Or.inl (hbelow w x hw hx))).2
              · intro w hw l hlo hhi hact x hx
                change mV.nm _ = _
                rw [(hframe_v _ (Or.inl (hbelow w x hw ((heapUpdatePath_le hx).trans_lt hhi)))).1]
                exact htD_forest.parents w hw l hlo hhi hact x hx
            · rw [hsR_nr100 135 (by decide) (by decide), h135]
              intro j hj
              change j < 2*width at hj
              have hlt : counterHeapBase + j < degreeHeapBase := Nat.add_lt_add_left hj _
              change mV.rm _ = _ ∧ mV.nm _ = _
              rw [(hframe_v _ (Or.inl hlt)).1, (hframe_v _ (Or.inl hlt)).2]
              change tD.machine.rm _ = _ ∧ tD.machine.nm _ = _
              rw [htD_frame _ (hsep _ hvg_e.1 _ (Nat.le_add_right _ _))
                (hsep _ hvg_e.2.1 _ (Nat.le_add_right _ _)), htD_nm, ← h135]
              exact hinv.counter_heap j hj
          have hsR_heap_deg : MaxHeapInv n width (sR.machine.nr 136) score_mid sR.machine.nm sR.machine.rm := by
            rw [hsR_nr100 136 (by decide) (by decide)]
            change MaxHeapInv n width (s.machine.nr 136) score_mid mV.nm mV.rm
            rw [h136]
            exact hheap_v
          have hsR_cover : ∀ w : Fin n, w ≠ uFin →
              (∀ x ∈ halves uFin.val,
                let idx := sR.machine.nm (b.halfEdgeIdxBase + x)
                (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ w.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ w.val) →
              score_mid w = if η * Δ / 2 < |degree n ref_mid.H w - degree n ref_mid.live w| then 1 else 0 := by
            intro w hwu _
            by_cases hwv : w = vFin
            · subst hwv
              simp [score_mid, ref_mid, degH_v, degG_v]
            · simp only [score_mid, Function.update_of_ne hwv, degreeViolationScore, ref_mid]
              have hne_u : w.val ≠ e.u := fun heq => hwu (Fin.ext heq)
              have hne_v : w.val ≠ e.v := fun heq => hwv (Fin.ext heq)
              rw [degree_filter_id_ne_eq ref.live id e w he_mem
                (hinv.live_sub ▸ ((filter_getD_sublist G liveBool).map Edge.id).nodup hg.1)
                hid hne_u hne_v]
          have hsR_sR_hist : sR.history.2.2.length = s.history.2.2.length := by
            have hd_h := hist_d
            change tD.history = next.history at hd_h
            have hsR_h : sR.history = next.history := by
              exact hd_h
            rw [hsR_h, hnext_run]
            simp [sY, s0, queryPacket]
          obtain ⟨kr, hkr, htrace, H', halves', w', est', H_rem, selectedEdges, hrep⟩ :=
            sampledRepair_correct_with_charge K n m T η G S ω sR H halves w liveBool' ref_mid uFin
              score_mid hK hg hm hw hη hdense hnp hω rfl (by simp [sR, uFin])
              hinv_sR hsR_heap_deg hsR_cover
          refine ⟨kr + (2 + (kv + (2 + kd))), by
            simp only [hsR_sR_hist, ref_mid, live', uFin, d, ne_eq, decide_not] at hkr hkv hkd_bd ⊢
            omega, H', halves', w', est', H_rem, selectedEdges, ?_⟩
          have htot : (onlineStep P n m 0 T η G true S ω)^[kr + (2 + (kv + (2 + kd)))] next =
              (onlineStep P n m 0 T η G true S ω)^[kr] sR := by
            iterate 4 rw [Function.iterate_add_apply]
            rw [htD_step, htD1_step, htV_step, hsR_step]
          have hsRentry : (onlineStep P n m 0 T η G true S ω)^[2+(kv+(2+kd))] next = sR := by
            iterate 3 rw [Function.iterate_add_apply]
            rw [htD_step,htD1_step,htV_step,hsR_step]
          have htr := RepairDrawTrace.extend htrace (total := kr+(2+(kv+(2+kd)))) hsRentry le_rfl
          rw [htot]
          have hsR_work : sR.work = next.work + (2 + (kv + (2 + kd))) := by
            change tV.work + 2 = _
            change tD1.work + kv + 2 = _
            change tD.work + 2 + kv + 2 = _
            change ((onlineStep (onlineDeletion []) n m 0 T η G true S ω)^[kd] aY).work + 2 + kv + 2 = _
            rw [wk_d]; change aY.work + kd + 2 + kv + 2 = _; simp [aY]; omega
          have hsR_out : sR.outputs = next.outputs := by
            change tV.outputs = _; change tD1.outputs = _; change tD.outputs = _; exact out_d
          rcases hrep with ⟨hinv_fin, hwk_fin, _, _, hhist_len, hout_fin, _, hperm_fin, hrem_fin,
            hsel_len_fin, hedge_fin, hsel_mem_fin, hest_fin, shrink⟩
          refine ⟨hinv_fin, by rw [hwk_fin, hsR_work]; change next.work + _ + kr = next.work + _; omega, hout_fin.trans hsR_out,
            by simpa [hsR_sR_hist, ref_mid, live', uFin] using hhist_len, hperm_fin, hrem_fin,
            by simpa only [hsR_sR_hist, ref_mid, live', uFin] using withDrawTrace_intro withTrace htr (sampledBatchPost_of_match withEdges hsel_len_fin hedge_fin), hsel_mem_fin,
            by simpa [hsR_sR_hist, ref_mid, live', uFin, contract] using hest_fin, ?_⟩
          change H.length ≤ ((onlineStep P n m 0 T η G true S ω)^[kr] sR).machine.nm 0 + 2*kr at shrink
          omega


end AdaptiveRefresh.Main.RAMImplementation

set_option autoImplicit false
set_option maxRecDepth 4096

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem solution :
  (∀ (withEdges withTrace : Bool) (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv : SampledLoopInv K n m T η G s H halves w liveBool ref)
    (houts : s.outputs.length = ref.deletions),
    let d := (max 2 m).log2 + 1
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let P := sampledRefreshProgram K
    match counterChoice Δ false ref with
    | some u =>
      let len := (incident ref.live u.val).length
      let drawCtr := ω s.history.2.2.length
      let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
      let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
      let wb := 8 + (1 + (30 * (d + 1) + 9 * d + 52) +
        (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
        ((5 + 93 * (halves u.val).length) + 5 +
          (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
          (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
        1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
      ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
        let t := (onlineStep P n m 0 T η G true S ω)^[k] s
        let ref' := { ref with H := readOutput t.machine, estimated := est' }
        SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
        t.work = s.work + k ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
        t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
        t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
        H'.Perm (H_rem ++ selectedEdges) ∧
        H_rem.Perm (H.filter (fun idx =>
          let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
        withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident ref.live u.val) selectedEdges selected) ∧
        (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
          let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
        est' = (contract u true false drawCtr ref).estimated ∧ H.length ≤ t.machine.nm 0+2*k
    | none => match degreeChoice η Δ ref with
      | some u =>
        let len := (incident ref.live u.val).length
        let drawCtr := ω s.history.2.2.length
        let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
        let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
        let wb := 8 + (1 + (30 * (d + 1) + 9 * d + 52) +
          (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
          ((5 + 93 * (halves u.val).length) + 5 +
            (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
            (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
          1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
        ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
          let t := (onlineStep P n m 0 T η G true S ω)^[k] s
          let ref' := { ref with H := readOutput t.machine, estimated := est' }
          SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
          t.work = s.work + k ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
          t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
          t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
          H'.Perm (H_rem ++ selectedEdges) ∧
          H_rem.Perm (H.filter (fun idx =>
            let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
          withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident ref.live u.val) selectedEdges selected) ∧
          (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
            let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
          est' = (contract u false false drawCtr ref).estimated ∧ H.length ≤ t.machine.nm 0+2*k
      | none =>
        ∃ ky ≤ 8,
          let sY := (onlineStep P n m 0 T η G true S ω)^[ky] s
          let next := onlineStep P n m 0 T η G true S ω sY
          sY.work = s.work + ky ∧ sY.history = s.history ∧ sY.G = s.G ∧
          sY.outputs = s.outputs ∧ sY.message = s.message ∧
          next.outputs = s.outputs ++ [⟨ref.live, ref.H, sY.work + 1⟩] ∧
          (if T ≤ ref.deletions ∨ deliver n m 0 true ref.live (S (queryPacket sY)) = none then
            next.done = true
          else
            ∃ (id idx : ℕ) (e : Edge) (hu : e.u < n),
              S (queryPacket sY) = ([1, id], []) ∧ e ∈ ref.live ∧ e.id = id ∧
              ∃ hidx : idx < G.length, G[idx] = e ∧ liveBool idx = true ∧
              let live' := ref.live.filter (fun x => decide (x.id ≠ id))
              let liveBool' := Function.update liveBool idx false
              let u : Fin n := ⟨e.u, hu⟩
              let len := (incident live' u.val).length
              let drawCtr := ω s.history.2.2.length
              let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
              let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
              let wb := (6 * (2 * (d + 1)) + 22) + (4 + stepDeg) +
                (1 + (30 * (d + 1) + 9 * d + 52) +
                  (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
                  ((5 + 93 * (halves u.val).length) + 5 +
                    (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
                    (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
                  1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
              ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
                let t := (onlineStep P n m 0 T η G true S ω)^[k] next
                let ref' := { ref with live := live', H := readOutput t.machine, estimated := est', deletions := ref.deletions + 1 }
                SampledLoopInv K n m T η G t H' halves' w' liveBool' ref' ∧
                t.work = next.work + k ∧ t.outputs = next.outputs ∧
                t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
                H'.Perm (H_rem ++ selectedEdges) ∧
                H_rem.Perm (H.filter (fun idx =>
                  let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
                withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) next k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident live' u.val) selectedEdges selected) ∧
                (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool' idx = true ∧
                  let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
                est' = (contract u false false drawCtr { ref with live := live', deletions := ref.deletions + 1 }).estimated ∧
                H.length ≤ t.machine.nm 0+2*k)) :=
  @AdaptiveRefresh.Main.RAMImplementation.sampledLoop_step_with_charge

#print axioms solution
