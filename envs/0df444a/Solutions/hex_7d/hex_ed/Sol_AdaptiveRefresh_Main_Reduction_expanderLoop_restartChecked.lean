-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expanderLoop_restartChecked
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T01:08:24.174633+00:00
-- url     : https://prove2.me/submissions/bc8a1771-d7e8-4d93-bb0a-37c875dbb4a0

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
import Theorems.hex_d4.hex_fe.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_clippedAtCallback
import Theorems.hex_0c.hex_06.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_initialFresh
import Theorems.hex_36.hex_1b.Thm_AdaptiveRefresh_Main_Reduction_expander_routed_activation
import Theorems.hex_64.hex_ec.Thm_AdaptiveRefresh_Main_RAMImplementation_exactStorage_ready_from_dispatch
import Theorems.hex_de.hex_f1.Thm_AdaptiveRefresh_Main_RAMImplementation_exactStorage_run_from_ready

set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace AdaptiveRefresh.Main

theorem exactStorage_run_terminates (n m T : ℕ) (eta : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ) (valid : ValidGraph n G) (unit : ∀ e ∈ G, e.weight = 1) :
    ∃ k ≤ 11 + 22 * G.length + 27 * T,
      let s := interaction exactStorageOnlineProgram n m 0 T eta G true S tape k
      s.done = true ∧ s.outputs ≠ [] ∧
        ∀ j o, s.outputs[j]? = some o →
          o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = 11 + 22 * G.length + 27 * j := by
  let seed : InteractionState := {G := G}
  let step := onlineStep exactStorageOnlineProgram n m 0 T eta G true S tape
  let start := 10 + 22 * G.length
  let first := step^[start] seed
  obtain ⟨ready, graph, empty, work⟩ := RAMImplementation.exactStorage_ready_from_dispatch
    n m T eta G S tape seed rfl rfl rfl rfl rfl rfl valid unit
  obtain ⟨k, bound, done, _, nonempty, frames⟩ := RAMImplementation.exactStorage_run_from_ready
    n m T (3 * G.length + 1) eta G S tape first ready valid graph empty
  refine ⟨k + start, by dsimp [start]; omega, ?_⟩
  have run : interaction exactStorageOnlineProgram n m 0 T eta G true S tape (k + start) =
      step^[k] first := by
    simp only [interaction, step, first, seed, Function.iterate_add_apply]
  dsimp only
  rw [run]
  refine ⟨done, nonempty, ?_⟩
  intro j o h
  obtain ⟨sub, perm, timing⟩ := frames j o h
  change first.work = seed.work + 10 + 22 * G.length at work
  have zero : seed.work = 0 := rfl
  refine ⟨sub, perm, ?_⟩
  omega

end AdaptiveRefresh.Main

set_option autoImplicit false

open MeasureTheory Filter

open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

theorem onlineStep_draws (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length] := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, inactive]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => exact Or.inl rfl
    | some op =>
      cases op with
      | uniform => exact Or.inr rfl
      | yield =>
        dsimp only
        split
        · exact Or.inl rfl
        · split <;> exact Or.inl rfl
      | _ => exact Or.inl rfl

theorem replayIndex_spec (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j) : isMatch h (replayIndex isMatch h) := by
  classical
  exact (Nat.find_spec (replayHit_exists isMatch h)).elim id (fun hf => (hf.2 hit).elim)

theorem framePayload_length (G : Graph) :
    (G.flatMap fun e => [e.id,e.u,e.v]).length = 3*G.length := by
  induction G with
  | nil => simp
  | cons e es ih => simp [ih, Nat.mul_succ]

theorem countRecordedYields_last (fuel work : ℕ) (G : Graph) :
    countRecordedYields (fuel+1) (frameFields work G) = 1 := by
  unfold frameFields
  rw [countRecordedYields, ← framePayload_length G, List.drop_length]

theorem countRecordedYields_insert (fuel work id u v : ℕ) (G : Graph) (rest : List ℕ) :
    countRecordedYields (fuel+1) (frameFields work G ++ [0,id,u,v] ++ rest) =
      1 + countRecordedYields fuel rest := by
  simp [frameFields, countRecordedYields, ← framePayload_length G, List.append_assoc]

theorem countRecordedYields_delete (fuel work id : ℕ) (G : Graph) (rest : List ℕ) :
    countRecordedYields (fuel+1) (frameFields work G ++ [1,id] ++ rest) =
      1 + countRecordedYields fuel rest := by
  simp [frameFields, countRecordedYields, ← framePayload_length G, List.append_assoc]

theorem RecordedUpdatePrefix.length_ge {k : ℕ} {xs : List ℕ}
    (hx : RecordedUpdatePrefix k xs) : k ≤ xs.length := by
  induction hx with
  | empty => rfl
  | insert _ _ _ _ _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | delete _ _ _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem RecordedUpdatePrefix.count_snocFrame {k : ℕ} {xs : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (fuel work : ℕ) (G : Graph) (hfuel : k+1 ≤ fuel) :
    countRecordedYields fuel (xs ++ frameFields work G) = k+1 := by
  induction hx generalizing fuel with
  | empty =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simpa only [List.nil_append] using countRecordedYields_last f work G
  | @insert tw old id u v n tail ht ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [List.append_assoc _ tail, countRecordedYields_insert, ih f (by omega)]
    omega
  | @delete tw old id n tail ht ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [List.append_assoc _ tail, countRecordedYields_delete, ih f (by omega)]
    omega

def preYieldHistory (s : InteractionState) : History :=
  let out := readOutput s.machine
  (s.history.1 ++ [s.work+1,out.length] ++ out.flatMap (fun e => [e.id,e.u,e.v]),
    s.history.2.1 ++ out.map Edge.weight, s.history.2.2)

theorem childYieldCount_preYieldHistory {s : InteractionState}
    (h : RecordedUpdatePrefix s.outputs.length s.history.1) :
    childYieldCount (preYieldHistory s) = s.outputs.length+1 := by
  have hFrame : (preYieldHistory s).1 = s.history.1 ++ frameFields (s.work+1) (readOutput s.machine) := by
    simp [preYieldHistory,frameFields,List.append_assoc]
  unfold childYieldCount
  rw [hFrame]
  apply h.count_snocFrame
  have hl := h.length_ge
  simp [frameFields]
  omega

theorem onlineStep_finalYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (hfinal : T+1 ≤ s.outputs.length+1 ∨ deliver n m b dec s.G (S (preYieldHistory s)) = none) :
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        history := preYieldHistory s
        done := true} := by
  by_cases ht : T+1 ≤ s.outputs.length+1
  · simp [onlineStep,hd,hh,hfetch,ht,preYieldHistory]
  · have hnone := hfinal.resolve_left ht
    dsimp only [preYieldHistory] at hnone ⊢
    simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch,
      List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ht,hnone]

theorem onlineStep_yield_outputs (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield) :
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] := by
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch]
  split
  · rfl
  · split <;> rfl

theorem onlineStep_nonYield_done (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield) :
    (onlineStep P n m b T ε G dec S ω s).done = s.done := by
  by_cases hinactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,hinactive]
  · cases op <;> simp [onlineStep,hinactive,hfetch] at hny ⊢

theorem onlineStep_nonYield_fields (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield) :
    let u := onlineStep P n m b T ε G dec S ω s
    u.G = s.G ∧ u.work = s.work+1 ∧ u.outputs = s.outputs ∧
      u.message = s.message ∧ u.history.1 = s.history.1 := by
  cases op <;> simp [onlineStep,hd,hh,hfetch] at hny ⊢

theorem onlineStep_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,inactive]
  · simp only [onlineStep,if_neg inactive]
    cases hf : P[s.machine.pc]? with
    | none => simp
    | some op =>
      cases op <;> simp
      split
      · simp
      · split <;> simp

theorem interaction_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    exact ih.trans (onlineStep_outputs_prefix P n m b T ε G dec S ω _)

theorem interaction_after_inactive (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true) :
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω j) = _
    rw [ih]
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω i) =
      interaction P n m b T ε G dec S ω i
    simp [onlineStep,hinactive]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem storeLogArenaCode_length : storeLogArenaCode.length = 28 := rfl

theorem ChildStoreTrace.append {s t u : ArithmeticState} {first second : List (Bool × ℕ)}
    (left : ChildStoreTrace s first t) (right : ChildStoreTrace t second u) :
    ChildStoreTrace s (first ++ second) u := by
  induction left with
  | nil => exact right
  | noStore hn hr _ ih => exact .noStore hn hr (ih right)
  | natural a v hn hr _ ih => exact .natural a v hn hr (ih right)
  | real a v hn hr _ ih => exact .real a v hn hr (ih right)

theorem ChildStoreTrace.outside {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (a : ℕ) :
    ((false,a) ∉ log → t.nm a = s.nm a) ∧
    ((true,a) ∉ log → t.rm a = s.rm a) := by
  induction h with
  | nil => simp
  | noStore nat real _ ih => simpa [nat,real] using ih
  | natural i v nat real _ ih =>
    constructor
    · intro outside
      have ne : a ≠ i := by
        intro eq
        subst i
        exact outside (by simp)
      rw [ih.1 (fun h => outside (List.mem_cons_of_mem _ h)),nat,Function.update_of_ne ne]
    · intro outside
      rw [ih.2 (fun h => outside (List.mem_cons_of_mem _ h)),real]
  | real i v nat real _ ih =>
    constructor
    · intro outside
      rw [ih.1 (fun h => outside (List.mem_cons_of_mem _ h)),nat]
    · intro outside
      have ne : a ≠ i := by
        intro eq
        subst i
        exact outside (by simp)
      rw [ih.2 (fun h => outside (List.mem_cons_of_mem _ h)),real,Function.update_of_ne ne]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem op_length (entry : ℕ → ℕ) (coordinator pc : ℕ) (op : OnlineInstruction) :
    (schedulerChildOp entry coordinator pc op).length = width op := by
  cases op with
  | core op => cases op <;> simp [width,schedulerChildOp,contextAccessBlock,compileChildOp]
  | _ => simp [width,schedulerChildOp,compileChildOp,childPauseCode,virtualReadCode]

theorem blocks_length (entry : ℕ → ℕ) (coord pc : ℕ) (ops : OnlineProgram) :
    (blocks entry coord pc ops).length = (ops.map width).sum := by
  induction ops generalizing pc with
  | nil => simp [blocks]
  | cons op rest ih =>
    simpa [blocks,List.mapIdx_cons,op_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using congrArg (width op + ·) (ih (pc+1))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem ChildArray.ofFn_eq {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values) :
    List.ofFn (fun i : Fin len => mem (base+i.val)) = values := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using a.length_eq
  · intro i _ hi
    simpa only [List.getElem_ofFn] using a.cells i hi

theorem ChildInputArrays.preserve {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg) (f : ChildRunFrame s t) :
    ChildInputArrays t n m η G msg := by
  have base (j : ℕ) (h : 17 ≤ j ∧ j ≤ 24) := f.control j (by omega)
  have bound := f.control 56 (by simp)
  have keep {α : Type} {old new : ℕ → α} {j : ℕ} {xs : List α}
      (hj : 17 ≤ j ∧ j ≤ 20) (cells : ∀ i < s.nr 56, new i = old i)
      (ok : ChildArray old (s.nr j) (s.nr (j+4)) xs) :
      ChildArray new (t.nr j) (t.nr (j+4)) xs := by
    rw [base j (by omega),base (j+4) (by omega)]
    refine ⟨ok.length_eq,fun i hi => ?_⟩
    rw [cells _ (by have := a.reserved j hj.1 hj.2; rw [ok.length_eq] at this; omega)]
    exact ok.cells i hi
  refine ⟨keep (j := 17) (by decide) f.natCell a.initN,keep (j := 18) (by decide) f.realCell a.initR,
    keep (j := 19) (by decide) f.natCell a.updateN,keep (j := 20) (by decide) f.realCell a.updateR,?_⟩
  intro j lo hi
  rw [base j (by omega),base (j+4) (by omega),bound]
  exact a.reserved j lo hi

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open Filter

open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

variable {Slot State : Type*} [DecidableEq Slot]

theorem schedulerDrawCount_mono (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  rcases onlineStep_draws P n m b T ε G dec S ω
    ((onlineStep P n m b T ε G dec S ω)^[k] s) with stays|grows
  · rw [stays]
  · rw [grows,List.length_append]
    omega

/-- A block whose endpoints record the same number of draws contains
only deterministic transitions. In particular its scratch work does
not select any tape at intermediate instruction addresses. -/
theorem noDraw_of_equal_count (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length = s.history.2.2.length) :
    ∀ i < ticks, (onlineStep P n m b T ε G dec S ω)^[i] s ∉ schedulerDrawStates P := by
  let f := onlineStep P n m b T ε G dec S ω
  have mono := schedulerDrawCount_mono P n m b T ε G dec S ω s
  change (f^[ticks] s).history.2.2.length = s.history.2.2.length at same
  intro i hi draw
  let u := f^[i] s
  obtain ⟨running,live,r,fetch⟩ := draw
  change u.done = false at running
  change u.machine.halted = false at live
  change P[u.machine.pc]? = some (.uniform r) at fetch
  have increases : (f^[i+1] s).history.2.2.length = u.history.2.2.length+1 := by
    rw [Function.iterate_succ_apply']
    change (f u).history.2.2.length = _
    simp [f,onlineStep,running,live,fetch]
  have before : s.history.2.2.length ≤ u.history.2.2.length := mono (Nat.zero_le i)
  have after : (f^[i+1] s).history.2.2.length ≤ (f^[ticks] s).history.2.2.length := mono hi
  omega

/-- While a child is active, compare it with a parent tape whose tail is
that child's remaining stream. Only the cells consumed before suspension
need to agree with the real parent tape. -/
def schedulerSegmentTape (outer child : ℕ → ℝ) (start index : ℕ) (i : ℕ) : ℝ :=
  if i < start then outer i else child (index+(i-start))

theorem schedulerSegmentTape_tail (outer child : ℕ → ℝ) (start index i : ℕ) :
    schedulerSegmentTape outer child start index (start+i) = child (index+i) := by
  simp [schedulerSegmentTape]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem deliver_empty_message (n m b : ℕ) (dec : Bool) (G : Graph) :
    deliver n m b dec G ([], []) = none := by simp [deliver]

theorem pausedYield_visible_frame {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) :
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2 := by
  simp [pausedYield, onlineStep, hd, hh, hYield, deliver_empty_message]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

theorem popActivationTape_update {k : ℕ} (j : Fin (k+1)) (tapes : Fin (k+1) → BucketTape) :
    popActivationTape j tapes = (tapes j 0,Function.update tapes j (shiftBucketTape (tapes j))) := by
  unfold popActivationTape
  change (tapes j 0,_) = (tapes j 0,_)
  congr 1
  apply (separateActivationTape j).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change shiftBucketTape (tapes j) = Function.update tapes j (shiftBucketTape (tapes j)) j
    simp
  · funext i
    change tapes (j.succAbove i) = Function.update tapes j (shiftBucketTape (tapes j)) (j.succAbove i)
    rw [Function.update_of_ne (j.succAbove_ne i)]

/-- During one activation all draws come from its own stream. The
routed machine agrees with the single-stream execution throughout it. -/
theorem optionalScheduler_single_slot {State : Type*} {k : ℕ}
    (draw : Set State) (advance : State → ℝ → State) (select : State → Fin (k+1))
    (state : State) (tapes : Fin (k+1) → BucketTape) (j : Fin (k+1)) (ticks : ℕ) :
    let single := optionalSchedulerDraw draw advance
      (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    (∀ i < ticks, let s := ((single^[i]) (state,tapes j)).1
      s ∈ draw → select s = j) →
    (routed^[ticks]) (state,tapes) =
      (((single^[ticks]) (state,tapes j)).1,Function.update tapes j ((single^[ticks]) (state,tapes j)).2) := by
  classical
  let single := optionalSchedulerDraw draw advance
    (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  dsimp only
  induction ticks with
  | zero =>
    intro _
    change (state,tapes) = (state,Function.update tapes j (tapes j))
    simp
  | succ t ih =>
    intro inside
    let p := (single^[t]) (state,tapes j)
    have agree := ih (fun i hi => inside i (by omega))
    change (routed^[t]) (state,tapes) = (p.1,Function.update tapes j p.2) at agree
    change (routed^[t+1]) (state,tapes) = _
    change _ = (((single^[t+1]) (state,tapes j)).1,Function.update tapes j ((single^[t+1]) (state,tapes j)).2)
    rw [Function.iterate_succ_apply' routed,Function.iterate_succ_apply' single,agree]
    change routed (p.1,Function.update tapes j p.2) =
      ((single p).1,Function.update tapes j (single p).2)
    by_cases draws : p.1 ∈ draw
    · have here : select p.1 = j := inside t (by omega) draws
      simp [routed,single,optionalSchedulerDraw,draws,here,popActivationTape_update,Function.update_idem]
    · simp [routed,single,optionalSchedulerDraw,draws]

/-- The single-tape schedule reads exactly the tape cells consumed by
the actual RAM, including across deterministic coordinator instructions. -/
theorem schedulerSequential_from (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (start : InteractionState) (ticks : ℕ) :
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := (onlineStep P n m b T ε G dec S ω)^[ticks] start
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      (start,fun i => ω (start.history.2.2.length+i)) = (s,fun i => ω (s.history.2.2.length+i)) := by
  classical
  dsimp only
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let s := (onlineStep P n m b T ε G dec S ω)^[k] start
    let t := onlineStep P n m b T ε G dec S ω s
    rw [Function.iterate_succ_apply',ih]
    rw [show (onlineStep P n m b T ε G dec S ω)^[k+1] start = t by
      simp only [t,s,Function.iterate_succ_apply']]
    change optionalSchedulerDraw (schedulerDrawStates P)
      (fun u x => onlineStep P n m b T ε G dec S (fun _ => x) u)
      (fun _ (tape : BucketTape) => (tape 0,fun i => tape (i+1)))
      (s,fun i => ω (s.history.2.2.length+i)) = (t,fun i => ω (t.history.2.2.length+i))
    by_cases hd : s.done = true
    · simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hd]
    by_cases hl : s.machine.halted = true
    · simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hl]
    have d : s.done = false := Bool.eq_false_iff.mpr hd
    have live : s.machine.halted = false := Bool.eq_false_iff.mpr hl
    cases fetch : P[s.machine.pc]? with
    | none => simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hd,hl,fetch]
    | some op =>
      cases op <;> simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,
        hd,hl,d,live,fetch,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;>
        split <;> (try split) <;> simp

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

def unreadActivationTapes {k : ℕ} (tapes : Fin (k+1) → BucketTape) (seen : Fin (k+1) → ℕ) :
    Fin (k+1) → BucketTape := fun j i => tapes j (seen j+i)

/-- The counter model used for transcript replay is the same execution
as the unread-stream model used for the probability bound. -/
theorem routedReadRun_tape_view {State : Type*} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ) :
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2) := by
  classical
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  let fromCounters (p : State × (Fin (k+1) → ℕ)) := (p.1,unreadActivationTapes tapes p.2)
  let counter := routedReadStep draw select advance tapes
  have step (p : State × (Fin (k+1) → ℕ)) : routed (fromCounters p) = fromCounters (counter p) := by
    by_cases active : p.1 ∈ draw
    · simp [routed,fromCounters,counter,routedReadStep,optionalSchedulerDraw,active,popActivationTape_update,
        routedTapeStep,unreadActivationTapes,shiftBucketTape]
      funext j i
      by_cases same : j = select p.1 <;>
        simp [unreadActivationTapes,shiftBucketTape,Function.update_apply,same,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    · simp [routed,fromCounters,counter,routedReadStep,optionalSchedulerDraw,active]
  change (routed^[ticks]) (fromCounters (state,seen)) = fromCounters ((counter^[ticks]) (state,seen))
  induction ticks with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply' routed,Function.iterate_succ_apply' counter,ih,step]

theorem schedulerRouted_from_single (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m b T ε G dec S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1) :
    let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := (onlineStep P n m b T ε G dec S ω)^[ticks] s
    (routed^[ticks]) (s,tapes) =
      (t,Function.update tapes (schedulerActiveSlot slots s) (fun i => ω (t.history.2.2.length+i))) := by
  let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
  let j := schedulerActiveSlot slots s
  let single := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun (_ : InteractionState) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  have perStep (i : ℕ) :
      (single^[i]) (s,tapes j) =
        ((onlineStep P n m b T ε G dec S ω)^[i] s,
          fun r => ω (((onlineStep P n m b T ε G dec S ω)^[i] s).history.2.2.length+r)) := by
    rw [stream]
    exact schedulerSequential_from P n m b T ε G dec S ω s i
  have fixed (i : ℕ) (hi : i < ticks) :
      let p := ((single^[i]) (s,tapes j)).1
      p ∈ schedulerDrawStates P → schedulerActiveSlot slots p = j := by
    rw [perStep i]
    dsimp only
    intro draws
    change _ = schedulerActiveSlot slots s
    simp [schedulerActiveSlot,only i hi draws]
  have main := optionalScheduler_single_slot (schedulerDrawStates P) advance (schedulerActiveSlot slots)
    s tapes j ticks fixed
  change _ = (((single^[ticks]) (s,tapes j)).1,Function.update tapes j ((single^[ticks]) (s,tapes j)).2) at main
  rw [perStep ticks] at main
  exact main

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

def childBody (start callback : ℕ) (P : OnlineProgram) : OnlineProgram :=
  blocks (schedulerChildEntry start P) callback 0 P ++ [.core .halt]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def SchedulerTargetsAtLeast (base : ℕ) : OnlineInstruction → Prop
  | .core (.natBranch _ _ a b) | .core (.realBranch _ _ a b) => base ≤ a ∧ base ≤ b
  | .core (.jump a) => base ≤ a
  | _ => True

theorem childTargets (base start callback pc : ℕ) (P : OnlineProgram)
    (placed : base ≤ start) (after : base ≤ callback) :
    ∀ op, ∀ ins ∈ schedulerChildOp (schedulerChildEntry start P) callback pc op,
      SchedulerTargetsAtLeast base ins := by
  have loc (j : ℕ) : base ≤ schedulerChildEntry start P j := by
    unfold schedulerChildEntry
    omega
  have access (bank store : Bool) (a v : ℕ) :
      ∀ ins ∈ contextAccessBlock (schedulerChildEntry start P pc) bank store a v,
        SchedulerTargetsAtLeast base ins := by
    intro ins h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨core,_,rfl⟩ := List.mem_map.mp h
      cases core <;> simp [relocateBranch,SchedulerTargetsAtLeast] <;> have := loc pc <;> omega
    · cases store
      · simp at h
      · obtain ⟨core,member,rfl⟩ := List.mem_map.mp h
        simp [appendStoreLogCode] at member
        rcases member with rfl|rfl|rfl|rfl|rfl <;> trivial
  have input (bank : Bool) (reg len dst addr : ℕ) :
      ∀ ins ∈ (virtualReadCode bank (schedulerChildEntry start P pc) reg len dst addr).map .core,
        SchedulerTargetsAtLeast base ins := by
    intro ins h
    obtain ⟨op,member,rfl⟩ := List.mem_map.mp h
    cases bank <;> simp [virtualReadCode] at member <;>
      rcases member with rfl|rfl|rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;>
      have := loc pc <;> omega
  intro op ins h
  cases op with
  | core c =>
    cases c <;> simp only [schedulerChildOp,compileChildOp] at h
    all_goals first | exact access _ _ _ _ ins h |
      (have eq := List.mem_singleton.mp h; subst ins; simp [SchedulerTargetsAtLeast,loc])
  | inputNat dst addr => exact input false 17 21 dst addr ins h
  | inputReal dst addr => exact input true 18 22 dst addr ins h
  | updateNat dst addr => exact input false 19 23 dst addr ins h
  | updateReal dst addr => exact input true 20 24 dst addr ins h
  | uniform dst =>
    simp [schedulerChildOp,compileChildOp] at h
    subst ins
    trivial
  | yield =>
    simp only [schedulerChildOp,childPauseCode,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · trivial
    · exact after

theorem childBodyTargets (base start callback : ℕ) (P : OnlineProgram)
    (placed : base ≤ start) (after : base ≤ callback) :
    ∀ ins ∈ childBody start callback P, SchedulerTargetsAtLeast base ins := by
  intro ins h
  simp only [childBody,List.mem_append,List.mem_singleton] at h
  rcases h with h | rfl
  · unfold blocks at h
    obtain ⟨ops,hops,hin⟩ := List.mem_flatten.mp h
    obtain ⟨j,_,eq⟩ := List.mem_mapIdx.mp hops
    rw [← eq] at hin
    exact childTargets base start callback (0+j) P placed after _ _ hin
  · trivial

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

theorem contextAddress_injective {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂) :
    c₁ = c₂ ∧ a₁ = a₂ := by
  have hmod := congrArg (fun x => x % 2 ^ bits) h
  have hctx : c₁ = c₂ := by
    simpa [contextAddress, Nat.add_mod, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] using hmod
  subst c₂
  have hmul : a₁ * 2 ^ bits = a₂ * 2 ^ bits := Nat.add_right_cancel h
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) hmul⟩

noncomputable def addressStep (tail : List ArithmeticInstruction) :
    ArithmeticState → ArithmeticState :=
  arithmeticStep (contextAddressCode ++ tail)

def addressReady (s : ArithmeticState) (left acc ctx : ℕ) : Prop :=
  s.pc = 4 ∧ s.halted = false ∧ s.nr 3 = left ∧ s.nr 4 = acc ∧
    s.nr 1 = ctx ∧ s.nr 5 = 0 ∧ s.nr 6 = 1

theorem addressInit (tail : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    let t := (addressStep tail)^[4] s
    addressReady t (s.nr 2) (s.nr 0) (s.nr 1) ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  simp [addressReady, addressStep, contextAddressCode, arithmeticStep, hpc, hh,
    Function.iterate_succ_apply']

theorem addressDouble {tail : List ArithmeticInstruction} {s : ArithmeticState} {k acc ctx : ℕ}
    (hs : addressReady s (k + 1) acc ctx) :
    let t := (addressStep tail)^[4] s
    addressReady t k (2 * acc) ctx ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧
      t.rr = s.rr := by
  obtain ⟨hpc, hh, hLeft, hAcc, hCtx, hZero, hOne⟩ := hs
  simp [addressStep, contextAddressCode, addressReady, arithmeticStep, hpc, hh, hLeft, hAcc,
    hCtx, hZero, hOne, Function.iterate_succ_apply']
  omega

theorem addressFinish {tail : List ArithmeticInstruction} {s : ArithmeticState} {acc ctx : ℕ}
    (hs : addressReady s 0 acc ctx) :
    let t := (addressStep tail)^[2] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = acc + ctx ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  obtain ⟨hpc, hh, hLeft, hAcc, hCtx, hZero, _⟩ := hs
  simp [addressStep, contextAddressCode, arithmeticStep, hpc, hh, hLeft, hAcc, hCtx,
    hZero, Function.iterate_succ_apply']

theorem addressLoop (k : ℕ) {tail : List ArithmeticInstruction}
    {s : ArithmeticState} {acc ctx : ℕ}
    (hs : addressReady s k acc ctx) :
    let t := (addressStep tail)^[4 * k + 2] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress k ctx acc ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  induction k generalizing s acc with
  | zero => simpa [contextAddress] using addressFinish hs
  | succ k ih =>
    let u := (addressStep tail)^[4] s
    obtain ⟨hu, hn, hr, hReg, hReal⟩ := addressDouble (tail := tail) hs
    obtain ⟨hpc, hh, hacc, hnm, hrm, hnr, hrr⟩ := ih (s := u) (acc := 2 * acc) hu
    have htime : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by omega
    rw [htime, Function.iterate_add_apply]
    refine ⟨hpc, hh, ?_, hnm.trans hn, hrm.trans hr, hnr.trans hReg, hrr.trans hReal⟩
    rw [hacc]
    simp only [contextAddress, pow_succ]
    ring

/-- The address calculation costs four steps per bit of the context
stride and leaves both banks untouched. -/
theorem contextAddressCode_correct (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  let u := (addressStep tail)^[4] s
  obtain ⟨hu, hn, hr, hReg, hReal⟩ := addressInit tail s hpc hh
  obtain ⟨ht, hth, hAddr, hnm, hrm, hnr, hrr⟩ := addressLoop (s.nr 2) (s := u) hu
  change let t := (addressStep tail)^[4 * s.nr 2 + 6] s; _
  have htime : 4 * s.nr 2 + 6 = (4 * s.nr 2 + 2) + 4 := by omega
  rw [htime, Function.iterate_add_apply]
  exact ⟨ht, hth, hAddr, hnm.trans hn, hrm.trans hr, hnr.trans hReg, hrr.trans hReal⟩

/-- A physical store updates precisely the addressed cell in the selected
context and leaves the other contexts' views unchanged. -/
theorem contextBank_update {A : Type*} (bank : ℕ → A)
    {bits ctx address other : ℕ} (hctx : ctx < 2 ^ bits) (hOther : other < 2 ^ bits)
    (value : A) (i : ℕ) :
    Function.update bank (contextAddress bits ctx address) value (contextAddress bits other i) =
      if other = ctx ∧ i = address then value else bank (contextAddress bits other i) := by
  by_cases h : other = ctx ∧ i = address
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h, Function.update_of_ne]
    exact fun heq => h (contextAddress_injective hOther hctx heq)

theorem addressStep_frame (s : ArithmeticState) (reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg) :
    (addressStep [] s).nr reg = s.nr reg ∧ (addressStep [] s).rr = s.rr := by
  have h3 : reg ≠ 3 := by omega
  have h4 : reg ≠ 4 := by omega
  have h5 : reg ≠ 5 := by omega
  have h6 : reg ≠ 6 := by omega
  by_cases hh : s.halted = true
  · simp [addressStep, arithmeticStep, hh]
  · cases hi : contextAddressCode[s.pc]? with
    | none => simp [addressStep, arithmeticStep, hh, hi]
    | some step =>
      have hm := List.mem_of_getElem? hi
      simp only [contextAddressCode, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [addressStep, arithmeticStep, hh, hi, h3, h4, h5, h6]

theorem contextAddressCode_registers (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg) :
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr := by
  change let t := (addressStep [])^[steps] s; _
  induction steps with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    change ((addressStep [])^[k + 1] s).nr reg = s.nr reg ∧
      ((addressStep [])^[k + 1] s).rr = s.rr
    rw [Function.iterate_succ_apply']
    obtain ⟨hn, hReal⟩ := addressStep_frame ((addressStep [])^[k] s) reg hr
    exact ⟨hn.trans ih.1, hReal.trans ih.2⟩

theorem contextMemoryCode_access (realBank store : Bool) (u : ArithmeticState)
    (hpc : u.pc = 9) (hh : u.halted = false) :
    let t := arithmeticStep (contextMemoryCode realBank store) u
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then u.nm (u.nr 4) else u.nr 7) ∧
      t.rr 7 = (if realBank && !store then u.rm (u.nr 4) else u.rr 7) ∧
      t.nm = (if !realBank && store then Function.update u.nm (u.nr 4) (u.nr 7) else u.nm) ∧
      t.rm = (if realBank && store then Function.update u.rm (u.nr 4) (u.rr 7) else u.rm) := by
  cases realBank <;> cases store <;>
    simp [arithmeticStep, contextMemoryCode, contextAccess, contextAddressCode, hpc, hh]

theorem contextMemoryCode_correct (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm) := by
  let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
  let u := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 6] s
  obtain ⟨hpc', hh', ha, hn, hr, hReg, hReal⟩ :=
    contextAddressCode_correct [contextAccess realBank store] s hpc hh
  change u.pc = 9 at hpc'
  change u.halted = false at hh'
  change u.nr 4 = a at ha
  change u.nm = s.nm at hn
  change u.rm = s.rm at hr
  change u.nr 7 = s.nr 7 at hReg
  change u.rr = s.rr at hReal
  have htime : 4 * s.nr 2 + 7 = (4 * s.nr 2 + 6) + 1 := by omega
  rw [htime, Function.iterate_succ_apply']
  have hAccess := contextMemoryCode_access realBank store u hpc' hh'
  simpa only [ha, hn, hr, hReg, hReal] using hAccess

theorem capacity_lt_two_pow_bits (capacity : ℕ) : capacity < 2 ^ capacityBits capacity := by
  by_cases h : capacity = 0
  · simp [h, capacityBits]
  · exact (Nat.log2_lt h).mp (by simp [capacityBits, h])

def capacityCounter (s : ArithmeticState) (capacity exponent : ℕ) (accuracy : ℝ) : Prop :=
  s.pc = 5 ∧ s.halted = false ∧ s.nr 0 = capacity ∧ s.nr 1 = 2 ^ exponent ∧
    s.nr 2 = exponent ∧ s.nr 3 = 1 ∧ s.rr 1 = 1 ∧ s.rr 2 = exponent ∧ s.rr 0 = accuracy

theorem capacityBits_init (s : ArithmeticState) (hpc : s.pc = 0)
    (hh : s.halted = false) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5] s) (s.nr 0) 0 (s.rr 0) := by
  simp [capacityCounter, capacityBitsCode, arithmeticStep, hpc, hh, Function.iterate_succ_apply']

theorem capacityBits_double {s : ArithmeticState} {m j : ℕ} {accuracy : ℝ}
    (hs : capacityCounter s m j accuracy) (hle : 2 ^ j ≤ m) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5] s) m (j + 1) accuracy := by
  obtain ⟨hpc, hh, hM, hp, hexp, hu, hru, hrexp, hAccuracy⟩ := hs
  simp [capacityCounter, capacityBitsCode, arithmeticStep, hpc, hh, hM, hp, hexp, hu,
    hru, hrexp, hAccuracy, hle, pow_succ, Function.iterate_succ_apply']
  omega

theorem capacityBits_count (s : ArithmeticState) (hpc : s.pc = 0)
    (hh : s.halted = false) (j : ℕ) (hj : j ≤ capacityBits (s.nr 0)) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5 * j + 5] s) (s.nr 0) j (s.rr 0) := by
  induction j with
  | zero => simpa using capacityBits_init s hpc hh
  | succ j ih =>
    have hM : s.nr 0 ≠ 0 := by
      intro hz
      simp [capacityBits, hz] at hj
    have hleLog : j ≤ (s.nr 0).log2 := by
      simpa [capacityBits, hM] using hj
    have hle := (Nat.le_log2 hM).mp hleLog
    have htime : 5 * (j + 1) + 5 = 5 + (5 * j + 5) := by omega
    rw [htime, Function.iterate_add_apply]
    exact capacityBits_double (ih (Nat.le_of_succ_le hj)) hle

theorem capacityBitsCode_correct (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let b := capacityBits (s.nr 0)
    let t := (arithmeticStep capacityBitsCode)^[5 * b + 6] s
    t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = b ∧ t.rr 2 = (b : ℝ) ∧ t.rr 0 = s.rr 0 := by
  let b := capacityBits (s.nr 0)
  let u := (arithmeticStep capacityBitsCode)^[5 * b + 5] s
  have hu : capacityCounter u (s.nr 0) b (s.rr 0) := capacityBits_count s hpc hh b le_rfl
  obtain ⟨hpc', hh', hM, hp, hexp, _, _, hr, hAccuracy⟩ := hu
  have hn : ¬2 ^ b ≤ s.nr 0 := not_le.mpr (capacity_lt_two_pow_bits _)
  have htime : 5 * b + 6 = (5 * b + 5) + 1 := by omega
  have hRun : (arithmeticStep capacityBitsCode)^[5 * b + 6] s =
      arithmeticStep capacityBitsCode u := by
    rw [htime, Function.iterate_succ_apply']
  have hExit (v : ArithmeticState)
      (hvpc : v.pc = 5) (hvh : v.halted = false) (hBranch : ¬v.nr 1 ≤ v.nr 0) :
      let t := arithmeticStep capacityBitsCode v
      t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = v.nr 2 ∧ t.rr 2 = v.rr 2 ∧
        t.rr 0 = v.rr 0 := by
    simp [arithmeticStep, capacityBitsCode, hvpc, hvh, hBranch]
  have hBranch : ¬u.nr 1 ≤ u.nr 0 := by simpa only [hp, hM] using hn
  change ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).pc = 10 ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).halted = false ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).nr 2 = b ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).rr 2 = (b : ℝ) ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).rr 0 = s.rr 0
  rw [hRun]
  simpa only [hexp, hr, hAccuracy] using hExit u hpc' hh' hBranch

theorem contextBankView_store {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits) :
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other := by
  funext i
  simp only [contextBankView, contextBank_update bank hContext hOther value, Nat.add_left_cancel_iff]
  by_cases h : other = context <;> simp [h, Function.update_apply, contextBankView]

theorem contextBankView_store_prefix {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address i : ℕ} (hi : i < offset) :
    Function.update bank (contextAddress bits context (offset + address)) value i = bank i := by
  apply Function.update_of_ne
  have hpow : 1 ≤ (2 : ℕ) ^ bits := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLow : offset ≤ contextAddress bits context (offset + address) := by
    unfold contextAddress
    have := Nat.mul_le_mul_left (offset + address) hpow
    omega
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def shiftPC (base : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := base + s.pc}

theorem relocateBranch_step (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc < block.length) :
    arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hGet : (leading ++ block.map (relocateBranch leading.length) ++ trailing)[leading.length + s.pc]? =
      some (relocateBranch leading.length block[s.pc]) := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  simp only [List.append_assoc] at hGet
  by_cases h : s.halted = true
  · simp [arithmeticStep, shiftPC, h]
  · have hh : s.halted = false := Bool.eq_false_iff.mpr h
    have hCore := List.getElem?_eq_getElem hpc
    generalize hOp : block[s.pc] = op at hGet hCore
    cases op <;> simp [arithmeticStep, shiftPC, hh, hGet, hCore, relocateBranch, Nat.add_assoc] <;>
      split <;> simp_all

/-- Relocation preserves the exact number of arithmetic steps up to the
first exit from the block. The exit program counter is relocated too. -/
theorem relocateBranch_run (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self i)))]
    exact relocateBranch_step leading block trailing _ (hpc i (Nat.lt_succ_self i))

theorem embeddedCore_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (decode : OnlineInstruction → ArithmeticInstruction)
    (hDecode : ∀ op, decode (.core op) = op) (s : ArithmeticState) (hpc : s.pc < block.length) :
    arithmeticStep ((embedCoreBlock leading block trailing).map decode)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hMap : (embedCoreBlock leading block trailing).map decode =
      leading.map decode ++ block.map (relocateBranch leading.length) ++ trailing.map decode := by
    simp [embedCoreBlock, List.map_map, Function.comp_def, hDecode]
  rw [hMap]
  simpa only [List.length_map] using
    relocateBranch_step (leading.map decode) block (trailing.map decode) s hpc

theorem embedCoreBlock_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hdone : s.done = false) (hhalt : s.machine.halted = false)
    (hpc : s.machine.pc < block.length) :
    onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length (arithmeticStep block s.machine)
          work := s.work + 1} := by
  have hGet : (embedCoreBlock leading block trailing)[leading.length + s.machine.pc]? =
      some (.core (relocateBranch leading.length block[s.machine.pc])) := by
    rw [embedCoreBlock, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa), List.getElem?_map,
      List.getElem?_eq_getElem hpc]
    rfl
  unfold onlineStep
  simp only [shiftPC, hdone, hhalt, Bool.false_eq_true, or_self, if_false, hGet]
  congr 1
  have hState : ({
      pc := leading.length + s.machine.pc
      nr := s.machine.nr
      rr := s.machine.rr
      nm := s.machine.nm
      rm := s.machine.rm} : ArithmeticState) = shiftPC leading.length s.machine := by
    simp [shiftPC, hhalt]
  rw [hState]
  exact embeddedCore_step leading block trailing _ (fun _ => rfl) s.machine hpc

/-- The mission counts one unit of work per relocated core instruction.
The input graph, transcript, and output history are preserved by the block. -/
theorem embedCoreBlock_run (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).pc < block.length)
    (hhalt : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω)^[steps]
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
          work := s.work + steps} := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self steps)))
      (fun j hj => hhalt j (hj.trans (Nat.lt_succ_self steps)))]
    exact embedCoreBlock_step leading block trailing n m b T ε G decremental S ω
      {s with machine := (arithmeticStep block)^[steps] s.machine, work := s.work + steps}
      hdone (hhalt steps (Nat.lt_succ_self steps)) (hpc steps (Nat.lt_succ_self steps))

theorem arithmeticRun_halted (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ) : (arithmeticStep block)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, arithmeticStep, hh]

theorem arithmeticRun_live_prefix (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false := by
  intro i hi
  cases hflag : ((arithmeticStep block)^[i] s).halted with
  | false => rfl
  | true =>
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply,
      arithmeticRun_halted _ _ hflag] at h
    simp [hflag] at h

theorem arithmeticRun_live_addresses (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length := by
  have hprefix := arithmeticRun_live_prefix block s steps h
  intro i hi
  by_contra! hout
  have hnext := hprefix (i+1) hi
  rw [Function.iterate_succ_apply'] at hnext
  simp [arithmeticStep, hprefix i hi.le, List.getElem?_eq_none hout] at hnext

theorem relocateBranch_liveRun (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) :=
  relocateBranch_run leading block trailing s steps (arithmeticRun_live_addresses block s steps h)

/-- A certified live final state suffices to embed the whole block.
Leaving the local instruction list earlier would have halted the machine. -/
theorem embedCoreBlock_liveRun (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps} := by
  have hprefix := arithmeticRun_live_prefix block s.machine steps hlive
  apply embedCoreBlock_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdone
  · exact arithmeticRun_live_addresses block s.machine steps hlive
  · exact fun i hi => hprefix i hi.le

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

theorem registerLoadCode_correct (realBank : Bool) (reg : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false) :
    let t := (arithmeticStep (registerLoadCode realBank reg))^[4 * s.nr 2 + 11] s
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
    t.pc = 14 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (if realBank then t.rr (childReg reg) = s.rm addr else t.nr (childReg reg) = s.nm addr) := by
  let p := registerLoadCode realBank reg
  let f := arithmeticStep p
  let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
  let localStart : ArithmeticState :=
    {s with pc := 0, nr := Function.update s.nr 0 (s.nr 56 + savedRegisterCell reg)}
  have hPrelude : f^[2] s = shiftPC 2 localStart := by
    have h0 : p[0]? = some (.natConst 0 (savedRegisterCell reg)) := rfl
    have h1 : p[1]? = some (.natAdd 0 0 56) := rfl
    simp [f, Function.iterate_succ_apply', arithmeticStep, h0, h1, hp, hh,
      shiftPC, localStart, Nat.add_comm]
  let cost := 4 * s.nr 2 + 7
  let localEnd := (arithmeticStep (contextMemoryCode realBank false))^[cost] localStart
  have hCore : localEnd.pc = 10 ∧ localEnd.halted = false ∧
      localEnd.nr 7 = (if !realBank then s.nm addr else s.nr 7) ∧
      localEnd.rr 7 = (if realBank then s.rm addr else s.rr 7) ∧
      localEnd.nm = s.nm ∧ localEnd.rm = s.rm := by
    simpa [localEnd, cost, localStart, addr] using
      contextMemoryCode_correct realBank false localStart rfl (show localStart.halted = false from hh)
  obtain ⟨hpCore, hhCore, hnReg, hrReg, hn, hr⟩ := hCore
  have hCoreRun : f^[cost] (shiftPC 2 localStart) = shiftPC 2 localEnd := by
    have h := relocateBranch_liveRun (registerLoadPrelude reg) (contextMemoryCode realBank false)
      (registerLoadTail realBank reg) localStart cost hhCore
    simpa only [registerLoadPrelude, List.length_cons, List.length_nil, Nat.reduceAdd, f, p,
      registerLoadCode] using h
  have hTail (v : ArithmeticState) (hv : v.pc = 12) (hLv : v.halted = false) :
      let t := f^[2] v
      t.pc = 14 ∧ t.halted = false ∧ t.nm = v.nm ∧ t.rm = v.rm ∧
        (if realBank then t.rr (childReg reg) = v.rr 7 else t.nr (childReg reg) = v.nr 7) := by
    have h12 : p[12]? = some (if realBank then .realConst 5 0 else .natConst 5 0) := by
      cases realBank <;> rfl
    have h13 : p[13]? = some (if realBank then .realAdd (childReg reg) 7 5
        else .natAdd (childReg reg) 7 5) := by
      cases realBank <;> rfl
    cases realBank <;> simp [f, Function.iterate_succ_apply', arithmeticStep, hv, hLv, h12, h13]
  have hWhole : f^[4 * s.nr 2 + 11] s = f^[2] (shiftPC 2 localEnd) := by
    have hTime : 4 * s.nr 2 + 11 = 2 + (cost + 2) := by dsimp [cost]; omega
    rw [hTime, Function.iterate_add_apply, Function.iterate_add_apply, hPrelude, hCoreRun]
  have hReady : (shiftPC 2 localEnd).pc = 12 := by simp [shiftPC, hpCore]
  obtain ⟨hp', hh', hNat, hReal, hReg⟩ :=
    hTail (shiftPC 2 localEnd) hReady (show (shiftPC 2 localEnd).halted = false from hhCore)
  dsimp only
  rw [show (arithmeticStep (registerLoadCode realBank reg))^[4 * s.nr 2 + 11] s =
    f^[2] (shiftPC 2 localEnd) from hWhole]
  refine ⟨hp', hh', hNat.trans hn, hReal.trans hr, ?_⟩
  cases realBank <;> simp [shiftPC] at hReg hnReg hrReg ⊢
  · exact hReg.trans hnReg
  · exact hReg.trans hrReg

def naturalDestination : ArithmeticInstruction → Option ℕ
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => some d
  | _ => none

def realDestination : ArithmeticInstruction → Option ℕ
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ |
      .realDiv d _ _ | .realLoad d _ => some d
  | _ => none

def slotAddressOfRegister (s : ArithmeticState) (reg : ℕ) : ℕ :=
  contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)

theorem registerLoadCode_preserves_register {realBank : Bool} {reg r : ℕ}
    (s : ArithmeticState) (ticks : ℕ) (hr : r = 1 ∨ r = 2 ∨ 8 ≤ r) :
    let t := (arithmeticStep (registerLoadCode realBank reg))^[ticks] s
    ((realBank = false → childReg reg ≠ r) → t.nr r = s.nr r) ∧
    ((realBank = true → childReg reg ≠ r) → t.rr r = s.rr r) := by
  have hDest (ins : ArithmeticInstruction) (hI : ins ∈ registerLoadCode realBank reg) :
      ((realBank = false → childReg reg ≠ r) → naturalDestination ins ≠ some r) ∧
      ((realBank = true → childReg reg ≠ r) → realDestination ins ≠ some r) := by
    cases realBank <;>
      simp [registerLoadCode, registerLoadPrelude, registerLoadTail, contextMemoryCode,
        contextAddressCode, contextAccess, relocateBranch] at hI
    all_goals
      rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [naturalDestination, realDestination] <;> omega
  let p := registerLoadCode realBank reg
  have hStep (q : ArithmeticState) :
      ((realBank = false → childReg reg ≠ r) → (arithmeticStep p q).nr r = q.nr r) ∧
      ((realBank = true → childReg reg ≠ r) → (arithmeticStep p q).rr r = q.rr r) := by
    by_cases hh : q.halted = true
    · simp [arithmeticStep, hh]
    · cases hp : p[q.pc]? with
      | none => simp [arithmeticStep, hh, hp]
      | some ins =>
        have h := hDest ins (List.mem_of_getElem? hp)
        cases ins <;> simp [naturalDestination, realDestination] at h <;>
          simp [arithmeticStep, hh, hp, Function.update_apply, Ne.symm]
        all_goals aesop
  induction ticks with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun h => ((hStep _).1 h).trans (ih.1 h), fun h => ((hStep _).2 h).trans (ih.2 h)⟩

theorem restoreChildRegistersCode_correct (leading trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false) :
    let p := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * s.nr 2 + 11)] s
    t.pc = leading.length + 14 * regs.length ∧ t.halted = false ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r →
        (∀ reg, (false, reg) ∈ regs → childReg reg ≠ r) → t.nr r = s.nr r) ∧
      (∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r →
        (∀ reg, (true, reg) ∈ regs → childReg reg ≠ r) → t.rr r = s.rr r) ∧
      (∀ reg, (false, reg) ∈ regs → t.nr (childReg reg) = s.nm (slotAddressOfRegister s reg)) ∧
      (∀ reg, (true, reg) ∈ regs → t.rr (childReg reg) = s.rm (slotAddressOfRegister s reg)) := by
  induction regs generalizing leading s with
  | nil => simp [hp, hh]
  | cons head rest ih =>
    rcases head with ⟨realBank, reg⟩
    let block := registerLoadCode realBank reg
    let next := leading ++ block.map (relocateBranch leading.length)
    let suffix := restoreChildRegistersCode (leading.length + 14) rest ++ trailing
    let p := leading ++ block.map (relocateBranch leading.length) ++ suffix
    let localStart : ArithmeticState := {s with pc := 0}
    let cost := 4 * s.nr 2 + 11
    let localEnd := (arithmeticStep block)^[cost] localStart
    let u := shiftPC leading.length localEnd
    have hBlockLen : block.length = 14 := by cases realBank <;> rfl
    have hNext : next.length = leading.length + 14 := by simp [next, hBlockLen]
    have hStart : shiftPC leading.length localStart = s := by
      change {s with pc := leading.length} = s
      rw [← hp]
    have hLoc := registerLoadCode_correct realBank reg localStart rfl hh
    obtain ⟨hpc, hl, hm, hr, hValue⟩ := hLoc
    change localEnd.pc = 14 at hpc
    change localEnd.halted = false at hl
    change u.nm = s.nm at hm
    change u.rm = s.rm at hr
    have hRun := relocateBranch_liveRun leading block suffix localStart cost hl
    rw [hStart] at hRun
    have hPreserve (r : ℕ) (hR : r = 1 ∨ r = 2 ∨ 8 ≤ r) :
        ((realBank = false → childReg reg ≠ r) → u.nr r = s.nr r) ∧
        ((realBank = true → childReg reg ≠ r) → u.rr r = s.rr r) :=
      registerLoadCode_preserves_register localStart cost hR
    have hSetup (r : ℕ) (hR : r < 64) (hKeep : r = 1 ∨ r = 2 ∨ 8 ≤ r) : u.nr r = s.nr r := by
      have hNe : childReg reg ≠ r := by unfold childReg; omega
      exact (hPreserve r hKeep).1 (fun _ => hNe)
    have hBits := hSetup 2 (by decide) (Or.inr (Or.inl rfl))
    have hAddress (r : ℕ) : slotAddressOfRegister u r = slotAddressOfRegister s r := by
      simp [slotAddressOfRegister, hBits,
        hSetup 1 (by decide) (Or.inl rfl), hSetup 56 (by decide) (Or.inr (Or.inr (by decide)))]
    have hTail := ih next u (by simp [u, shiftPC, hpc, hNext]) hl
    have hP : next ++ restoreChildRegistersCode next.length rest ++ trailing = p := by
      rw [hNext]
      simp [next, p, suffix, List.append_assoc]
    dsimp only at hTail
    rw [hP, hBits] at hTail
    obtain ⟨hpcT, hhT, hnT, hrT, hKeepN, hKeepR, hLoadN, hLoadR⟩ := hTail
    have hTime : ((realBank, reg) :: rest).length * cost = rest.length * cost + cost := by
      simp [Nat.add_mul]
    have hProgram : leading ++ restoreChildRegistersCode leading.length ((realBank, reg) :: rest) ++
        trailing = p := by
      simp [p, block, suffix, restoreChildRegistersCode, List.append_assoc]
    have hIndex (r : ℕ) : 8 ≤ childReg r := by unfold childReg; omega
    have hInject {a b : ℕ} (hab : a ≠ b) : childReg a ≠ childReg b := by unfold childReg; omega
    dsimp only
    rw [hProgram]
    change ((arithmeticStep p)^[((realBank, reg) :: rest).length * cost] s).pc = _ ∧ _
    rw [hTime, Function.iterate_add_apply, hRun]
    refine ⟨?_, hhT, hnT.trans hm, hrT.trans hr, ?_, ?_, ?_, ?_⟩
    · rw [hpcT, hNext, List.length_cons]
      omega
    · intro r hR hAbsent
      exact (hKeepN r hR (fun a ha => hAbsent a (List.mem_cons_of_mem _ ha))).trans
        ((hPreserve r hR).1 (fun hb => hAbsent reg (by simp [hb])))
    · intro r hR hAbsent
      exact (hKeepR r hR (fun a ha => hAbsent a (List.mem_cons_of_mem _ ha))).trans
        ((hPreserve r hR).2 (fun hb => hAbsent reg (by simp [hb])))
    · intro r hMem
      by_cases hRest : (false, r) ∈ rest
      · simpa only [hAddress, hm] using hLoadN r hRest
      · have hHead : (false, r) = (realBank, reg) := (List.mem_cons.mp hMem).resolve_right hRest
        injection hHead with hBank hReg
        subst realBank
        subst r
        have hAbsent (a : ℕ) (ha : (false, a) ∈ rest) : childReg a ≠ childReg reg :=
          hInject (fun he => hRest (he ▸ ha))
        exact (hKeepN _ (Or.inr (Or.inr (hIndex _))) hAbsent).trans hValue
    · intro r hMem
      by_cases hRest : (true, r) ∈ rest
      · simpa only [hAddress, hr] using hLoadR r hRest
      · have hHead : (true, r) = (realBank, reg) := (List.mem_cons.mp hMem).resolve_right hRest
        injection hHead with hBank hReg
        subst realBank
        subst r
        have hAbsent (a : ℕ) (ha : (true, a) ∈ rest) : childReg a ≠ childReg reg :=
          hInject (fun he => hRest (he ▸ ha))
        exact (hKeepR _ (Or.inr (Or.inr (hIndex _))) hAbsent).trans hValue

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

def exactOutputHead (i : ℕ) : ℕ := i + i + i + 1

theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

end AdaptiveRefresh.Main

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

def inputEdgeField (n m : ℕ) (G : Graph) (i field : ℕ) : ℕ :=
  ((initialNatInput n m G)[exactOutputHead i + 2 + field]?).getD 0

theorem edge_field_cells (G : Graph) (i : ℕ) :
    let cells := G.flatMap (fun e => [e.id, e.u, e.v])
    cells[3*i]? = G[i]?.map Edge.id ∧
      cells[3*i+1]? = G[i]?.map Edge.u ∧
      cells[3*i+2]? = G[i]?.map Edge.v := by
  induction G generalizing i with
  | nil => simp
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h0 : 3*(i+1) = (3*i).succ.succ.succ := by omega
      have h1 : 3*(i+1)+1 = (3*i+1).succ.succ.succ := by omega
      have h2 : 3*(i+1)+2 = (3*i+2).succ.succ.succ := by omega
      simpa [h0,h1,h2] using ih i

theorem exactInputEdgeFields (n m : ℕ) (G : Graph) (i : Fin G.length) :
    inputEdgeField n m G i.val 0 = G[i].id ∧
    inputEdgeField n m G i.val 1 = G[i].u ∧
    inputEdgeField n m G i.val 2 = G[i].v := by
  obtain ⟨h0,h1,h2⟩ := edge_field_cells G i.val
  have ha₀ : exactOutputHead i.val + 2 + 0 = (3*i.val).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₁ : exactOutputHead i.val + 2 + 1 = (3*i.val+1).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₂ : exactOutputHead i.val + 2 + 2 = (3*i.val+2).succ.succ.succ := by simp [exactOutputHead_eq]
  simp [inputEdgeField, initialNatInput, ha₀, ha₁, ha₂, h0,h1,h2,
    List.getElem?_eq_getElem i.isLt]

end AdaptiveRefresh.Main

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

open scoped BigOperators

namespace AdaptiveRefresh.Main.Reduction

/-- The two branches read the same packed initial graph representation. -/
theorem weighted_input_fields (n m : ℕ) (ε : ℝ) (G : Graph) (i : Fin G.length) :
    let ns := initialNatInput n m G
    let rs := initialRealInput ε G
    ns[3*i.val+3]?.getD 0 = G[i].id ∧ ns[3*i.val+4]?.getD 0 = G[i].u ∧
    ns[3*i.val+5]?.getD 0 = G[i].v ∧ rs[i.val+1]?.getD 0 = G[i].weight := by
  obtain ⟨hid,hu,hv⟩ := exactInputEdgeFields n m G i
  simp only [inputEdgeField, exactOutputHead_eq] at hid hu hv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, Nat.add_assoc] using hid
  · simpa only [Nat.add_assoc] using hu
  · simpa only [Nat.add_assoc] using hv
  · simp [initialRealInput]

theorem weighted_initialNatInput_length (n m : ℕ) (G : Graph) :
    (initialNatInput n m G).length = 3*G.length+3 := by
  have fields : (G.flatMap (fun e => [e.id,e.u,e.v])).length = 3*G.length := by
    induction G with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp [initialNatInput, fields]

/-- The actual input arrays agree with the initial encoding used by the child. -/
def VirtualInitialBuffer (s : ArithmeticState) (n m : ℕ) (δ : ℝ) (G : Graph) : Prop :=
  s.nr 21 = (initialNatInput n m G).length ∧ s.nr 22 = (initialRealInput δ G).length ∧
  (∀ i < s.nr 21, s.nm (s.nr 17+i) = (initialNatInput n m G)[i]?.getD 0) ∧
  (∀ i < s.nr 22, s.rm (s.nr 18+i) = (initialRealInput δ G)[i]?.getD 0)

theorem virtualInitialBuffer_of_rows (s : ArithmeticState) (n m : ℕ) (δ : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hδ : s.rm (s.nr 18) = δ)
    (hrow : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧
      s.rm (s.nr 18+(j.val+1)) = G[j].weight) :
    VirtualInitialBuffer s n m δ G := by
  refine ⟨hnLen.trans (weighted_initialNatInput_length n m G).symm, ?_, ?_, ?_⟩
  · simpa [initialRealInput, Nat.add_comm] using hrLen
  · intro i hi
    rw [hnLen] at hi
    by_cases hsmall : i < 3
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp [initialNatInput,hn,hm,hg]
    · let j : Fin G.length := ⟨(i-3)/3, by omega⟩
      obtain ⟨nid,nu,nv,rw⟩ := weighted_input_fields n m δ G j
      obtain ⟨mid,mu,mv,mw⟩ := hrow j
      have hc : i = 3*j.val+3 ∨ i = 3*j.val+4 ∨ i = 3*j.val+5 := by
        change i = 3*((i-3)/3)+3 ∨ i = 3*((i-3)/3)+4 ∨ i = 3*((i-3)/3)+5
        omega
      rcases hc with he | he | he
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mid.trans (nid.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mu.trans (nu.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mv.trans (nv.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
  · intro i hi
    rw [hrLen] at hi
    by_cases hzero : i = 0
    · subst i
      simpa [initialRealInput] using hδ
    · let j : Fin G.length := ⟨i-1, by omega⟩
      have he : i = j.val+1 := by change i = i-1+1; omega
      exact (congrArg (fun a => s.rm (s.nr 18+a)) he).trans
        ((hrow j).2.2.2.trans ((weighted_input_fields n m δ G j).2.2.2.symm.trans
          (congrArg (fun a => (initialRealInput δ G)[a]?.getD 0) he.symm)))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def physicalChildCell (s : ArithmeticState) (i : ℕ) :=
  contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell i)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The completed birth record can be passed directly to the checkpoint
simulator. Its update arrays are empty until the first deletion. -/
theorem childBirthArrays (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hη : s.rm (s.nr 18) = η)
    (rows : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧ s.rm (s.nr 18+(j.val+1)) = G[j].weight)
    (emptyN : s.nr 23 = 0) (emptyR : s.nr 24 = 0)
    (space : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56) :
    ChildInputArrays s n m η G ([],[]) := by
  obtain ⟨nl,rl,ncells,rcells⟩ := virtualInitialBuffer_of_rows s n m η G hnLen hrLen hn hm hg hη rows
  refine ⟨⟨nl,?_⟩,⟨rl,?_⟩,⟨emptyN,?_⟩,⟨emptyR,?_⟩,space⟩
  · intro i hi
    simpa [List.getElem?_eq_getElem hi] using ncells i (nl.symm ▸ hi)
  · intro i hi
    simpa [List.getElem?_eq_getElem hi] using rcells i (rl.symm ▸ hi)
  all_goals intro i hi; simp at hi

theorem copyBirthFields_loop (s : ArithmeticState) (count : ℕ)
    (hp : s.pc = 2) (hl : s.halted = false) (remaining : s.nr 30 = count)
    (hz : s.nr 8 = 0) (ho : s.nr 9 = 1) (sep : s.nr 25+count ≤ s.nr 28) :
    let t := (arithmeticStep copyBirthFieldsCode)^[7*count+1] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = s.nr 25+count ∧
      t.nr 28 = s.nr 28+s.nr 29*count ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 13 → j ≠ 25 → j ≠ 28 → j ≠ 30 → t.nr j = s.nr j) ∧
      ∀ i, t.nm i = if s.nr 25 ≤ i ∧ i < s.nr 25+count
        then s.nm (s.nr 28+s.nr 29*(i-s.nr 25)) else s.nm i := by
  let f := arithmeticStep copyBirthFieldsCode
  induction count generalizing s with
  | zero =>
    simp [f,copyBirthFieldsCode,arithmeticStep,hp,hl,remaining,hz,
      show ∀ i, ¬(s.nr 25 ≤ i ∧ i < s.nr 25) from fun i => by omega]
  | succ k ih =>
    let u : ArithmeticState := {s with
      pc := 2
      nr := Function.update (Function.update (Function.update (Function.update s.nr
        13 (s.nm (s.nr 28))) 28 (s.nr 28+s.nr 29)) 25 (s.nr 25+1)) 30 k
      nm := Function.update s.nm (s.nr 25) (s.nm (s.nr 28))}
    have steps : f^[7] s = u := by
      simp [f,u,copyBirthFieldsCode,arithmeticStep,Function.iterate_succ_apply',hp,hl,remaining,hz,ho]
    have sep' : u.nr 25+k ≤ u.nr 28 := by simp [u]; omega
    obtain ⟨pos,live,dst,src,rm,rr,regs,mem⟩ := ih u rfl hl (by simp [u])
      (by simpa [u] using hz) (by simpa [u] using ho) sep'
    dsimp only
    rw [show 7*(k+1)+1 = (7*k+1)+7 by omega,Function.iterate_add_apply,
      show (arithmeticStep copyBirthFieldsCode)^[7] s = u from steps]
    refine ⟨pos,live,?_,?_,rm,rr,?_,?_⟩
    · simpa [u,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using dst
    · simpa [u,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using src
    · intro j h13 h25 h28 h30
      exact (regs j h13 h25 h28 h30).trans (by simp [u,h13,h25,h28,h30])
    · intro i
      rw [mem]
      by_cases start : i = s.nr 25
      · subst i
        simp [u]
      · have inside : s.nr 25+1 ≤ i ∧ i < s.nr 25+1+k ↔
            s.nr 25 ≤ i ∧ i < s.nr 25+(k+1) := by omega
        simp only [u,Function.update_of_ne (by decide : (25 : ℕ) ≠ 30),Function.update_self,
          Function.update_of_ne (by decide : (28 : ℕ) ≠ 30),Function.update_of_ne (by decide : (28 : ℕ) ≠ 25),
          Function.update_of_ne (by decide : (29 : ℕ) ≠ 30),Function.update_of_ne (by decide : (29 : ℕ) ≠ 25),
          Function.update_of_ne (by decide : (29 : ℕ) ≠ 28),Function.update_of_ne (by decide : (29 : ℕ) ≠ 13),
          inside,Function.update_of_ne start]
        by_cases h : s.nr 25 ≤ i ∧ i < s.nr 25+(k+1)
        · have idx : i-s.nr 25 = (i-(s.nr 25+1))+1 := by omega
          have read : s.nr 28+s.nr 29+s.nr 29*(i-(s.nr 25+1)) ≠ s.nr 25 := by omega
          rw [if_pos h,if_pos h,Function.update_of_ne read,idx,Nat.mul_succ]
          congr 1
          omega
        · rw [if_neg h,if_neg h]

theorem copyBirthFields_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (sep : s.nr 25+s.nr 30 ≤ s.nr 28) :
    let t := (arithmeticStep copyBirthFieldsCode)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = s.nr 25+s.nr 30 ∧
      t.nr 28 = s.nr 28+s.nr 29*s.nr 30 ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 13 → j ≠ 25 → j ≠ 28 → j ≠ 30 → t.nr j = s.nr j) ∧
      ∀ i, t.nm i = if s.nr 25 ≤ i ∧ i < s.nr 25+s.nr 30
        then s.nm (s.nr 28+s.nr 29*(i-s.nr 25)) else s.nm i := by
  let u : ArithmeticState := {s with pc := 2,nr := Function.update (Function.update s.nr 8 0) 9 1}
  have setup : (arithmeticStep copyBirthFieldsCode)^[2] s = u := by
    simp [u,copyBirthFieldsCode,arithmeticStep,Function.iterate_succ_apply',hp,hl]
  have loop := copyBirthFields_loop u (s.nr 30) rfl hl (by simp [u]) (by simp [u]) (by simp [u])
    (by simpa [u] using sep)
  dsimp only
  rw [show 7*s.nr 30+3 = (7*s.nr 30+1)+2 by omega,Function.iterate_add_apply,setup]
  obtain ⟨pos,live,dst,src,rm,rr,regs,mem⟩ := loop
  refine ⟨pos,live,by simpa [u] using dst,by simpa [u] using src,rm,rr,?_,by simpa [u] using mem⟩
  intro j h8 h9 h13 h25 h28 h30
  exact (regs j h13 h25 h28 h30).trans (by simp [u,h8,h9])

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem switchRegisters_strength_mem (decomposer child : OnlineProgram) :
    (true,2000) ∈ switchRegistersWithStrength decomposer child := by
  simp [switchRegistersWithStrength]

theorem switchRegisters_le_withStrength (decomposer child : OnlineProgram) (r : Bool × ℕ)
    (mem : r ∈ switchRegisters decomposer child) : r ∈ switchRegistersWithStrength decomposer child := by
  simp [switchRegistersWithStrength,mem]

theorem coreSupport {regs : List (Bool × ℕ)} (ops : List ArithmeticInstruction)
    (q : ArithmeticState) (op : ArithmeticInstruction) (live : q.halted = false)
    (fetch : ops[q.pc]? = some op) (h : RegistersSupported regs q)
    (tracked : ∀ r, writtenRegister op = some r → r ∈ regs) :
    RegistersSupported regs (arithmeticStep ops q) := by
  constructor
  all_goals
    intro i absent
    cases op <;> simp_all [arithmeticStep,writtenRegister,Function.update_apply,h.natural,h.real] <;>
      rintro rfl <;> contradiction

/-- A context encodes the saved registers and the child's ordinary memory
in disjoint cells. Only registers actually written by a program need saving. -/
structure StoredChild (regs : List (Bool × ℕ)) (s q : ArithmeticState) : Prop where
  supported : RegistersSupported regs q
  natReg : ∀ r, (false,r) ∈ regs → s.nm (slotAddressOfRegister s r) = q.nr r
  realReg : ∀ r, (true,r) ∈ regs → s.rm (slotAddressOfRegister s r) = q.rr r
  natMem : (activeChildState s q.pc).nm = q.nm
  realMem : (activeChildState s q.pc).rm = q.rm
  live : q.halted = false

/-- A slot that has never run can use the same restore path as a suspended
child. Its virtual memory and saved registers start at zero. -/
theorem StoredChild.fresh (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (nat : contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0)
    (real : contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0) :
    StoredChild regs s ({} : ArithmeticState) := by
  refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_,?_,?_,rfl⟩
  · intro r _
    exact congrFun nat (savedRegisterCell r)
  · intro r _
    exact congrFun real (savedRegisterCell r)
  · funext i
    exact congrFun nat (childDataCell i)
  · funext i
    exact congrFun real (childDataCell i)

theorem restore_stored_child (leading trailing : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = leading.length) (hl : s.halted = false)
    (old : RegistersSupported regs (activeChildState s 0)) (saved : StoredChild regs s q) :
    let P := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
    activeChildState t q.pc = q := by
  obtain ⟨_,live,nat,real,nframe,rframe,nreg,rreg⟩ := restoreChildRegistersCode_correct leading trailing regs s hp hl
  let P := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
  let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
  have ctrl (j : ℕ) (low : j < 64) (safe : j = 1 ∨ j = 2 ∨ 8 ≤ j) : t.nr j = s.nr j :=
    nframe j safe (by intro r _; unfold childReg; omega)
  have nr : (fun i => t.nr (childReg i)) = q.nr := by
    funext i
    by_cases used : (false,i) ∈ regs
    · exact (nreg i used).trans (saved.natReg i used)
    · have other (r : ℕ) (hr : (false,r) ∈ regs) : childReg r ≠ childReg i := by
        unfold childReg; intro e; exact used ((Nat.add_left_cancel e) ▸ hr)
      exact (nframe _ (Or.inr (Or.inr (by unfold childReg; omega))) other).trans
        ((old.natural i used).trans (saved.supported.natural i used).symm)
  have rr : (fun i => t.rr (childReg i)) = q.rr := by
    funext i
    by_cases used : (true,i) ∈ regs
    · exact (rreg i used).trans (saved.realReg i used)
    · have other (r : ℕ) (hr : (true,r) ∈ regs) : childReg r ≠ childReg i := by
        unfold childReg; intro e; exact used ((Nat.add_left_cancel e) ▸ hr)
      exact (rframe _ (Or.inr (Or.inr (by unfold childReg; omega))) other).trans
        ((old.real i used).trans (saved.supported.real i used).symm)
  change activeChildState t q.pc = q
  change t.nm = _ at nat
  change t.rm = _ at real
  change t.halted = false at live
  simp only [activeChildState,virtualState,nr,rr,nat,real,ctrl 1 (by decide) (by simp),
    ctrl 2 (by decide) (by simp),ctrl 56 (by decide) (by omega),live,← saved.live]
  rw [show (fun i => contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)) = q.nm from saved.natMem,
    show (fun i => contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)) = q.rm from saved.realMem]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Only real register operands interfere with the injected coefficient. -/
def realOperands : OnlineInstruction → List ℕ
  | .core (.realConst d _) | .core (.realLoad d _) | .core (.realStore _ d) => [d]
  | .core (.realAdd d x y) | .core (.realSub d x y) | .core (.realMul d x y) |
    .core (.realDiv d x y) => [d,x,y]
  | .core (.realBranch x y _ _) => [x,y]
  | .inputReal d _ | .updateReal d _ | .uniform d => [d]
  | _ => []

/-- Changing an unused real register commutes with one ordinary RAM step.
The history depends only on the operands the instruction actually reads. -/
theorem onlineStep_unusedRealParameter (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (r : ℕ) (x : ℝ) (s : InteractionState)
    (unused : ∀ op, P[s.machine.pc]? = some op → r ∉ realOperands op) :
    onlineStep P n m b T η G dec S ω (supplyRealParameter r x s) =
      supplyRealParameter r x (onlineStep P n m b T η G dec S ω s) := by
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [supplyRealParameter,onlineStep,stopped]
  cases fetch : P[s.machine.pc]? with
  | none => simp [supplyRealParameter,onlineStep,stopped,fetch]
  | some op =>
    have clean := unused op fetch
    cases op with
    | core ins =>
      have live : s.machine.halted = false := by
        cases h : s.machine.halted <;> simp_all
      cases ins <;>
        simp [realOperands] at clean <;>
        simp [supplyRealParameter,onlineStep,stopped,live,fetch,arithmeticStep,Function.update_apply,
          ne_comm,clean] <;> try (split <;> simp_all) <;> apply Function.update_comm <;> tauto
    | yield =>
      let H := readOutput s.machine
      let hist : History := (s.history.1 ++ [s.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
        s.history.2.1 ++ H.map Edge.weight,s.history.2.2)
      have out : readOutput (supplyRealParameter r x s).machine = H := rfl
      by_cases last : T ≤ s.outputs.length
      · simp [supplyRealParameter,onlineStep,stopped,fetch,out,readOutput,last]
      · cases update : deliver n m b dec s.G (S hist) <;>
          simp [hist,H,readOutput] at update <;>
          simp [supplyRealParameter,onlineStep,stopped,fetch,readOutput,last,update]
    | _ =>
      simp [realOperands] at clean
      simp [supplyRealParameter,onlineStep,stopped,fetch,ne_comm,clean] <;> apply Function.update_comm <;> tauto

set_option maxRecDepth 8192 in
/-- The first use sets the initial sampling rate. The second reconstructs
the maximum degree from the inverse sampling rate. -/
theorem sampledStrength_locations (K : ℕ) :
    (sampledRefreshProgram K)[126]? = some (.core (.realConst 61 ((10000*K : ℕ) : ℚ))) ∧
    (sampledRefreshProgram K)[316]? = some (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) := by
  constructor <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem sampledStrength_replace (K : ℕ) :
    ((sampledRefreshProgram 0).set 126 (.core (.realConst 61 ((10000*K : ℕ) : ℚ)))).set 316
      (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) = sampledRefreshProgram K := by
  rfl

theorem configurableAdditive_step (K coefficient zero n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (scale : s.machine.rr coefficient = (10000*K : ℕ)) (hzero : s.machine.rr zero = 0) :
    onlineStep (configurableAdditiveProgram coefficient zero) n m b T η G dec S ω s =
      onlineStep (sampledRefreshProgram K) n m b T η G dec S ω s := by
  let A := configurableAdditiveProgram coefficient zero
  let B := sampledRefreshProgram K
  have in126 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).1).1
  have in316 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).2).1
  have pa : A[126]? = some (.core (.realAdd 61 coefficient zero)) := by
    simp [A,configurableAdditiveProgram,List.getElem?_set_self in126]
  have pb : A[316]? = some (.core (.realAdd 144 coefficient zero)) := by
    unfold A configurableAdditiveProgram
    apply List.getElem?_set_self
    simpa using in316
  change onlineStep A n m b T η G dec S ω s = onlineStep B n m b T η G dec S ω s
  by_cases done : s.done = true
  · simp [onlineStep,done]
  by_cases halt : s.machine.halted = true
  · simp [onlineStep,halt]
  by_cases here : s.machine.pc = 126
  · simp [onlineStep,arithmeticStep,done,halt,here,pa,B,(sampledStrength_locations K).1,scale,hzero]
  by_cases there : s.machine.pc = 316
  · simp [onlineStep,arithmeticStep,done,halt,there,pb,B,(sampledStrength_locations K).2,scale,hzero]
  have same : A[s.machine.pc]? = B[s.machine.pc]? := by
    simp [A,configurableAdditiveProgram,B,← sampledStrength_replace K,Ne.symm here,Ne.symm there]
  cases fetch : B[s.machine.pc]? with
  | none => simp [onlineStep,done,halt,fetch,same]
  | some op =>
    cases op <;> simp [onlineStep,done,halt,fetch,same,arithmeticStep]

set_option maxRecDepth 8192 in
theorem samplingScratchRegisters :
    ((sampledRefreshProgram 0).all fun op =>
      decide (2000 ∉ realOperands op ∧ 2001 ∉ realOperands op)) = true := by
  decide

theorem sampledScratchUnused (K pc : ℕ) {op : OnlineInstruction}
    (h : (sampledRefreshProgram K)[pc]? = some op) :
    2000 ∉ realOperands op ∧ 2001 ∉ realOperands op := by
  by_cases first : pc = 126
  · subst pc
    rw [(sampledStrength_locations K).1] at h
    cases h
    simp [realOperands]
  by_cases second : pc = 316
  · subst pc
    rw [(sampledStrength_locations K).2] at h
    cases h
    simp [realOperands]
  have found : (sampledRefreshProgram 0)[pc]? = some op := by
    simpa only [← sampledStrength_replace K,List.getElem?_set_ne (Ne.symm first),
      List.getElem?_set_ne (Ne.symm second)] using h
  exact of_decide_eq_true (List.all_eq_true.mp samplingScratchRegisters op (List.mem_of_getElem? found))

/-- The fixed instruction list has exactly the standalone execution with
the selected coefficient. The two reserved registers remain private. -/
theorem configurableAdditive_run (K n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ) :
    let supply := supplyRealParameter 2000 (10000*K : ℕ) ∘ supplyRealParameter 2001 0
    let configured := onlineStep (configurableAdditiveProgram 2000 2001) n m b T η G dec S ω
    let sampled := onlineStep (sampledRefreshProgram K) n m b T η G dec S ω
    configured^[ticks] (supply s) = supply (sampled^[ticks] s) := by
  let supply := supplyRealParameter 2000 (10000*K : ℕ) ∘ supplyRealParameter 2001 0
  let configured := onlineStep (configurableAdditiveProgram 2000 2001) n m b T η G dec S ω
  let sampled := onlineStep (sampledRefreshProgram K) n m b T η G dec S ω
  change configured^[ticks] (supply s) = supply (sampled^[ticks] s)
  induction ticks with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    let t := sampled^[k] s
    have l : (supply t).machine.rr 2000 = (10000*K : ℕ) := by simp [supply,supplyRealParameter]
    have z : (supply t).machine.rr 2001 = 0 := by simp [supply,supplyRealParameter,Function.update_apply]
    change configured (supply t) = supply (sampled t)
    rw [show configured (supply t) = sampled (supply t) from
      configurableAdditive_step K 2000 2001 n m b T η G dec S ω (supply t) l z]
    change sampled (supplyRealParameter 2000 _ (supplyRealParameter 2001 0 t)) =
      supplyRealParameter 2000 _ (supplyRealParameter 2001 0 (sampled t))
    rw [show sampled (supplyRealParameter 2000 _ (supplyRealParameter 2001 0 t)) =
        supplyRealParameter 2000 _ (sampled (supplyRealParameter 2001 0 t)) from
      onlineStep_unusedRealParameter _ n m b T η G dec S ω 2000 _ _
        (fun _ h => (sampledScratchUnused K _ h).1)]
    rw [show sampled (supplyRealParameter 2001 0 t) = supplyRealParameter 2001 0 (sampled t) from
      onlineStep_unusedRealParameter _ n m b T η G dec S ω 2001 0 t
        (fun _ h => (sampledScratchUnused K _ h).2)]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def smallDivisor (three : Bool) : ℕ := if three then 3 else 2

/-- If the current prefix is the quotient at the preceding scale, the
comparison in the RAM determines its next low bit. -/
theorem quotientPrefixStep (d x k : ℕ) (hd : 0 < d) :
    let prefix' := x/(d*2^(k+1))
    let trial := 2*prefix'+1
    (if d*trial*2^k ≤ x then trial else 2*prefix') = x/(d*2^k) := by
  let base := d*2^k
  have pos : 0 < base := by dsimp [base]; positivity
  have scale : d*2^(k+1) = base*2 := by simp [base,pow_succ,Nat.mul_assoc]
  rw [scale,← Nat.div_div_eq_div_mul]
  let q := x/base
  have qr := Nat.mod_add_div q 2
  have rem := Nat.mod_lt q (by decide : 0 < 2)
  have cmp : d*(2*(q/2)+1)*2^k ≤ x ↔ 2*(q/2)+1 ≤ q := by
    change _ ↔ 2*(q/2)+1 ≤ x/base
    rw [Nat.le_div_iff_mul_le pos]
    have eq : d*(2*(q/2)+1)*2^k = (2*(q/2)+1)*base := by dsimp [base]; ring
    rw [eq]
  change (if d*(2*(q/2)+1)*2^k ≤ x then 2*(q/2)+1 else 2*(q/2)) = q
  by_cases accept : d*(2*(q/2)+1)*2^k ≤ x
  · rw [if_pos accept]
    have h := cmp.mp accept
    omega
  · rw [if_neg accept]
    have h : ¬ 2*(q/2)+1 ≤ q := fun h => accept (cmp.mpr h)
    omega

theorem schedulerQuotientScale (three : Bool) (s : ArithmeticState) (k : ℕ)
    (hp : s.pc = 7) (hl : s.halted = false) (left : s.nr 12 = k)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) :
    let t := (arithmeticStep (schedulerQuotientCode three))^[4*k+1] s
    t = {s with
      pc := 11
      nr := Function.update (Function.update s.nr 11 (s.nr 11*2^k)) 12 0} := by
  let f := arithmeticStep (schedulerQuotientCode three)
  induction k generalizing s with
  | zero =>
    change f^[1] s = _
    have h12 : Function.update s.nr 12 0 = s.nr := by
      funext j
      by_cases h : j = 12 <;> simp [Function.update_apply,h,left]
    simp [f,schedulerQuotientCode,arithmeticStep,hp,hl,left,zero,h12]
  | succ k ih =>
    let u : ArithmeticState := {s with
      pc := 7
      nr := Function.update (Function.update s.nr 11 (s.nr 11+s.nr 11)) 12 k}
    have steps : f^[4] s = u := by
      simp [f,u,schedulerQuotientCode,arithmeticStep,Function.iterate_succ_apply',hp,hl,left,zero,one]
    have later := ih u rfl hl (by simp [u]) (by simpa [u] using zero) (by simpa [u] using one)
    change f^[4*(k+1)+1] s = _
    rw [show 4*(k+1)+1 = (4*k+1)+4 by omega,Function.iterate_add_apply,steps]
    change f^[4*k+1] u = _ at later
    rw [later]
    simp [u,pow_succ]
    funext i
    by_cases a : i = 11 <;> by_cases b : i = 12 <;> simp [a,b] <;> ring

theorem schedulerQuotient_correct (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (initial : s.nr 33 = s.nr 31/(smallDivisor three * 2^bits)) :
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j) := by
  let f := arithmeticStep (schedulerQuotientCode three)
  induction bits generalizing s with
  | zero =>
    refine ⟨1,by omega,?_⟩
    simp [f,schedulerQuotientCode,Function.iterate_one,arithmeticStep,hp,hl,left,hz] at initial ⊢
    exact initial
  | succ k ih =>
    let d := smallDivisor three
    let low := 2*s.nr 33
    let trial := low+1
    let u : ArithmeticState := {s with
      pc := 7
      nr := Function.update (Function.update (Function.update (Function.update (Function.update
        s.nr 32 k) 33 low) 10 trial) 11 (d*trial)) 12 k}
    have beforeScale : f^[7] s = u := by
      cases three
      all_goals
        simp [f,u,d,low,trial,smallDivisor,schedulerQuotientCode,arithmeticStep,
          Function.iterate_succ_apply',hp,hl,left,hz,ho]
        funext j
        by_cases a : j = 11 <;> simp [Function.update_apply,a,Nat.two_mul] <;> omega
    let v : ArithmeticState := {u with
      pc := 11
      nr := Function.update (Function.update u.nr 11 (d*trial*2^k)) 12 0}
    have scaled : f^[4*k+1] u = v := by
      have reach := schedulerQuotientScale three u k rfl hl (by simp [u])
        (by simpa [u] using hz) (by simpa [u] using ho)
      change f^[4*k+1] u = _ at reach
      rw [reach]
      simp [v,u]
    let accept := d*trial*2^k ≤ s.nr 31
    let nextCost := if accept then 3 else 2
    let w : ArithmeticState := {v with
      pc := 0
      nr := if accept then Function.update v.nr 33 trial else v.nr}
    have choose : f^[nextCost] v = w := by
      by_cases h : accept <;>
        simp [f,accept,nextCost,w,v,u,schedulerQuotientCode,arithmeticStep,Function.iterate_succ_apply',hl,h,hz]
    have unchanged (j : ℕ) (a : j ≠ 10) (b : j ≠ 11) (c : j ≠ 12) (e : j ≠ 32) (g : j ≠ 33) :
        w.nr j = s.nr j := by
      by_cases mark : accept <;> simp [mark,w,v,u,a,b,c,e,g]
    have budget : w.nr 32 = k := by by_cases mark : accept <;> simp [mark,w,v,u]
    have num := unchanged 31 (by decide) (by decide) (by decide) (by decide) (by decide)
    have next : w.nr 33 = w.nr 31/(d*2^k) := by
      rw [num]
      have step := quotientPrefixStep d (s.nr 31) k (by cases three <;> decide)
      change s.nr 33 = s.nr 31/(d*2^(k+1)) at initial
      rw [← initial] at step
      by_cases mark : accept <;> simpa [w,v,u,mark,accept,trial,low] using step
    obtain ⟨ticks,cost,res⟩ := ih w rfl hl budget
      ((unchanged 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz)
      ((unchanged 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ho) next
    have within : nextCost ≤ 3 := by dsimp [nextCost]; split <;> decide
    refine ⟨ticks+(nextCost+(4*k+1+7)),?_,?_⟩
    · have lower : k*(11+4*k) ≤ k*(11+4*(k+1)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.succ_mul k (11+4*(k+1))]
      omega
    · rw [Function.iterate_add_apply f ticks (nextCost+(4*k+1+7)),
        Function.iterate_add_apply f nextCost (4*k+1+7),
        Function.iterate_add_apply f (4*k+1) 7,beforeScale,scaled,choose]
      obtain ⟨pc,live,quot,nat,real,regs,safe⟩ := res
      exact ⟨pc,live,quot.trans (congrArg (· / d) num),nat,real,regs,
        fun j a b c e g => (safe j a b c e g).trans (unchanged j a b c e g)⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem coreAt_targets {lower base : ℕ} (places : lower ≤ base)
    (code : List ArithmeticInstruction) :
    ∀ op ∈ coreAt base code, SchedulerTargetsAtLeast lower op := by
  intro op h
  obtain ⟨ins,_,rfl⟩ := List.mem_map.mp h
  cases ins <;> simp [SchedulerTargetsAtLeast,relocateBranch] <;> omega

theorem restoreRegisters_targets (lower base : ℕ) (regs : List (Bool × ℕ)) (fits : lower ≤ base) :
    ∀ op ∈ (restoreChildRegistersCode base regs).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  induction regs generalizing base with
  | nil => simp [restoreChildRegistersCode]
  | cons r rs ih =>
    obtain ⟨bank,index⟩ := r
    intro op h
    simp only [restoreChildRegistersCode,List.map_append,List.mem_append] at h
    rcases h with localBlock|later
    · apply coreAt_targets fits _ op
      simpa only [coreAt,List.map_map,Function.comp_def] using localBlock
    · exact ih (base+14) (by omega) op later

theorem schedulerBootCode_length (base K entry : ℕ) : (schedulerBootCode base K entry).length = 80 := by
  simp [schedulerBootCode,samplingStrengthCode,coreAt,storeLogArenaCode_length,decomposerInputSetup,
    decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights]

theorem schedulerResume_targets (lower base : ℕ) (targets : List ℕ) (placed : lower ≤ base)
    (inside : ∀ target ∈ targets, lower ≤ target) :
    ∀ op ∈ (resumeDispatchCode base targets).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op := by
  induction targets generalizing base with
  | nil =>
    intro op h
    simp [resumeDispatchCode] at h
    subst op
    trivial
  | cons target rest ih =>
    intro op h
    have head := inside target (by simp)
    have tail : ∀ t ∈ rest, lower ≤ t := fun t ht => inside t (List.mem_cons_of_mem _ ht)
    simp only [resumeDispatchCode,List.map_append,List.mem_append] at h
    rcases h with h|h
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;> omega
    · exact ih (base+3) (by omega) tail op h

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- A compiled child occupies its logical end address plus one halt
sentinel. This is independent of the callback target. -/
theorem expanderCompiledChild_length (leading trailing child : OnlineProgram) (callback : ℕ) :
    (compiledSchedulerChild leading callback child trailing).length =
      schedulerChildEntry leading.length child child.length + 1 + trailing.length := by
  simp [compiledSchedulerChild, schedulerChildEntry, blocks_length, Nat.add_assoc]
  omega

/-- A privately compiled child has a suffix that does not depend on the
length of the code after it. -/
theorem expanderCompiledChild_nested (leading child middle next suffix : OnlineProgram)
    (callback finish stop start : ℕ) (hStart : leading.length = start) :
    ∃ front trailing, front.length = start ∧
      compiledSchedulerChild
        (compiledSchedulerChild (compiledSchedulerChild leading callback child []) finish middle [])
        stop next suffix =
          compiledSchedulerChild front callback child trailing := by
  let L := compiledSchedulerChild leading callback child []
  let M := compiledSchedulerChild L finish middle []
  let tail := blocks (schedulerChildEntry L.length middle) finish 0 middle ++
    [.core .halt] ++ blocks (schedulerChildEntry M.length next) stop 0 next ++ [.core .halt] ++ suffix
  refine ⟨leading, tail, hStart, ?_⟩
  simp only [tail, L, M, compiledSchedulerChild, List.append_nil, List.append_assoc]

/-- Recover the linker prefix needed by the existing child simulation. -/
theorem expanderCoordinator_sampledLayout (D q samplingK : ℕ) :
    let addresses := expanderCoordinatorAddresses D q samplingK
    ∃ leading trailing : OnlineProgram,
      leading.length = addresses.sampledChild ∧
      expanderCoordinatorProgram D q samplingK =
        compiledSchedulerChild leading addresses.sampledCallback
          (configurableAdditiveProgram 2000 2001) trailing := by
  dsimp only
  unfold expanderCoordinatorAddresses expanderCoordinatorProgram expanderCoordinatorAssembly
  dsimp only
  apply expanderCompiledChild_nested
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_cons, List.length_nil, schedulerBootCode_length, Nat.add_assoc, Nat.zero_add, Nat.add_zero]

theorem expanderCompiledChild_outer (leading child next body : OnlineProgram)
    (callback stop start : ℕ) (hStart : leading.length = start) :
    ∃ front trailing, front.length = start ∧
      compiledSchedulerChild (compiledSchedulerChild leading callback child []) stop next body =
        compiledSchedulerChild front callback child trailing := by
  let M := compiledSchedulerChild leading callback child []
  let tail := blocks (schedulerChildEntry M.length next) stop 0 next ++ [.core .halt] ++ body
  refine ⟨leading, tail, hStart, ?_⟩
  simp only [tail, M, compiledSchedulerChild, List.append_nil, List.append_assoc]

theorem expanderCoordinator_exactLayout (D q samplingK : ℕ) :
    let addresses := expanderCoordinatorAddresses D q samplingK
    ∃ leading trailing : OnlineProgram,
      leading.length = addresses.exactChild ∧
      expanderCoordinatorProgram D q samplingK =
        compiledSchedulerChild leading addresses.replay exactStorageOnlineProgram trailing := by
  dsimp only
  unfold expanderCoordinatorAddresses expanderCoordinatorProgram expanderCoordinatorAssembly
  dsimp only
  apply expanderCompiledChild_outer
  rw [expanderCompiledChild_length]
  simp only [List.length_nil, Nat.add_zero]
  congr 2
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_cons, List.length_nil, schedulerBootCode_length, Nat.add_assoc, Nat.zero_add, Nat.add_zero]

theorem expanderCompiledChild_direct (leading child body : OnlineProgram)
    (callback start : ℕ) (hStart : leading.length = start) :
    ∃ front trailing, front.length = start ∧
      compiledSchedulerChild leading callback child body =
        compiledSchedulerChild front callback child trailing :=
  ⟨leading, body, hStart, rfl⟩

theorem expanderCoordinator_scanLayout (D q samplingK : ℕ) :
    let addresses := expanderCoordinatorAddresses D q samplingK
    ∃ leading trailing : OnlineProgram,
      leading.length = addresses.restartScan ∧
      expanderCoordinatorProgram D q samplingK =
        compiledSchedulerChild leading addresses.restart expanderRestartScanChild trailing := by
  dsimp only
  unfold expanderCoordinatorAddresses expanderCoordinatorProgram expanderCoordinatorAssembly
  dsimp only
  apply expanderCompiledChild_direct
  rw [expanderCompiledChild_length]
  simp only [expanderCompiledChild_length, List.length_nil, Nat.add_zero]
  congr 4
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_cons, List.length_nil, schedulerBootCode_length, Nat.add_assoc, Nat.zero_add, Nat.add_zero]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem done_step_adds_output (P : OnlineProgram) (n m T : ℕ) (eta : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPending : s.done = false) (hFinish : (onlineStep P n m 0 T eta G true S tape s).done = true) :
    s.outputs.length < (onlineStep P n m 0 T eta G true S tape s).outputs.length := by
  by_cases stopped : s.machine.halted = true
  · simp [onlineStep, hPending, stopped] at hFinish
  have hLive : s.machine.halted = false := Bool.eq_false_iff.mpr stopped
  cases hCode : P[s.machine.pc]? with
  | none => simp [onlineStep, hPending, hLive, hCode] at hFinish
  | some op =>
      by_cases yield : op = .yield
      · subst op
        rw [onlineStep_yield_outputs P n m 0 T eta G true S tape s hPending hLive hCode]
        simp
      · have eq := onlineStep_nonYield_done P n m 0 T eta G true S tape s hCode yield
        rw [eq, hPending] at hFinish
        contradiction

/-- Only a public yield can change the live graph. A passage between
outputs therefore preserves the graph on which the child is working. -/
theorem expanderGraph_of_sameOutputCount (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (birth : Graph) (S : Strategy) (tape : BucketTape) (start : InteractionState) (ticks : ℕ) :
    let step := onlineStep P n m 0 T eta birth true S tape
    ((step^[ticks]) start).outputs.length = start.outputs.length →
      ((step^[ticks]) start).G = start.G := by
  let step := onlineStep P n m 0 T eta birth true S tape
  have monotone (i : ℕ) : start.outputs.length ≤ ((step^[i]) start).outputs.length := by
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (onlineStep_outputs_prefix P n m 0 T eta birth true S tape _).length_le
  change ((step^[ticks]) start).outputs.length = _ → ((step^[ticks]) start).G = _
  induction ticks with
  | zero => intro _; rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro count
      let u := (step^[i]) start
      have noGrowth : (step u).outputs.length = u.outputs.length := by
        have oneStep := (onlineStep_outputs_prefix P n m 0 T eta birth true S tape u).length_le
        change (step u).outputs.length = start.outputs.length at count
        apply Nat.le_antisymm
        · rw [count]; exact monotone i
        · exact oneStep
      have beforeCount : u.outputs.length = start.outputs.length := noGrowth.symm.trans count
      suffices (step u).G = u.G from this.trans (ih beforeCount)
      by_cases inactive : u.done = true ∨ u.machine.halted = true
      · simp [step, onlineStep, inactive]
      have hDone : u.done = false := Bool.eq_false_iff.mpr (not_or.mp inactive).1
      have hLive : u.machine.halted = false := Bool.eq_false_iff.mpr (not_or.mp inactive).2
      cases fetch : P[u.machine.pc]? with
      | none => simp [step, onlineStep, inactive, fetch]
      | some op =>
          by_cases isYield : op = .yield
          · subst op
            have added := onlineStep_yield_outputs P n m 0 T eta birth true S tape u hDone hLive fetch
            change (step u).outputs = _ at added
            rw [added, List.length_append, List.length_singleton] at noGrowth
            omega
          · exact (onlineStep_nonYield_fields P n m 0 T eta birth true S tape u hDone hLive fetch isYield).1

/-- A standalone child that eventually stops has a further output
from each prefix at which it is still running. -/
theorem expanderNextChildOutput_of_done {P : OnlineProgram}
    {n m T : ℕ} {eta : ℝ} {G : Graph} {S : Strategy} {tape : BucketTape}
    (start stop : ℕ) (hStop : (interaction P n m 0 T eta G true S tape stop).done = true)
    (hPending : (interaction P n m 0 T eta G true S tape start).done = false) :
    ∃ ticks,
      let s := interaction P n m 0 T eta G true S tape start
      s.outputs.length < ((onlineStep P n m 0 T eta G true S tape)^[ticks] s).outputs.length := by
  let step := onlineStep P n m 0 T eta G true S tape
  let s := interaction P n m 0 T eta G true S tape start
  have time : start ≤ stop := by
    by_contra bad
    have frozen := interaction_after_inactive P n m 0 T eta G true S tape
      (Nat.le_of_lt (Nat.lt_of_not_ge bad)) (Or.inl hStop)
    have eq := congrArg InteractionState.done frozen
    rw [hPending, hStop] at eq
    contradiction
  let span := stop - start
  have hEnd : (step^[span] s).done = true := by
    have hSum : span + start = stop := Nat.sub_add_cancel time
    rw [show (step^[span] s) = interaction P n m 0 T eta G true S tape stop by
      dsimp only [s, interaction, step]
      rw [← Function.iterate_add_apply, hSum]]
    exact hStop
  have finish (k : ℕ) (hk : (step^[k] s).done = true) : s.outputs.length < (step^[k] s).outputs.length := by
    induction k with
    | zero => exact False.elim (Bool.noConfusion (hPending.symm.trans hk))
    | succ k ih =>
        let u := step^[k] s
        have hNext : (step u).done = true := by rwa [Function.iterate_succ_apply'] at hk
        have first : s.outputs.length ≤ u.outputs.length := by
          have hPrefix := interaction_outputs_prefix P n m 0 T eta G true S tape
            (show start ≤ k + start by omega)
          have eq : interaction P n m 0 T eta G true S tape (k+start) = u := by
            simp only [interaction, Function.iterate_add_apply, step, u, s]
          rw [eq] at hPrefix
          exact hPrefix.length_le
        rw [Function.iterate_succ_apply']
        cases hDone : u.done
        · exact first.trans_lt (done_step_adds_output P n m T eta G S tape u hDone hNext)
        · exact (ih hDone).trans_le (onlineStep_outputs_prefix P n m 0 T eta G true S tape u).length_le
  exact ⟨span, finish span hEnd⟩

theorem expanderNextChildOutput {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {eta : ℝ} {G : Graph} {S : Strategy} {tape : BucketTape}
    {Q : Graph → Graph → Prop}
    (hSuccess : Successful P B n m 0 T eta G true S Q tape) (start : ℕ)
    (hPending : (interaction P n m 0 T eta G true S tape start).done = false) :
    ∃ ticks,
      let s := interaction P n m 0 T eta G true S tape start
      s.outputs.length < ((onlineStep P n m 0 T eta G true S tape)^[ticks] s).outputs.length := by
  obtain ⟨stop, hStop, _, _, _, _, _⟩ := hSuccess
  exact expanderNextChildOutput_of_done start stop hStop hPending

/-- The compiled coefficient registers do not change the child's graph,
history or output sequence. Reuse the next-output witness from its
audited standalone execution. -/
theorem expanderConfiguredChildNext {B : ResourceBounds} {K n m T : ℕ} {eta : ℝ}
    {G : Graph} {S : Strategy} {tape : BucketTape} {Q : Graph → Graph → Prop}
    (hSuccess : Successful (sampledRefreshProgram K) B n m 0 T eta G true S Q tape) (start : ℕ)
    (hPending : (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start).done = false) :
    let supply := supplyRealParameter 2000 (10000 * K : ℕ) ∘ supplyRealParameter 2001 0
    let s := supply (interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start)
    ∃ ticks, s.outputs.length <
      ((onlineStep (configurableAdditiveProgram 2000 2001) n m 0 T eta G true S tape)^[ticks] s).outputs.length := by
  obtain ⟨ticks, hMore⟩ := expanderNextChildOutput hSuccess start hPending
  let raw := interaction (sampledRefreshProgram K) n m 0 T eta G true S tape start
  let supply := supplyRealParameter 2000 (10000 * K : ℕ) ∘ supplyRealParameter 2001 0
  refine ⟨ticks, ?_⟩
  change (supply raw).outputs.length <
    ((onlineStep (configurableAdditiveProgram 2000 2001) n m 0 T eta G true S tape)^[ticks]
      (supply raw)).outputs.length
  rw [configurableAdditive_run K n m 0 T eta G true S tape raw ticks]
  exact hMore

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderExact_ignoresCoefficient :
    ∀ op ∈ exactStorageOnlineProgram, 2000 ∉ realOperands op := by
  decide

/-- The first-phase seed is harmless in exact mode. The exact child
does not read or overwrite the sampled child's coefficient register. -/
theorem expanderExact_coefficient_run (n m T : ℕ) (eta coefficient : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (s : InteractionState) (ticks : ℕ) :
    let step := onlineStep exactStorageOnlineProgram n m 0 T eta G true S tape
    step^[ticks] (supplyRealParameter 2000 coefficient s) =
      supplyRealParameter 2000 coefficient (step^[ticks] s) := by
  let step := onlineStep exactStorageOnlineProgram n m 0 T eta G true S tape
  induction ticks with
  | zero => rfl
  | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact onlineStep_unusedRealParameter exactStorageOnlineProgram n m 0 T eta G true S tape
        2000 coefficient _ (fun op hOp => expanderExact_ignoresCoefficient op (List.mem_of_getElem? hOp))

theorem expanderExactChildNext (n m T : ℕ) (eta coefficient : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (hValid : ValidGraph n G) (hUnit : UnweightedInput G)
    (start : ℕ)
    (hPending : (interaction exactStorageOnlineProgram n m 0 T eta G true S tape start).done = false) :
    let s := supplyRealParameter 2000 coefficient
      (interaction exactStorageOnlineProgram n m 0 T eta G true S tape start)
    ∃ ticks, s.outputs.length <
      ((onlineStep exactStorageOnlineProgram n m 0 T eta G true S tape)^[ticks] s).outputs.length := by
  obtain ⟨stop, _, hStop, _, _⟩ := exactStorage_run_terminates n m T eta G S tape hValid hUnit
  obtain ⟨ticks, hNext⟩ := expanderNextChildOutput_of_done start stop hStop hPending
  refine ⟨ticks, ?_⟩
  rw [expanderExact_coefficient_run]
  exact hNext

/-- A live yield inherits the timed exact output at its position in an
audited terminating execution. This works for the standalone exact
child and the sampler's clipped branch. -/
theorem expanderExactCheckpoint_of_terminal (P : OnlineProgram) (n m T first : ℕ)
    (eta : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (tick stop : ℕ)
    (finish : (interaction P n m 0 T eta G true S tape stop).done = true)
    (frames : ∀ j o, (interaction P n m 0 T eta G true S tape stop).outputs[j]? = some o →
      o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = first + 27 * j) :
    let s := interaction P n m 0 T eta G true S tape tick
    s.done = false → s.machine.halted = false → P[s.machine.pc]? = some .yield →
      s.G.Sublist G ∧ (readOutput s.machine).Perm s.G ∧
      s.work + 1 = first + 27 * s.outputs.length := by
  let run := interaction P n m 0 T eta G true S tape
  let s := run tick
  dsimp only
  intro hDone hLive hYield
  have earlier : tick < stop := by
    by_contra! late
    have inactive := interaction_after_inactive P n m 0 T eta G true S tape late (Or.inl finish)
    have same := congrArg InteractionState.done inactive
    rw [hDone, finish] at same
    contradiction
  let snapshot : Snapshot := ⟨s.G, readOutput s.machine, s.work + 1⟩
  have output : (run (tick + 1)).outputs = s.outputs ++ [snapshot] := by
    have next : run (tick + 1) = onlineStep P n m 0 T eta G true S tape s := by
      simp only [run, s, interaction, Function.iterate_succ_apply']
    rw [next]
    exact onlineStep_yield_outputs P n m 0 T eta G true S tape s hDone hLive hYield
  have prefixAt := interaction_outputs_prefix P n m 0 T eta G true S tape (Nat.succ_le_of_lt earlier)
  change (run (tick + 1)).outputs <+: (run stop).outputs at prefixAt
  obtain ⟨tail, hTail⟩ := prefixAt
  have found : (run stop).outputs[s.outputs.length]? = some snapshot := by
    rw [← hTail, output, List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  exact frames s.outputs.length snapshot found

theorem expanderExactCheckpoint (n m T : ℕ) (eta : ℝ) (G : Graph) (S : Strategy)
    (tape : BucketTape) (hValid : ValidGraph n G) (hUnit : UnweightedInput G) (tick : ℕ) :
    let P := exactStorageOnlineProgram
    let run := interaction P n m 0 T eta G true S tape
    let s := run tick
    s.done = false → s.machine.halted = false → P[s.machine.pc]? = some .yield →
      s.G.Sublist G ∧ (readOutput s.machine).Perm s.G ∧
      s.work + 1 = 11 + 22 * G.length + 27 * s.outputs.length := by
  obtain ⟨stop, _, finish, _, frames⟩ := exactStorage_run_terminates n m T eta G S tape hValid hUnit
  exact expanderExactCheckpoint_of_terminal exactStorageOnlineProgram n m T (11 + 22 * G.length)
    eta G S tape tick stop finish frames

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopPhase.layout {x : ExpanderLoopInput} (p : ExpanderLoopPhase x) :
    ∃ leading trailing, leading.length = p.entry ∧
      x.program = compiledSchedulerChild leading p.callback p.program trailing := by
  cases mode : p.sampled
  · simpa [ExpanderLoopPhase.entry, ExpanderLoopPhase.callback, ExpanderLoopPhase.program, mode] using
      expanderCoordinator_exactLayout x.D x.q x.strength
  · simpa [ExpanderLoopPhase.entry, ExpanderLoopPhase.callback, ExpanderLoopPhase.program, mode] using
      expanderCoordinator_sampledLayout x.D x.q x.strength

theorem ExpanderLoopPhase.sampledRun {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (sampled : p.sampled = true) (tick : ℕ) :
    ((p.childStep tapes)^[tick]) p.seed = supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
      (supplyRealParameter 2001 0 (interaction (sampledRefreshProgram x.childStrength) x.n p.birth.length
        0 p.birth.length x.eta p.birth true (p.response tapes) (tapes p.slot) tick)) := by
  have zero : supplyRealParameter 2001 0 ({G := p.birth} : InteractionState) = {G := p.birth} := by
    have point : Function.update (fun _ : ℕ => (0 : ℝ)) 2001 0 = fun _ => 0 := by
      funext j
      simp [Function.update_apply]
    simp [supplyRealParameter, point]
  simpa only [ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, ExpanderLoopPhase.seed,
    sampled, if_true, Function.comp_apply, zero, interaction] using
    configurableAdditive_run x.childStrength x.n p.birth.length 0 p.birth.length
      x.eta p.birth true (p.response tapes) (tapes p.slot) ({G := p.birth} : InteractionState) tick

theorem ExpanderLoopPhase.exactRun {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (exactMode : p.sampled = false) (tick : ℕ) :
    ((p.childStep tapes)^[tick]) p.seed = supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
      (interaction exactStorageOnlineProgram x.n p.birth.length 0 p.birth.length
        x.eta p.birth true (p.response tapes) (tapes p.slot) tick) := by
  simpa only [ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, ExpanderLoopPhase.seed,
    exactMode, Bool.false_eq_true, if_false, interaction] using
    expanderExact_coefficient_run x.n p.birth.length p.birth.length x.eta
      ((10000 * x.childStrength : ℕ) : ℝ) p.birth (p.response tapes) (tapes p.slot)
      ({G := p.birth} : InteractionState) tick

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_activatedRegister {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores) :
    (x.run tapes q.callbackTick).1.machine.nr 1 = q.slot.val :=
  (a.runFrame.control 1 (by decide)).trans
    ((a.registers 1 (by decide)).trans (ready.slot.trans (congrArg Fin.val a.slot).symm))

/-- The public receive only writes its two natural message words.
Their endpoint is strictly before the protected context floor. -/
theorem expanderLoop_receiveHigh {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores) :
    ∀ i ≥ (x.run tapes tick).1.machine.nr 56,
      (x.run tapes mounted).1.machine.nm i = (x.run tapes tick).1.machine.nm i :=
  a.high

/-- A public deletion has a sublist live graph. This carries the
phase's ancestry even when edges have the same pair of endpoints. -/
theorem expanderLoop_deletionSublist {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id : ℕ} (d : ExpanderLoopDeletion x tapes tick firstWork id) :
    (x.run tapes (tick+1)).1.G.Sublist (x.run tapes tick).1.G := by
  classical
  have accepted := d.accepted
  by_cases found : ∃ e ∈ (x.run tapes tick).1.G, e.id = id
  · have same : (x.run tapes tick).1.G.filter (fun e => e.id ≠ id) = (x.run tapes (tick+1)).1.G := by
      simpa [deliver, found] using accepted
    rw [← same]
    exact List.filter_sublist
  · simp [deliver, found] at accepted

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory VehicleRoutingSurvey.Routing

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

theorem schedulerBirthWords_of_arrays {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg) :
    schedulerBirthWords s = initialNatInput n m G := ready.initN.ofFn_eq

theorem unitEdgeWords_input (G : Graph) (unit : UnweightedInput G) :
    unitEdgeWords (G.flatMap fun e => [e.id,e.u,e.v]) = G := by
  induction G with
  | nil => rfl
  | cons edge rest ih =>
    have head : edge.weight = 1 := unit edge (by simp)
    have tail : UnweightedInput rest := fun v hv => unit v (List.mem_cons_of_mem _ hv)
    cases edge with
    | mk id u v w =>
      change w = 1 at head
      simp [unitEdgeWords,ih tail,head]

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Those phase tapes observed through read counters produce the same
parent state as the routed tape execution used in the probability bound. -/
theorem expanderBirthState_eq_routed {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape) (ticks : ℕ) :
    let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    (expanderBirthState P n m T eps G S tapes ticks).1 = (routed^[ticks] ({G := G}, tapes)).1 := by
  have h := routedReadRun_tape_view (schedulerDrawStates P)
    (fun s x => onlineStep P n m 0 T eps G true S (fun _ => x) s)
    (schedulerActiveSlot slots) tapes {G := G} (fun _ => 0) ticks
  have hEmpty : unreadActivationTapes tapes (fun _ => 0) = tapes := by
    funext j i
    simp [unreadActivationTapes]
  dsimp only at h
  rw [hEmpty] at h
  exact (congrArg Prod.fst h).symm

/-- A witness at the first entry suffices. Later visits to the same
compiled address need no separate analysis. -/
theorem expanderBirthData_first {slots : ℕ} (P : OnlineProgram) (n m T entry : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (slot : Fin (slots + 1))
    (tapes : Fin (slots + 1) → BucketTape) (time : ℕ)
    (hHit : expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes time))
    (hBefore : ∀ i < time, ¬ expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes i)) :
    expanderBirthData P n m T entry eps G S slot tapes =
      (true, schedulerBirthWords (expanderBirthState P n m T eps G S tapes time).1) := by
  classical
  let hist : History := ([], [], [])
  let hit (_ : History) t := expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes t)
  let selected := replayIndex hit hist
  have hSelected : hit hist selected := replayIndex_spec hit hist ⟨time, hHit⟩
  have hLE : selected ≤ time := by
    change Nat.find (replayHit_exists hit hist) ≤ time
    exact Nat.find_min' _ (Or.inl hHit)
  have hTime : selected = time := by
    apply hLE.antisymm
    exact Nat.le_of_not_gt fun h => hBefore selected h hSelected
  change (if hit hist selected then
    (true, schedulerBirthWords (expanderBirthState P n m T eps G S tapes selected).1)
    else (false, [])) = _
  rw [if_pos hSelected, hTime]

/-- At the first fresh entry the verified input buffers supply the
precise birth words used in the conditional probability theorem. -/
theorem expanderBirthData_first_arrays {slots : ℕ} (P : OnlineProgram) (n m T entry : ℕ)
    (eps eta : ℝ) (G birth : Graph) (S : Strategy) (slot : Fin (slots + 1))
    (tapes : Fin (slots + 1) → BucketTape) (time : ℕ)
    (hHit : expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes time))
    (hBefore : ∀ i < time, ¬ expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes i))
    (hInput : ChildInputArrays (expanderBirthState P n m T eps G S tapes time).1.machine
      n birth.length eta birth ([], [])) :
    expanderBirthData P n m T entry eps G S slot tapes = (true, initialNatInput n birth.length birth) := by
  rw [expanderBirthData_first P n m T entry eps G S slot tapes time hHit hBefore]
  rw [schedulerBirthWords_of_arrays hInput]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderDeliveryTrace_projects {slots : ℕ} (callback : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots + 1) → BucketTape) (tick : ℕ) :
    let trace := expanderDeliveryTrace callback P n m T eps G S tapes tick
    (trace.1.1, trace.2) = expanderBirthState P n m T eps G S tapes tick := by
  classical
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let jump := routedReadStep draw (schedulerActiveSlot slots) advance tapes
  let monitor := routedReadStep (Prod.fst ⁻¹' draw)
    (fun p : SchedulerMonitor slots => schedulerActiveSlot slots p.1)
    (monitorScheduler slots callback callback advance) tapes
  let project (p : SchedulerMonitor slots × (Fin (slots + 1) → ℕ)) := (p.1.1, p.2)
  have step (p : SchedulerMonitor slots × (Fin (slots + 1) → ℕ)) :
      project (monitor p) = jump (project p) := by
    by_cases hDraw : p.1.1 ∈ draw
    · simp [project, monitor, jump, routedReadStep, routedTapeStep, monitorScheduler, hDraw]
    · simp [project, monitor, jump, routedReadStep, monitorScheduler, hDraw]
  let init : SchedulerMonitor slots × (Fin (slots + 1) → ℕ) :=
    (({G := G}, fun _ => 0), fun _ => 0)
  change project (monitor^[tick] init) = jump^[tick] (project init)
  induction tick with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]

theorem expanderChildRecordedDraw (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) (ticks : ℕ) :
    let s := interaction P n m 0 T eta G true S tape ticks
    ∀ j < s.history.2.2.length, s.history.2.2[j]? = some (tape j) := by
  let start : InteractionState := {G := G}
  let step := onlineStep P n m 0 T eta G true S tape
  change ∀ j < ((step^[ticks]) start).history.2.2.length,
    ((step^[ticks]) start).history.2.2[j]? = some (tape j)
  induction ticks with
  | zero => simp [start]
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      let u := (step^[i]) start
      rcases onlineStep_draws P n m 0 T eta G true S tape u with same | appended
      · change (step u).history.2.2 = u.history.2.2 at same
        change ∀ j < (step u).history.2.2.length, (step u).history.2.2[j]? = _
        rw [same]
        exact ih
      · change (step u).history.2.2 = u.history.2.2 ++ [tape u.history.2.2.length] at appended
        change ∀ j < (step u).history.2.2.length, (step u).history.2.2[j]? = _
        rw [appended]
        intro j limit
        by_cases hOld : j < u.history.2.2.length
        · rw [List.getElem?_append_left hOld]
          exact ih j hOld
        · have atEnd : j = u.history.2.2.length := by
            simp only [List.length_append, List.length_singleton] at limit
            omega
          rw [atEnd, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl

theorem expanderChildReplayTape (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) (ticks : ℕ)
    (h : History)
    (draws : h.2.2 = (interaction P n m 0 T eta G true S tape ticks).history.2.2) :
    ∀ i < h.2.2.length, tape i = replayTape h i := by
  intro i hi
  have bound : i < (interaction P n m 0 T eta G true S tape ticks).history.2.2.length := draws ▸ hi
  have recorded : h.2.2[i]? = some (tape i) := by
    rw [draws]
    exact expanderChildRecordedDraw P n m T eta G S tape ticks i bound
  simp [replayTape, recorded]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The induced strategy's callback ordinal counts actual pauses of its
own slot. A coordinator segment can prove the ordinal by listing its
visits to that address. -/
theorem expanderDeliveryTrace_count {slots : ℕ} (callback : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (slot : Fin (slots + 1)) (start length : ℕ) :
    let draw := schedulerDrawStates P
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw draw advance (fun u => popActivationTape (schedulerActiveSlot slots u))
    let state i := ((routed^[i]) (({G := G} : InteractionState), tapes)).1
    let hit i := (state i).machine.pc = callback ∧ schedulerActiveSlot slots (state i) = slot
    (expanderDeliveryTrace callback P n m T eps G S tapes (start + length)).1.2 slot =
      (expanderDeliveryTrace callback P n m T eps G S tapes start).1.2 slot +
        ((List.range length).filter fun i => decide (hit (start + i))).length := by
  classical
  let trace := expanderDeliveryTrace callback P n m T eps G S tapes
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let routed := optionalSchedulerDraw draw advance (fun u => popActivationTape (schedulerActiveSlot slots u))
  let state i := ((routed^[i]) (({G := G} : InteractionState), tapes)).1
  let hit i := (state i).machine.pc = callback ∧ schedulerActiveSlot slots (state i) = slot
  have same (i : ℕ) : (trace i).1.1 = state i := by
    have p := congrArg Prod.fst (expanderDeliveryTrace_projects callback P n m T eps G S tapes i)
    exact p.trans (expanderBirthState_eq_routed P n m T eps G S tapes i)
  have nextCount (i : ℕ) : (trace (i + 1)).1.2 slot =
      (trace i).1.2 slot + if hit i then 1 else 0 := by
    let p := trace i
    have next : trace (i + 1) =
        routedReadStep (Prod.fst ⁻¹' draw) (fun p : SchedulerMonitor slots => schedulerActiveSlot slots p.1)
          (monitorScheduler slots callback callback advance) tapes p := by
      simp only [trace, expanderDeliveryTrace, Function.iterate_succ_apply', p, draw, advance]
    have pEq : p.1.1 = state i := same i
    have increments :
        (trace (i + 1)).1.2 slot =
          (if p.1.1.machine.pc = callback then
            Function.update p.1.2 (schedulerActiveSlot slots p.1.1)
              (p.1.2 (schedulerActiveSlot slots p.1.1) + 1) else p.1.2) slot := by
      rw [next]
      by_cases hDraw : p.1.1 ∈ draw <;>
        simp [routedReadStep, routedTapeStep, monitorScheduler, schedulerPauseEvent, draw, hDraw]
    rw [increments]
    change _ = p.1.2 slot + if hit i then 1 else 0
    unfold hit
    rw [← pEq]
    by_cases hPC : p.1.1.machine.pc = callback
    · by_cases hSlot : schedulerActiveSlot slots p.1.1 = slot
      · simp [hPC, hSlot]
      · have reverse : slot ≠ schedulerActiveSlot slots p.1.1 := Ne.symm hSlot
        simp [hPC, hSlot, reverse, Function.update_apply]
    · simp [hPC]
  change (trace (start + length)).1.2 slot =
    (trace start).1.2 slot + ((List.range length).filter fun i => decide (hit (start + i))).length
  induction length with
  | zero => simp
  | succ k ih =>
      have next : (trace (start + (k + 1))).1.2 slot =
          (trace (start + k)).1.2 slot + if hit (start + k) then 1 else 0 :=
        nextCount (start + k)
      rw [next, ih, List.range_succ, List.filter_append, List.length_append]
      by_cases h : hit (start + k) <;> simp [h, Nat.add_assoc]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open Classical in
theorem expanderAdvance_draw_length (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (u : InteractionState) (x : ℝ) :
    (onlineStep P n m 0 T eps G true S (fun _ => x) u).history.2.2.length =
      u.history.2.2.length + if u ∈ schedulerDrawStates P then 1 else 0 := by
  classical
  by_cases done : u.done = true
  · simp [onlineStep, schedulerDrawStates, done]
  have hDone : u.done = false := Bool.eq_false_of_not_eq_true done
  by_cases halted : u.machine.halted = true
  · simp [onlineStep, schedulerDrawStates, hDone, halted]
  have hHalted : u.machine.halted = false := Bool.eq_false_of_not_eq_true halted
  cases fetched : P[u.machine.pc]? with
  | none => simp [onlineStep, schedulerDrawStates, hDone, hHalted, fetched]
  | some op =>
      cases op <;> simp [onlineStep, schedulerDrawStates, hDone, hHalted, fetched]
      split
      · rfl
      · split <;> rfl

/-- If a passage draws from only one slot, its slot counter increases
by exactly the number of draws appended to the public history. -/
theorem expanderReadRun_count {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (s : InteractionState) (seen : Fin (slots + 1) → ℕ) (slot : Fin (slots + 1)) (ticks : ℕ) :
    let draw := schedulerDrawStates P
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let trace k := (routedReadStep draw (schedulerActiveSlot slots) advance tapes)^[k] (s, seen)
    (∀ k < ticks, (trace k).1 ∈ draw → schedulerActiveSlot slots (trace k).1 = slot) →
    (trace ticks).2 slot + s.history.2.2.length = seen slot + (trace ticks).1.history.2.2.length := by
  classical
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let step := routedReadStep draw (schedulerActiveSlot slots) advance tapes
  let trace k := step^[k] (s, seen)
  change (∀ k < ticks, (trace k).1 ∈ draw → schedulerActiveSlot slots (trace k).1 = slot) → _
  have lengthStep (u : InteractionState) (x : ℝ) :
      (advance u x).history.2.2.length = u.history.2.2.length + if u ∈ draw then 1 else 0 :=
    expanderAdvance_draw_length P n m T eps G S u x
  change _ → (trace ticks).2 slot + s.history.2.2.length = seen slot + (trace ticks).1.history.2.2.length
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
      intro own
      have previous := ih (fun i hi => own i (Nat.lt_succ_of_lt hi))
      let p := trace k
      have next : trace (k + 1) = step p := Function.iterate_succ_apply' step k (s, seen)
      rw [next]
      change p.2 slot + s.history.2.2.length = seen slot + p.1.history.2.2.length at previous
      by_cases hDraw : p.1 ∈ draw
      · have active : schedulerActiveSlot slots p.1 = slot := own k (Nat.lt_succ_self k) hDraw
        simp only [step, routedReadStep, routedTapeStep, hDraw, if_true, active, Function.update_self,
          lengthStep]
        omega
      · simp only [step, routedReadStep, hDraw, if_false, lengthStep, Nat.add_zero]
        exact previous

/-- A deterministic coordinator passage leaves every read counter
unchanged, even when it switches the active slot along the way. -/
theorem expanderReadRun_noDraw {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (s : InteractionState) (seen : Fin (slots + 1) → ℕ) (ticks : ℕ) :
    let draw := schedulerDrawStates P
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let t := (routedReadStep draw (schedulerActiveSlot slots) advance tapes)^[ticks] (s, seen)
    t.1.history.2.2.length = s.history.2.2.length → t.2 = seen := by
  classical
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let step := routedReadStep draw (schedulerActiveSlot slots) advance tapes
  let trace k := step^[k] (s, seen)
  have lengthStep (u : InteractionState) (x : ℝ) :
      (advance u x).history.2.2.length = u.history.2.2.length + if u ∈ draw then 1 else 0 :=
    expanderAdvance_draw_length P n m T eps G S u x
  have next (k : ℕ) : trace (k + 1) = step (trace k) := Function.iterate_succ_apply' step k (s, seen)
  have lengthTrace (k : ℕ) : (trace (k + 1)).1.history.2.2.length =
      (trace k).1.history.2.2.length + if (trace k).1 ∈ draw then 1 else 0 := by
    rw [next]
    by_cases hit : (trace k).1 ∈ draw <;>
      simp only [step, routedReadStep, routedTapeStep, hit, if_true, if_false, lengthStep]
  have mono : Monotone (fun k => (trace k).1.history.2.2.length) := by
    apply monotone_nat_of_le_succ
    intro k
    change (trace k).1.history.2.2.length ≤ (trace (k + 1)).1.history.2.2.length
    rw [lengthTrace]
    exact Nat.le_add_right _ _
  change (trace ticks).1.history.2.2.length = s.history.2.2.length → (trace ticks).2 = seen
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
      intro hCount
      have before : s.history.2.2.length ≤ (trace k).1.history.2.2.length := mono (Nat.zero_le k)
      have same : (trace k).1.history.2.2.length = s.history.2.2.length := by
        rw [lengthTrace] at hCount
        omega
      have noHit : (trace k).1 ∉ draw := by
        intro hit
        rw [lengthTrace, same, if_pos hit] at hCount
        omega
      rw [next]
      simpa only [step, routedReadStep, noHit, if_false] using ih same

/-- A slot remains fresh as long as every draw in the executed prefix
selects a different slot. -/
theorem expanderReadRun_preserves_other {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → BucketTape) (start : State × (Slot → ℕ)) (slot : Slot) (ticks : ℕ) :
    let trace k := (routedReadStep draw select advance tapes)^[k] start
    (∀ k < ticks, (trace k).1 ∈ draw → select (trace k).1 ≠ slot) →
    (trace ticks).2 slot = start.2 slot := by
  classical
  let step := routedReadStep draw select advance tapes
  let trace k := step^[k] start
  change (∀ k < ticks, (trace k).1 ∈ draw → select (trace k).1 ≠ slot) → _
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
      intro avoids
      have last : trace (k + 1) = step (trace k) := Function.iterate_succ_apply' step k start
      have prev := ih (fun i hi => avoids i (Nat.lt_succ_of_lt hi))
      change (trace (k+1)).2 slot = start.2 slot
      change (trace k).2 slot = start.2 slot at prev
      rw [last]
      by_cases hit : (trace k).1 ∈ draw
      · have other := (avoids k (Nat.lt_succ_self k) hit).symm
        simpa only [step, routedReadStep, routedTapeStep, hit, if_true, Function.update_of_ne other] using prev
      · simpa only [step, routedReadStep, hit, if_false] using prev

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderCoordinatorCallbackCode (D q K : ℕ) : OnlineProgram :=
  let A := expanderCoordinatorAddresses D q K
  [.core (.natConst 8 (expanderCoordinatorClippedTarget D q K)),
    .core (.natBranch 54 8 A.replay (A.sampledCallback + 2))] ++
    expanderPhaseCallback A.replay A.dispatch

theorem expanderPublication_tail (front scan callback dispatch prepare replay tail : OnlineProgram)
    (restart publication resume : ℕ)
    (hLength : (compiledSchedulerChild front restart scan []).length +
      callback.length + dispatch.length + prepare.length + replay.length = publication) :
    ∃ pre, pre.length = publication ∧ compiledSchedulerChild front restart scan
      (callback ++ (dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish publication resume ++ tail))))) =
      pre ++ (expanderPhasePublish publication resume ++ tail) := by
  let pre := compiledSchedulerChild front restart scan [] ++ callback ++ dispatch ++ prepare ++ replay
  refine ⟨pre, ?_, ?_⟩
  · simpa only [pre, List.length_append] using hLength
  · simp only [pre, compiledSchedulerChild, List.append_nil, List.append_assoc]

/-- The coordinator exposes exactly the public yield and deletion
forwarding block proved by the publication and resume lemmas. -/
theorem expanderCoordinator_publicationAndResume (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    (∃ pre tail, pre.length = A.publication ∧ expanderCoordinatorProgram D q K =
      pre ++ (expanderPhasePublish A.publication A.resume ++
        ((resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).map .core ++ tail))) ∧
    (∃ front rest : OnlineProgram, front.length = A.replay ∧
      expanderCoordinatorProgram D q K =
        front ++ expanderCoreAt A.replay expanderPrepareReplayCode ++
          expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode ++ (.yield :: rest)) ∧
    (∃ front rest : OnlineProgram, front.length = A.sampledCallback ∧
      expanderCoordinatorProgram D q K = front ++ expanderCoordinatorCallbackCode D q K ++ rest) ∧
    (∃ front : OnlineProgram, front.length = A.restart ∧ expanderCoordinatorProgram D q K =
      front ++ expanderRestartContinuation A.restart A.exactChild A.sampledChild
        (switchRegistersWithStrength (exactStorageOnlineProgram ++ expanderRestartScanChild)
          (configurableAdditiveProgram 2000 2001))) ∧
    (∃ front rest : OnlineProgram, front.length = A.dispatch ∧
      expanderCoordinatorProgram D q K =
        embedCoreBlock front expanderCoordinatorDispatchCode
          ([.core (.jump A.replay), .core (.jump A.restartScan), .core (.jump A.restartScan)] ++ rest)) := by
  let A := expanderCoordinatorAddresses D q K
  let sampled := configurableAdditiveProgram 2000 2001
  let exactChild := exactStorageOnlineProgram
  let scan := expanderRestartScanChild
  let initial := expanderInitialDispatch 10 10
  let load := expanderDenseBootstrap initial [] D q K A.initialization
  let seed := expanderLocalCapacity.map OnlineInstruction.core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild A.exactChild A.sampledChild]
  let sampledPrefix := load ++ seed
  let exactPrefix := compiledSchedulerChild sampledPrefix A.sampledCallback sampled []
  let scanPrefix := compiledSchedulerChild exactPrefix A.replay exactChild []
  let callback := expanderCoordinatorCallbackCode D q K
  let dispatch := expanderCoreAt A.dispatch expanderCoordinatorDispatchCode ++
    [.core (.jump A.replay), .core (.jump A.restartScan), .core (.jump A.restartScan)]
  let prepare := expanderCoreAt A.replay expanderPrepareReplayCode
  let replay := expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode
  let resume := (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).map OnlineInstruction.core
  let tail := expanderRestartContinuation A.restart A.exactChild A.sampledChild
    (switchRegistersWithStrength (exactChild ++ scan) sampled)
  have hProgram : expanderCoordinatorProgram D q K = compiledSchedulerChild scanPrefix A.restart scan
      (callback ++ (dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++
        (resume ++ tail)))))) := by
    simp only [scanPrefix, exactPrefix, sampledPrefix, load, seed, callback, dispatch, prepare,
      replay, resume, tail, expanderCoordinatorCallbackCode, expanderCoordinatorClippedTarget,
      sampled, exactChild, scan, initial, A, expanderCoordinatorProgram,
      expanderCoordinatorTargets, expanderCoordinatorAddresses, expanderCoordinatorAssembly, List.append_assoc]
  have hLoad : load.length = A.initialization := by
    unfold load A expanderCoordinatorAddresses expanderCoordinatorAssembly
    simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
      List.length_nil, schedulerBootCode_length, Nat.add_zero, initial]
  have hSampled : sampledPrefix.length = A.sampledChild := by
    have size : A.sampledChild = A.initialization +
        (expanderLocalCapacity.length + expanderSeedPhaseCode.length + 1) := by
      unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
      rfl
    simp only [sampledPrefix, seed, List.length_append, List.length_map, List.length_cons,
      List.length_nil, hLoad, size]
  have hExact : exactPrefix.length = A.exactChild := by
    simp only [exactPrefix, expanderCompiledChild_length, hSampled, List.length_nil, Nat.add_zero]
    unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hScan : scanPrefix.length = A.restartScan := by
    simp only [scanPrefix, expanderCompiledChild_length, hExact, List.length_nil, Nat.add_zero]
    unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hCallback : (compiledSchedulerChild scanPrefix A.restart scan []).length = A.sampledCallback := by
    simp only [expanderCompiledChild_length, hScan, List.length_nil, Nat.add_zero]
    unfold A scan expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hLength : (compiledSchedulerChild scanPrefix A.restart scan []).length + callback.length +
      dispatch.length + prepare.length + replay.length = A.publication := by
    have hPublication : A.publication = A.sampledCallback + 4 + expanderCoordinatorDispatchCode.length + 3 +
        expanderPrepareReplayCode.length + expanderOutputLogCode.length := by
      unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
      rfl
    rw [hCallback, hPublication]
    simp only [callback, dispatch, prepare, replay, expanderCoordinatorCallbackCode, expanderCoreAt, expanderPhaseCallback, List.length_append,
      List.length_map, List.length_cons, List.length_nil]
    omega
  obtain ⟨pre, hPre, hTail⟩ := expanderPublication_tail scanPrefix scan callback dispatch prepare replay
    (resume ++ tail) A.restart A.publication A.resume hLength
  refine ⟨⟨pre, tail, hPre, hProgram.trans hTail⟩, ?_, ?_, ?_, ?_⟩
  · let front := compiledSchedulerChild scanPrefix A.restart scan [] ++ callback ++ dispatch
    refine ⟨front, (expanderPhasePublish A.publication A.resume).tail ++ (resume ++ tail), ?_, ?_⟩
    · have hReplay : A.replay = A.sampledCallback + 4 + expanderCoordinatorDispatchCode.length + 3 := by
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      rw [show front.length = _ from List.length_append, List.length_append, hCallback, hReplay]
      simp only [callback, dispatch, expanderCoordinatorCallbackCode, expanderCoreAt, expanderPhaseCallback,
        List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · rw [hProgram]
      simp only [front, prepare, replay, compiledSchedulerChild, List.append_nil, List.append_assoc]
      rfl
  · refine ⟨compiledSchedulerChild scanPrefix A.restart scan [],
      dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++ (resume ++ tail)))),
      hCallback, ?_⟩
    rw [hProgram]
    simp only [callback, compiledSchedulerChild, List.append_nil, List.append_assoc]
  · let front := pre ++ expanderPhasePublish A.publication A.resume ++ resume
    refine ⟨front, ?_, ?_⟩
    · have hResume : A.resume = A.publication + (expanderPhasePublish A.publication A.resume).length := by
        have lengths : (expanderPhasePublish A.publication A.resume).length =
            (expanderPhasePublish 0 0).length := by simp [expanderPhasePublish]
        rw [lengths]
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      have hRestart : A.restart = A.resume + (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).length := by
        unfold A expanderCoordinatorTargets expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      change front.length = A.restart
      rw [show front.length = (pre ++ expanderPhasePublish A.publication A.resume).length + resume.length
          from List.length_append, List.length_append, hPre, ← hResume,
        show resume.length = (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).length
          from List.length_map _]
      exact hRestart.symm
    · simpa only [front, tail, sampled, exactChild, scan, List.append_assoc] using hProgram.trans hTail
  · let front := compiledSchedulerChild scanPrefix A.restart scan [] ++ callback
    have hFront : front.length = A.dispatch := by
      have hDispatch : A.dispatch = A.sampledCallback + 4 := by
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      rw [show front.length = _ from List.length_append, hCallback, hDispatch]
      rfl
    refine ⟨front, prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++ (resume ++ tail))),
      hFront, ?_⟩
    rw [hProgram]
    unfold embedCoreBlock
    rw [hFront]
    simp only [front, dispatch, expanderCoreAt, compiledSchedulerChild, List.append_nil,
      List.append_assoc] <;> rfl

theorem expanderCoordinator_replayLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ front rest : OnlineProgram, front.length = A.replay ∧
      expanderCoordinatorProgram D q K =
        front ++ expanderCoreAt A.replay expanderPrepareReplayCode ++
          expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode ++
          (.yield :: rest) := by
  obtain ⟨front, rest, hLen, hCode⟩ := (expanderCoordinator_publicationAndResume D q K).2.1
  -- The common linker suffix begins with the coordinator's public yield.
  exact ⟨front, rest, hLen, hCode⟩

theorem expanderCoordinator_callbackLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ front rest : OnlineProgram, front.length = A.sampledCallback ∧
      expanderCoordinatorProgram D q K = front ++ expanderCoordinatorCallbackCode D q K ++ rest :=
  (expanderCoordinator_publicationAndResume D q K).2.2.1

theorem expanderCoordinator_restartLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ front : OnlineProgram, front.length = A.restart ∧ expanderCoordinatorProgram D q K =
      front ++ expanderRestartContinuation A.restart A.exactChild A.sampledChild
        (switchRegistersWithStrength (exactStorageOnlineProgram ++ expanderRestartScanChild)
          (configurableAdditiveProgram 2000 2001)) :=
  (expanderCoordinator_publicationAndResume D q K).2.2.2.1

theorem expanderCoordinator_publicationLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ pre post, pre.length = A.publication ∧ expanderCoordinatorProgram D q K =
      pre ++ expanderPhasePublish A.publication A.resume ++ post := by
  obtain ⟨pre, tail, hLen, hLayout⟩ := (expanderCoordinator_publicationAndResume D q K).1
  exact ⟨pre, _, hLen, by simpa only [List.append_assoc] using hLayout⟩

def expanderYieldTag : OnlineInstruction → Bool
  | .yield => true
  | _ => false

theorem expanderYield_has_successor (P : OnlineProgram) (j : ℕ)
    (hLast : P.getLast? ≠ some .yield) (hYield : P[j]? = some .yield) : j + 1 < P.length := by
  have inside : j < P.length := (List.getElem?_eq_some_iff.mp hYield).1
  by_contra! last
  have atEnd : j = P.length - 1 := by omega
  exact hLast (by rw [List.getLast?_eq_getElem?, ← atEnd, hYield])

set_option maxRecDepth 8192 in
theorem expanderSampled_savedTarget (D q K pc : ℕ)
    (hYield : (configurableAdditiveProgram 2000 2001)[pc]? = some .yield) :
    schedulerChildEntry (expanderCoordinatorAddresses D q K).sampledChild
      (configurableAdditiveProgram 2000 2001) (pc + 1) ∈ expanderCoordinatorTargets D q K := by
  have inside := expanderYield_has_successor _ pc (by
    intro atEnd
    have tag := congrArg (Option.map expanderYieldTag) atEnd
    change some false = some true at tag
    contradiction) hYield
  unfold expanderCoordinatorTargets expanderResumeTargets
  exact List.mem_append_left _ (List.mem_map.mpr ⟨pc + 1, List.mem_range.mpr inside, rfl⟩)

theorem expanderExact_savedTarget (D q K pc : ℕ)
    (hYield : exactStorageOnlineProgram[pc]? = some .yield) :
    schedulerChildEntry (expanderCoordinatorAddresses D q K).exactChild
      exactStorageOnlineProgram (pc + 1) ∈ expanderCoordinatorTargets D q K := by
  have inside := expanderYield_has_successor _ pc (by
    intro atEnd
    have tag := congrArg (Option.map expanderYieldTag) atEnd
    change some false = some true at tag
    contradiction) hYield
  unfold expanderCoordinatorTargets expanderResumeTargets
  exact List.mem_append_right _ (List.mem_map.mpr ⟨pc + 1, List.mem_range.mpr inside, rfl⟩)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopInput.run_add (x : ExpanderLoopInput) (tapes : x.Tapes) (start duration : ℕ) :
    x.run tapes (start + duration) = (x.step^[duration]) (x.run tapes start) := by
  unfold ExpanderLoopInput.run
  rw [Nat.add_comm start duration, Function.iterate_add_apply]

theorem ExpanderLoopPhase.read_owned {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (start finish : ℕ) (hTime : start ≤ finish)
    (owns : ∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∈ schedulerDrawStates x.program →
      schedulerActiveSlot x.slots (x.run tapes i).1 = p.slot) :
    (p.trace tapes finish).2 p.slot + (x.run tapes start).1.history.2.2.length =
      (p.trace tapes start).2 p.slot + (x.run tapes finish).1.history.2.2.length := by
  let read i := expanderBirthState x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  let step := routedReadStep (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u) tapes
  have project (i : ℕ) : ((p.trace tapes i).1.1, (p.trace tapes i).2) = read i :=
    expanderDeliveryTrace_projects x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have states (i : ℕ) : (read i).1 = (x.run tapes i).1 :=
    expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have counters (i : ℕ) : (read i).2 = (p.trace tapes i).2 := (congrArg Prod.snd (project i)).symm
  have advance (k : ℕ) : (step^[k]) (read start) = read (start + k) := by
    change (step^[k]) ((step^[start]) _) = (step^[start + k]) _
    rw [Nat.add_comm start k, Function.iterate_add_apply]
  have owned (k : ℕ) (hk : k < finish - start) :
      ((step^[k]) (read start)).1 ∈ schedulerDrawStates x.program →
        schedulerActiveSlot x.slots ((step^[k]) (read start)).1 = p.slot := by
    rw [advance, states]
    exact owns (start + k) (by omega) (by omega)
  have count := expanderReadRun_count x.program x.n x.m x.T x.eps x.graph x.strategy tapes
    (read start).1 (read start).2 p.slot (finish - start) owned
  change (((step^[finish - start]) (read start)).2 p.slot + (read start).1.history.2.2.length =
    (read start).2 p.slot + ((step^[finish - start]) (read start)).1.history.2.2.length) at count
  rw [advance, Nat.add_sub_of_le hTime, states, states, counters, counters] at count
  exact count

theorem ExpanderLoopInput.outputs_mono (x : ExpanderLoopInput) (tapes : x.Tapes) :
    Monotone (fun i => (x.run tapes i).1.outputs.length) := by
  classical
  apply monotone_nat_of_le_succ
  intro k
  change (x.run tapes k).1.outputs.length ≤ (x.run tapes (k + 1)).1.outputs.length
  rw [x.run_add tapes k 1, Function.iterate_one]
  unfold ExpanderLoopInput.step optionalSchedulerDraw
  split <;> apply List.IsPrefix.length_le <;> apply onlineStep_outputs_prefix

theorem ExpanderLoopInput.acceptedYieldWork {x : ExpanderLoopInput} (tapes : x.Tapes) (tick : ℕ)
    (pc : (x.run tapes tick).1.machine.pc = x.addresses.publication)
    (opened : (x.run tapes tick).1.done = false)
    (live : (x.run tapes tick).1.machine.halted = false) :
    (x.run tapes (tick+1)).1.work = (x.run tapes tick).1.work + 1 := by
  obtain ⟨front, tail, index, layout⟩ := expanderCoordinator_publicationLayout x.D x.q x.strength
  have fetch : x.program[(x.run tapes tick).1.machine.pc]? = some .yield := by
    change (expanderCoordinatorProgram x.D x.q x.strength)[(x.run tapes tick).1.machine.pc]? = _
    rw [pc, layout, ← index, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have noDraw : (x.run tapes tick).1 ∉ schedulerDrawStates x.program := by
    simp [schedulerDrawStates, fetch]
  rw [x.run_add tapes tick 1, Function.iterate_one]
  simp only [ExpanderLoopInput.step, optionalSchedulerDraw, if_neg noDraw]
  simp [onlineStep, opened, live, fetch] <;> (repeat' split) <;> rfl

theorem ExpanderLoopInput.noPublicBefore (x : ExpanderLoopInput) (tapes : x.Tapes) (lo hi : ℕ)
    (published : (x.run tapes hi).1.outputs = (x.run tapes lo).1.outputs)
    (opened : (x.run tapes hi).1.done = false) (live : (x.run tapes hi).1.machine.halted = false) :
    ∀ i, lo ≤ i → i < hi → (x.run tapes i).1.machine.pc ≠ x.addresses.publication := by
  classical
  intro i lower upper atPub
  let state := x.run tapes i
  have frozen : state.1.done = true ∨ state.1.machine.halted = true → x.step state = state := by
    intro stopped
    have noDraw : state.1 ∉ schedulerDrawStates x.program := by
      rcases stopped with h | h <;> simp [schedulerDrawStates, h]
    simp [ExpanderLoopInput.step, optionalSchedulerDraw, noDraw, onlineStep, stopped]
  have active : state.1.done = false ∧ state.1.machine.halted = false := by
    by_contra! stopped
    have stopped' : state.1.done = true ∨ state.1.machine.halted = true := by
      cases h : state.1.done <;> cases l : state.1.machine.halted <;> simp_all
    have eq : x.run tapes hi = state := by
      rw [show hi = i + (hi - i) by omega, x.run_add]
      exact Function.iterate_fixed (frozen stopped') _
    rw [← eq] at stopped'
    simp only [opened, live, Bool.false_eq_true, or_self] at stopped'
  obtain ⟨front, tail, hFront, layout⟩ := expanderCoordinator_publicationLayout x.D x.q x.strength
  have fetch : x.program[state.1.machine.pc]? = some .yield := by
    change (expanderCoordinatorProgram x.D x.q x.strength)[state.1.machine.pc]? = _
    change state.1.machine.pc = x.addresses.publication at atPub
    rw [layout, atPub, ← hFront, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have noDraw : state.1 ∉ schedulerDrawStates x.program := by
    simp [schedulerDrawStates, fetch]
  have add : (x.run tapes (i + 1)).1.outputs.length = state.1.outputs.length + 1 := by
    rw [x.run_add tapes i 1, Function.iterate_one]
    change (x.step state).1.outputs.length = state.1.outputs.length + 1
    simp only [ExpanderLoopInput.step, optionalSchedulerDraw, if_neg noDraw]
    rw [onlineStep_yield_outputs _ _ _ _ _ _ _ _ _ _ _ active.1 active.2 fetch,
      List.length_append, List.length_singleton]
  have a := x.outputs_mono tapes lower
  have b := x.outputs_mono tapes (Nat.succ_le_of_lt upper)
  change (x.run tapes (i+1)).1.outputs.length ≤ (x.run tapes hi).1.outputs.length at b
  rw [add, published] at b
  change state.1.outputs.length + 1 ≤ (x.run tapes lo).1.outputs.length at b
  change (x.run tapes lo).1.outputs.length ≤ state.1.outputs.length at a
  omega

/-- A passage with equal draw-history lengths at both endpoints
neither consumes a tape word nor changes a slot's read counter. -/
theorem expanderLoop_noDrawAt {x : ExpanderLoopInput} {tapes : x.Tapes}
    {start finish : ℕ}
    (same : (x.run tapes finish).1.history.2.2.length = (x.run tapes start).1.history.2.2.length) :
    ∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∉ schedulerDrawStates x.program := by
  classical
  have after (i : ℕ) :
      (x.run tapes (i+1)).1.history.2.2.length = (x.run tapes i).1.history.2.2.length +
        (if (x.run tapes i).1 ∈ schedulerDrawStates x.program then 1 else 0) := by
    rw [x.run_add tapes i 1, Function.iterate_one]
    simp only [ExpanderLoopInput.step, optionalSchedulerDraw]
    split
    · rename_i h
      simpa only [if_pos h] using expanderAdvance_draw_length x.program x.n x.m x.T x.eps x.graph x.strategy
        (x.run tapes i).1 (popActivationTape (schedulerActiveSlot x.slots (x.run tapes i).1) (x.run tapes i).2).1
    · rename_i h
      simpa only [if_neg h] using expanderAdvance_draw_length x.program x.n x.m x.T x.eps x.graph x.strategy
        (x.run tapes i).1 0
  have growth : Monotone (fun i => (x.run tapes i).1.history.2.2.length) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [after]
    omega
  intro i lo hi draw
  have le₁ := growth lo
  change (x.run tapes start).1.history.2.2.length ≤ (x.run tapes i).1.history.2.2.length at le₁
  have le₂ := growth (Nat.succ_le_of_lt hi)
  change (x.run tapes (i+1)).1.history.2.2.length ≤ (x.run tapes finish).1.history.2.2.length at le₂
  rw [after, if_pos draw, same] at le₂
  omega

theorem expanderLoop_noDrawInterval {x : ExpanderLoopInput} {tapes : x.Tapes}
    {start finish : ℕ} (time : start ≤ finish)
    (same : (x.run tapes finish).1.history.2.2.length = (x.run tapes start).1.history.2.2.length) :
    (x.run tapes finish).2 = (x.run tapes start).2 := by
  have noDraw := expanderLoop_noDrawAt same
  have unchanged (k : ℕ) (kTime : start+k ≤ finish) : (x.run tapes (start+k)).2 = (x.run tapes start).2 := by
    induction k with
    | zero => rfl
    | succ i ih =>
        rw [show start+(i+1) = (start+i)+1 by omega, x.run_add tapes (start+i) 1, Function.iterate_one]
        simp only [ExpanderLoopInput.step, optionalSchedulerDraw, if_neg (noDraw (start+i) (by omega) (by omega))]
        exact ih (by omega)
  simpa only [Nat.add_sub_of_le time] using unchanged (finish-start) (by omega)

theorem ExpanderLoopPhase.read_preserved {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (start duration : ℕ)
    (hDraws : (x.run tapes (start + duration)).1.history.2.2.length =
        (x.run tapes start).1.history.2.2.length) :
    (p.trace tapes (start + duration)).2 = (p.trace tapes start).2 := by
  let read i := expanderBirthState x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  let step := routedReadStep (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u) tapes
  have project (i : ℕ) : ((p.trace tapes i).1.1, (p.trace tapes i).2) = read i :=
    expanderDeliveryTrace_projects x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have states (i : ℕ) : (read i).1 = (x.run tapes i).1 :=
    expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have advance : read (start + duration) = (step^[duration]) (read start) := by
    change (step^[start + duration]) _ = (step^[duration]) ((step^[start]) _)
    rw [Nat.add_comm start duration, Function.iterate_add_apply]
  have unchanged : ((step^[duration]) (read start)).1.history.2.2.length =
      (read start).1.history.2.2.length := by rwa [← advance, states, states]
  have counters := expanderReadRun_noDraw x.program x.n x.m x.T x.eps x.graph x.strategy tapes
    (read start).1 (read start).2 duration unchanged
  change ((step^[duration]) (read start)).2 = (read start).2 at counters
  rw [← advance] at counters
  exact (congrArg Prod.snd (project (start + duration))).trans
    (counters.trans (congrArg Prod.snd (project start)).symm)

theorem ExpanderLoopPhase.callback_count_preserved {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (start duration : ℕ)
    (hRange : ∀ i < duration, (x.run tapes (start + i)).1.machine.pc ≠ x.addresses.publication) :
    (p.trace tapes (start + duration)).1.2 p.slot = (p.trace tapes start).1.2 p.slot := by
  classical
  have counted := expanderDeliveryTrace_count x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy
    tapes p.slot start duration
  dsimp only at counted
  let hit i := (x.run tapes (start + i)).1.machine.pc = x.addresses.publication ∧
    schedulerActiveSlot x.slots (x.run tapes (start + i)).1 = p.slot
  change (p.trace tapes (start + duration)).1.2 p.slot = (p.trace tapes start).1.2 p.slot +
    ((List.range duration).filter fun i => decide (hit i)).length at counted
  have empty : (List.range duration).filter (fun i => decide (hit i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hIndex, hHit⟩ := List.mem_filter.mp hi
    exact hRange i (List.mem_range.mp hIndex) (of_decide_eq_true hHit).1
  simpa only [empty, List.length_nil, Nat.add_zero] using counted

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- A replay may update buffer cells, but those lie below the floor of
all private banks. Thus it preserves a different slot's bank. -/
theorem expanderLoop_bankOutside {s t : ArithmeticState} (cutoff slot : ℕ)
    (bounded : cutoff < s.nr 56)
    (sameFloor : t.nr 56 = s.nr 56) (sameBits : t.nr 2 = s.nr 2)
    (memory : ∀ i > cutoff, t.nm i = s.nm i ∧ t.rm i = s.rm i) :
    contextBankView t.nm (t.nr 56) (t.nr 2) slot = contextBankView s.nm (s.nr 56) (s.nr 2) slot ∧
      contextBankView t.rm (t.nr 56) (t.nr 2) slot = contextBankView s.rm (s.nr 56) (s.nr 2) slot := by
  rw [sameFloor, sameBits]
  constructor <;> funext i
  · unfold contextBankView
    apply (memory _ _).1
    unfold contextAddress
    have pos : 0 < 2^s.nr 2 := by positivity
    exact bounded.trans_le ((Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))
  · unfold contextBankView
    apply (memory _ _).2
    unfold contextAddress
    have pos : 0 < 2^s.nr 2 := by positivity
    exact bounded.trans_le ((Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxRecDepth 8192

set_option maxHeartbeats 650000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

attribute [local irreducible] expanderCoordinatorTargets

/-- Bootstrap preserves every occupied input cell, even though it
clears the public output buffer immediately below the input arrays. -/
theorem ChildInputArrays.preserveAbove {s t : ArithmeticState} {n m : ℕ} {eta : ℝ}
    {g : Graph} {msg : EncodedUpdate} {cutoff : ℕ}
    (arrays : ChildInputArrays s n m eta g msg)
    (separated : ∀ j, 17 ≤ j → j ≤ 20 → cutoff < s.nr j)
    (ctl : ∀ j, 17 ≤ j ∧ j ≤ 24 ∨ j = 56 → t.nr j = s.nr j)
    (memory : ∀ i > cutoff, t.nm i = s.nm i ∧ t.rm i = s.rm i) :
    ChildInputArrays t n m eta g msg := by
  have transport {α : Type} {a b : ℕ → α} {j : ℕ} {xs : List α}
      (lo : 17 ≤ j) (hi : j ≤ 20)
      (old : ChildArray a (s.nr j) (s.nr (j+4)) xs)
      (same : ∀ i > cutoff, b i = a i) :
      ChildArray b (t.nr j) (t.nr (j+4)) xs := by
    rw [ctl j (by omega), ctl (j+4) (by omega)]
    exact ⟨old.length_eq, fun i hi' =>
      (same _ (by have := separated j lo hi; omega)).trans (old.cells i hi')⟩
  refine ⟨transport (j := 17) (by decide) (by decide) arrays.initN (fun i hi => (memory i hi).1),
    transport (j := 18) (by decide) (by decide) arrays.initR (fun i hi => (memory i hi).2),
    transport (j := 19) (by decide) (by decide) arrays.updateN (fun i hi => (memory i hi).1),
    transport (j := 20) (by decide) (by decide) arrays.updateR (fun i hi => (memory i hi).2), ?_⟩
  intro j lo hi
  rw [ctl j (by omega), ctl (j+4) (by omega), ctl 56 (by omega)]
  exact arrays.reserved j lo hi

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem restartPhysicalCell_add (s : ArithmeticState) (a i : ℕ) :
    physicalChildCell s (a + i) = physicalChildCell s a + (2 * 2 ^ s.nr 2) * i := by
  simp only [physicalChildCell, contextAddress, childDataCell]
  ring

/-- Export the packed live-edge input from the retiring memory context
into the contiguous input buffer for the next phase. The existing
strided copy handles the physical interleaving of contexts. -/
theorem expanderRestartExport_rows (s : ArithmeticState) (G : Graph) (pc a r dst : ℕ)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hBuffer : ExpanderScanBuffer (activeChildState s pc).nm (activeChildState s pc).rm a r G)
    (hSrc : s.nr 28 = physicalChildCell s a) (hStride : s.nr 29 = 2 * 2 ^ s.nr 2)
    (hDst : s.nr 25 = dst) (hCount : s.nr 30 = 3 * G.length)
    (hBelow : dst + 3 * G.length ≤ s.nr 56) :
    let t := (arithmeticStep copyBirthFieldsCode)^[21 * G.length + 3] s
    t.pc = 9 ∧ t.halted = false ∧ t.rm = s.rm ∧
      (∀ j ≥ s.nr 56, t.nm j = s.nm j) ∧
      ∀ i (hi : i < G.length),
        t.nm (dst + 3 * i) = G[i].id ∧ t.nm (dst + 3 * i + 1) = G[i].u ∧
          t.nm (dst + 3 * i + 2) = G[i].v := by
  have hPhysical : s.nr 56 ≤ physicalChildCell s a := by
    have hPower : 0 < 2 ^ s.nr 2 := by positivity
    have hScale := Nat.le_mul_of_pos_right (s.nr 56 + childDataCell a) hPower
    unfold physicalChildCell contextAddress
    omega
  have hSep : s.nr 25 + s.nr 30 ≤ s.nr 28 := by
    rw [hSrc, hDst, hCount]
    exact hBelow.trans hPhysical
  have hRun := copyBirthFields_correct s hPC hActive hSep
  simp only [hSrc, hStride, hDst, hCount, ← Nat.mul_assoc, Nat.reduceMul] at hRun
  obtain ⟨hEnd, hLive, _, _, hReal, _, _, hNat⟩ := hRun
  refine ⟨hEnd, hLive, hReal, ?_, ?_⟩
  · intro j hj
    rw [hNat, if_neg (fun h => (Nat.not_lt_of_ge (hBelow.trans hj)) h.2)]
  · intro i hi
    obtain ⟨hId, hU, hV, _⟩ := hBuffer i hi
    have hAt (k : ℕ) (hk : k < 3 * G.length) :
        ((arithmeticStep copyBirthFieldsCode)^[21 * G.length + 3] s).nm (dst + k) =
          (activeChildState s pc).nm (a + k) := by
      rw [hNat, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
      change s.nm (physicalChildCell s a + (2 * 2 ^ s.nr 2) * k) = s.nm (physicalChildCell s (a + k))
      rw [restartPhysicalCell_add]
    refine ⟨(hAt (3 * i) (by omega)).trans hId, ?_, ?_⟩
    · rw [Nat.add_assoc, hAt (3 * i + 1) (by omega), ← Nat.add_assoc]
      exact hU
    · rw [Nat.add_assoc, hAt (3 * i + 2) (by omega), ← Nat.add_assoc]
      exact hV

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem arithmeticRegister_frame (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ) :
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg := by
  have hStep (a : ArithmeticState) :
      if field then (arithmeticStep program a).rr reg = a.rr reg
      else (arithmeticStep program a).nr reg = a.nr reg := by
    by_cases hh : a.halted = true
    · cases field <;> simp [arithmeticStep,hh]
    have hh' : a.halted = false := Bool.eq_false_iff.mpr hh
    cases hp : program[a.pc]? with
    | none => cases field <;> simp [arithmeticStep,hh',hp]
    | some op =>
      have hOp := h op (List.mem_of_getElem? hp)
      cases field <;> cases op <;>
        simp [writtenRegister,arithmeticStep,hh',hp,Function.update_apply] at hOp ⊢ <;>
        intro he <;> exact (hOp he.symm).elim
  induction ticks with
  | zero => cases field <;> rfl
  | succ ticks ih =>
    have hNext := hStep ((arithmeticStep program)^[ticks] s)
    cases field <;>
      simp only [Bool.false_eq_true,if_false,if_true,Function.iterate_succ_apply'] at hNext ih ⊢ <;>
      exact hNext.trans ih

def onlineCoreCode (P : OnlineProgram) : List ArithmeticInstruction :=
  P.map fun op => match op with
    | .core instruction => instruction
    | _ => .halt

theorem onlineStep_core_fetch (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)) :
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1} := by
  simp [onlineStep, onlineCoreCode, hd, hh, hf]
  congr 1

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderContextZeroAddress_correct (s : ArithmeticState) (dst : ℕ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hDst : dst ≠ 1) :
    let t := (arithmeticStep (expanderContextZeroAddressCode dst))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧ t.nr dst = s.nr 0 * 2 ^ s.nr 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j ∉ [3, 4, 5, 6, dst] → t.nr j = s.nr j) := by
  let P := expanderContextZeroAddressCode dst
  let step := arithmeticStep P
  let u := step^[4 * s.nr 2 + 6] s
  have hAddr := contextAddressCode_correct [.natSub dst 4 1] s hPC hLive
  obtain ⟨hAt, hActive, hValue, hNat, hReal, _, _⟩ := hAddr
  change u.pc = 9 at hAt
  change u.halted = false at hActive
  change u.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) at hValue
  change u.nm = s.nm at hNat
  change u.rm = s.rm at hReal
  have hFrame (j ticks : ℕ) (hj : j ∉ [3, 4, 5, 6, dst]) : (step^[ticks] s).nr j = s.nr j := by
    apply arithmeticRegister_frame P false j _ s ticks
    intro op ho hw
    have h := List.mem_map_of_mem (f := writtenRegister) ho
    rw [hw] at h
    simp [P, expanderContextZeroAddressCode, contextAddressCode, writtenRegister] at h hj
    tauto
  have hCtx : u.nr 1 = s.nr 1 := hFrame 1 _ (by simp [Ne.symm hDst])
  have hFetch : P[9]? = some (.natSub dst 4 1) := rfl
  have hTail : step u = {u with pc := 10, nr := Function.update u.nr dst (s.nr 0 * 2 ^ s.nr 2)} := by
    simp [step, arithmeticStep, hAt, hActive, hFetch, hValue, hCtx, contextAddress]
  have hWhole : step^[4 * s.nr 2 + 7] s =
      {u with pc := 10, nr := Function.update u.nr dst (s.nr 0 * 2 ^ s.nr 2)} := by
    rw [show 4 * s.nr 2 + 7 = (4 * s.nr 2 + 6) + 1 by omega, Function.iterate_succ_apply', hTail]
  change let t := step^[4 * s.nr 2 + 7] s; _
  dsimp only
  refine ⟨by rw [hWhole], by rw [hWhole]; exact hActive,
    by rw [hWhole]; simp, by rw [hWhole]; exact hNat, by rw [hWhole]; exact hReal,
    fun j hj => hFrame j _ hj⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderRestartExportReady_correct (s : ArithmeticState)
    (hPC : s.pc = 0) (hLive : s.halted = false) :
    let t := (arithmeticStep expanderRestartExportReadyCode)^[4 * s.nr 2 + 10] s
    t.pc = 13 ∧ t.halted = false ∧ t.nr 25 = s.nr 17 + 3 ∧
      t.nr 29 = 2 * 2 ^ s.nr 2 ∧ t.nr 28 = s.nr 28 ∧ t.nr 30 = s.nr 30 ∧
      t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nm = s.nm ∧ t.rm = s.rm := by
  let P := expanderRestartExportReadyCode
  let step := arithmeticStep P
  let localStart := {s with nr := Function.update s.nr 0 2}
  have h0 : step s = shiftPC 1 localStart := by
    simp [step, P, expanderRestartExportReadyCode, restartExportStrideStart, arithmeticStep,
      hPC, hLive, shiftPC, localStart]
  have hBits : localStart.nr 2 = s.nr 2 := rfl
  have h := expanderContextZeroAddress_correct localStart 29 hPC hLive (by decide)
  dsimp only at h
  rw [hBits] at h
  obtain ⟨hPC', hActive, hStride, hNat, hReal, hKeep⟩ := h
  let u := (arithmeticStep (expanderContextZeroAddressCode 29))^[4 * s.nr 2 + 7] localStart
  have hRun : step^[4 * s.nr 2 + 7] (shiftPC 1 localStart) = shiftPC 1 u := by
    have hMount := relocateBranch_liveRun restartExportStrideStart
      (expanderContextZeroAddressCode 29) restartExportDestination localStart
      (4 * s.nr 2 + 7) hActive
    simpa only [step, P, u, expanderRestartExportReadyCode,
      show restartExportStrideStart.length = 1 from rfl] using hMount
  have hPos : 1 + u.pc = 11 := by rw [show u.pc = 10 from hPC']
  change u.halted = false at hActive
  change u.nr 29 = 2 * 2 ^ s.nr 2 at hStride
  change u.nm = s.nm at hNat
  change u.rm = s.rm at hReal
  have hField (j : ℕ) (hj : j ∈ ([1, 2, 17, 28, 30, 56] : List ℕ)) : u.nr j = s.nr j := by
    have hSafe : j ∉ ([3, 4, 5, 6, 29] : List ℕ) := by simp at hj ⊢; omega
    have hNe : j ≠ 0 := by simp at hj; omega
    exact (hKeep j hSafe).trans (by simp [localStart, Function.update_of_ne hNe])
  have h11 : P[11]? = some (.natConst 8 3) := rfl
  have h12 : P[12]? = some (.natAdd 25 17 8) := rfl
  have hFinish :
      let t := step^[2] (shiftPC 1 u)
      t.pc = 13 ∧ t.halted = false ∧ t.nr 25 = s.nr 17 + 3 ∧
        t.nr 29 = 2 * 2 ^ s.nr 2 ∧ t.nr 28 = s.nr 28 ∧ t.nr 30 = s.nr 30 ∧
        t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
        t.nm = s.nm ∧ t.rm = s.rm := by
    simp [Function.iterate_succ_apply', step, arithmeticStep, shiftPC, hPos, hActive, h11, h12,
      hStride, hNat, hReal, hField 1 (by decide), hField 2 (by decide), hField 17 (by decide),
      hField 28 (by decide), hField 30 (by decide), hField 56 (by decide)]
  have hPrefix : step^[(4 * s.nr 2 + 7) + 1] s = shiftPC 1 u := by
    rw [Function.iterate_add_apply step (4 * s.nr 2 + 7) 1, Function.iterate_one, h0, hRun]
  dsimp only
  rw [show 4 * s.nr 2 + 10 = 2 + ((4 * s.nr 2 + 7) + 1) by omega,
    Function.iterate_add_apply step 2 _, hPrefix]
  exact hFinish

theorem expanderRestartExportReady_frame (s : ArithmeticState) (ticks j : ℕ)
    (hj : j ∉ ([0, 3, 4, 5, 6, 8, 25, 29] : List ℕ)) :
    ((arithmeticStep expanderRestartExportReadyCode)^[ticks] s).nr j = s.nr j := by
  apply arithmeticRegister_frame expanderRestartExportReadyCode false j _ s ticks
  intro op ho hw
  have h := List.mem_map_of_mem (f := writtenRegister) ho
  rw [hw] at h
  simp [expanderRestartExportReadyCode, restartExportStrideStart, restartExportDestination,
    expanderContextZeroAddressCode, contextAddressCode, relocateBranch, writtenRegister] at h hj
  tauto

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderRestartExportSource_correct (s : ArithmeticState) (pc a count : ℕ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hCount : s.nr 60 = count)
    (hCursor : (activeChildState s pc).nr 25 = a + 3 * count) :
    let t := (arithmeticStep expanderRestartExportSourceCode)^[4 * s.nr 2 + 15] s
    t.pc = 18 ∧ t.halted = false ∧ t.nr 28 = physicalChildCell s a ∧
      t.nr 30 = 3 * count ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  let step := arithmeticStep expanderRestartExportSourceCode
  let mid := step^[7] s
  have hRegister : s.nr (childReg 25) = a + 3 * count := hCursor
  have hBegin :
      mid.pc = 7 ∧ mid.halted = false ∧ mid.nr 0 = s.nr 56 + childDataCell a ∧
      mid.nr 1 = s.nr 1 ∧ mid.nr 2 = s.nr 2 ∧ mid.nr 30 = 3 * count ∧
      mid.nm = s.nm ∧ mid.rm = s.rm := by
    have hCursor' : s.nr 89 = a + 3 * count := hRegister
    simp [mid, step, expanderRestartExportSourceCode, restartExportPointer, arithmeticStep,
      Function.iterate_succ_apply', hPC, hLive, hCount, childReg, hCursor', childDataCell] <;>
      omega
  obtain ⟨hMid, hActive, hExpected, hSlot, hBits, hFields, hNat, hReal⟩ := hBegin
  let reset := {mid with pc := 0}
  have hUnshift : shiftPC 7 reset = mid := by simp [shiftPC, reset, ← hMid]
  have hRaw := contextAddressCode_correct [] reset rfl hActive
  simp only [List.append_nil] at hRaw
  obtain ⟨hAt, hAddressLive, hAddress, hAN, hAR, _, _⟩ := hRaw
  let addr := (arithmeticStep contextAddressCode)^[4 * s.nr 2 + 6] reset
  change reset.nr 2 = s.nr 2 at hBits
  rw [hBits] at hAt hAddressLive hAddress hAN hAR
  have hAddr : addr.nr 4 = physicalChildCell s a := by
    change addr.nr 4 = contextAddress (s.nr 2) (mid.nr 1) (mid.nr 0) at hAddress

    rw [hAddress, hExpected, hSlot]
    rfl
  have hAt' : (shiftPC 7 addr).pc = 16 := by
    change 7 + addr.pc = 16
    rw [show addr.pc = 9 from hAt]
  have hAddrLive : (shiftPC 7 addr).halted = false := hAddressLive
  have hMounted : step^[4 * s.nr 2 + 6] mid = shiftPC 7 addr := by
    have h := relocateBranch_liveRun restartExportPointer contextAddressCode restartExportSave
      reset (4 * s.nr 2 + 6) hAddressLive
    simpa only [step, expanderRestartExportSourceCode,
      show restartExportPointer.length = 7 from rfl, hUnshift, addr] using h
  have hKeep : addr.nr 30 = reset.nr 30 := by
    apply arithmeticRegister_frame contextAddressCode false 30 _ reset (4 * s.nr 2 + 6)
    intro op ho hw
    have h := List.mem_map_of_mem (f := writtenRegister) ho
    rw [hw] at h
    simp [contextAddressCode, writtenRegister] at h
  have h16 : expanderRestartExportSourceCode[16]? = some (.natConst 8 0) := rfl
  have h17 : expanderRestartExportSourceCode[17]? = some (.natAdd 28 4 8) := rfl
  have hTail :
      let t := step^[2] (shiftPC 7 addr)
      t.pc = 18 ∧ t.halted = false ∧ t.nr 28 = physicalChildCell s a ∧
        t.nr 30 = 3 * count ∧ t.nm = s.nm ∧ t.rm = s.rm := by
    change addr.nm = mid.nm at hAN
    change addr.rm = mid.rm at hAR
    change addr.nr 30 = mid.nr 30 at hKeep
    have hPos : 7 + addr.pc = 16 := hAt'
    change addr.halted = false at hAddressLive
    simp [step, Function.iterate_succ_apply', arithmeticStep, hPos, hAddressLive, h16, h17,
      shiftPC, hAddr, hKeep, hFields, hAN, hAR, hNat, hReal]
  dsimp only
  rw [show 4 * s.nr 2 + 15 = 2 + (4 * s.nr 2 + 6 + 7) by omega,
    Function.iterate_add_apply step 2 _, Function.iterate_add_apply step (4 * s.nr 2 + 6) 7]
  rw [show step^[7] s = mid from rfl, hMounted]
  exact hTail

theorem expanderRestartExportSource_frame (s : ArithmeticState) (ticks j : ℕ)
    (hj : j ∉ ([0, 3, 4, 5, 6, 8, 9, 28, 30] : List ℕ)) :
    ((arithmeticStep expanderRestartExportSourceCode)^[ticks] s).nr j = s.nr j := by
  apply arithmeticRegister_frame expanderRestartExportSourceCode false j _ s ticks
  intro op ho hw
  have h := List.mem_map_of_mem (f := writtenRegister) ho
  rw [hw] at h
  simp [expanderRestartExportSourceCode, restartExportPointer, restartExportSave,
    contextAddressCode, relocateBranch, writtenRegister] at h hj
  tauto

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderRestartCopy_correct (s : ArithmeticState) (G : Graph) (pc a r : ℕ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hCount : s.nr 60 = G.length)
    (hCursor : (activeChildState s pc).nr 25 = a + 3 * G.length)
    (hRows : ExpanderScanBuffer (activeChildState s pc).nm (activeChildState s pc).rm a r G)
    (hRoom : s.nr 17 + 3 + 3 * G.length ≤ s.nr 56) :
    let ticks := (21 * G.length + 3) + ((4 * s.nr 2 + 10) + (4 * s.nr 2 + 15))
    let t := (arithmeticStep expanderRestartCopyCode)^[ticks] s
    t.pc = 40 ∧ t.halted = false ∧ t.rm = s.rm ∧
      (∀ j, j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ) → t.nr j = s.nr j) ∧
      (∀ j ≥ s.nr 56, t.nm j = s.nm j) ∧
      ∀ i (hi : i < G.length),
        t.nm (s.nr 17 + 3 + 3 * i) = G[i].id ∧
        t.nm (s.nr 17 + 3 + 3 * i + 1) = G[i].u ∧
        t.nm (s.nr 17 + 3 + 3 * i + 2) = G[i].v := by
  let P := expanderRestartCopyCode
  let step := arithmeticStep P
  let sourceTime := 4 * s.nr 2 + 15
  let strideTime := 4 * s.nr 2 + 10
  let u := (arithmeticStep expanderRestartExportSourceCode)^[sourceTime] s
  obtain ⟨hUPc, hULive, hSource, hFields, hUN, hUR⟩ :=
    expanderRestartExportSource_correct s pc a G.length hPC hLive hCount hCursor
  let tail := expanderRestartExportReadyCode.map (relocateBranch 18) ++
    copyBirthFieldsCode.map (relocateBranch 31)
  have shiftedZero (v : ArithmeticState) : shiftPC 0 v = v := by simp [shiftPC]
  have hFirst : step^[sourceTime] s = u := by
    have run := relocateBranch_liveRun [] expanderRestartExportSourceCode tail s sourceTime hULive
    simpa only [P, step, expanderRestartCopyCode, restartCopySetup, tail, List.length_nil, List.nil_append,
      List.append_assoc, show expanderRestartExportSourceCode.map (relocateBranch 0) =
        expanderRestartExportSourceCode from rfl, shiftedZero, u] using run
  let resetU := {u with pc := 0}
  have hShiftU : shiftPC 18 resetU = u := by
    change u.pc = 18 at hUPc
    simp [shiftPC, resetU, ← hUPc]
  have hRegU (j : ℕ) (hj : j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ)) :
      u.nr j = s.nr j := by
    apply expanderRestartExportSource_frame
    simp at hj ⊢
    omega
  have hBits : resetU.nr 2 = s.nr 2 := hRegU 2 (by decide)
  let v := (arithmeticStep expanderRestartExportReadyCode)^[strideTime] resetU
  have hPrep := expanderRestartExportReady_correct resetU rfl hULive
  dsimp only at hPrep
  rw [hBits] at hPrep
  obtain ⟨hVPc, hVLive, hDst, hStride, hVSource, hVFields, hSlot, hVBits, hBase, hVN, hVR⟩ := hPrep
  have hSecond : step^[strideTime] u = shiftPC 18 v := by
    have run := relocateBranch_liveRun expanderRestartExportSourceCode expanderRestartExportReadyCode
      (copyBirthFieldsCode.map (relocateBranch 31)) resetU strideTime hVLive
    simpa only [P, step, expanderRestartCopyCode, restartCopySetup, List.append_assoc, hShiftU, v,
      show expanderRestartExportSourceCode.length = 18 from rfl] using run
  let resetV := {v with pc := 0}
  have hShiftV : shiftPC 31 resetV = shiftPC 18 v := by
    change v.pc = 13 at hVPc
    simp [shiftPC, resetV, hVPc]
  have hKeep (j : ℕ) (hj : j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ)) :
      resetV.nr j = s.nr j := by
    apply Eq.trans (expanderRestartExportReady_frame resetU strideTime j _)
    · exact hRegU j hj
    · simp at hj ⊢
      omega
  have hMemN : resetV.nm = s.nm := hVN.trans hUN
  have hMemR : resetV.rm = s.rm := hVR.trans hUR
  have hStateN : (activeChildState resetV pc).nm = (activeChildState s pc).nm := by
    simp only [activeChildState, contextBankView, hMemN, hKeep 1 (by decide),
      hKeep 2 (by decide), hKeep 56 (by decide)]
  have hStateR : (activeChildState resetV pc).rm = (activeChildState s pc).rm := by
    simp only [activeChildState, contextBankView, hMemR, hKeep 1 (by decide),
      hKeep 2 (by decide), hKeep 56 (by decide)]
  have hCopiedInput : ExpanderScanBuffer (activeChildState resetV pc).nm
      (activeChildState resetV pc).rm a r G := by
    rwa [hStateN, hStateR]
  have hAddress : resetV.nr 28 = physicalChildCell resetV a := by
    change v.nr 28 = _
    rw [hVSource, show resetU.nr 28 = physicalChildCell s a from hSource]
    simp [physicalChildCell, hKeep 1 (by decide), hKeep 2 (by decide), hKeep 56 (by decide)]
  have hDest : resetV.nr 25 = s.nr 17 + 3 := hDst.trans (congrArg (· + 3) (hRegU 17 (by decide)))
  have hStride' : resetV.nr 29 = 2 * 2 ^ resetV.nr 2 := by rwa [hKeep 2 (by decide)]
  have hCount' : resetV.nr 30 = 3 * G.length := hVFields.trans hFields
  obtain ⟨hEnd, hDone, hFinalR, hHigh, hExport⟩ := expanderRestartExport_rows resetV G pc a r
    (s.nr 17 + 3) rfl hVLive hCopiedInput hAddress hStride' hDest hCount'
    (by rwa [hKeep 56 (by decide)])
  let copyTime := 21 * G.length + 3
  let out := (arithmeticStep copyBirthFieldsCode)^[copyTime] resetV
  have hThird : step^[copyTime] (shiftPC 18 v) = shiftPC 31 out := by
    have run := relocateBranch_liveRun restartCopySetup copyBirthFieldsCode [] resetV copyTime hDone
    simpa only [step, P, expanderRestartCopyCode, List.append_nil,
      show restartCopySetup.length = 31 from rfl, hShiftV, out] using run
  have hSep : resetV.nr 25 + resetV.nr 30 ≤ resetV.nr 28 := by
    rw [hDest, hCount', hAddress]
    have hPower : 0 < (2 : ℕ) ^ resetV.nr 2 := by positivity
    have scale := Nat.le_mul_of_pos_right (resetV.nr 56 + childDataCell a) hPower
    unfold physicalChildCell contextAddress
    rw [← hKeep 56 (by decide)] at hRoom
    omega
  have hControl := (copyBirthFields_correct resetV rfl hVLive hSep).2.2.2.2.2.2.1
  rw [hCount', show 7 * (3 * G.length) + 3 = copyTime by dsimp [copyTime]; omega] at hControl
  dsimp only
  rw [Function.iterate_add_apply step copyTime _, Function.iterate_add_apply step strideTime sourceTime,
    hFirst, hSecond, hThird]
  refine ⟨congrArg (31 + ·) hEnd, hDone, hFinalR.trans hMemR, ?_, ?_, hExport⟩
  · intro j hj
    have caseOf := hj
    simp at caseOf
    exact (hControl j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hKeep j hj)
  · intro j hj
    exact (hHigh j (by rwa [hKeep 56 (by decide)])).trans (congrFun hMemN j)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderScanHeaderCode_correct (s : ArithmeticState) (G : Graph)
    (hPC : s.pc = 0) (hActive : s.halted = false) (hLen : s.nr 32 = G.length)
    (hRows : ExpanderScanBuffer s.nm s.rm (s.nr 17 + 3) (s.nr 18 + 1) G)
    (hSpace : s.nr 17 + (3 * G.length + 3) ≤ s.nr 56 ∧
      s.nr 18 + (G.length + 1) ≤ s.nr 56 ∧ s.nr 19 ≤ s.nr 56 ∧ s.nr 20 ≤ s.nr 56) :
    let t := (arithmeticStep expanderScanHeaderCode)^[15] s
    t.pc = 15 ∧ t.halted = false ∧ ChildInputArrays t (s.nr 30) (s.nr 31) (s.rr 1) G ([], []) := by
  let t := (arithmeticStep expanderScanHeaderCode)^[15] s
  let a := s.nr 17
  let r := s.nr 18
  have hNat : t.nm = Function.update (Function.update (Function.update s.nm a (s.nr 30))
      (a + 1) (s.nr 31)) (a + 2) G.length := by
    simp [t, a, expanderScanHeaderCode, arithmeticStep, Function.iterate_succ_apply', hPC, hActive, hLen,
      Nat.add_assoc]
  have hReal : t.rm = Function.update s.rm r (s.rr 1) := by
    simp [t, r, expanderScanHeaderCode, arithmeticStep, Function.iterate_succ_apply', hPC, hActive]
  have hCtl : t.pc = 15 ∧ t.halted = false ∧ t.nr 17 = a ∧ t.nr 18 = r ∧
      t.nr 19 = s.nr 19 ∧ t.nr 20 = s.nr 20 ∧ t.nr 21 = 3 * G.length + 3 ∧
      t.nr 22 = G.length + 1 ∧ t.nr 23 = 0 ∧ t.nr 24 = 0 ∧ t.nr 56 = s.nr 56 := by
    simp [t, a, r, expanderScanHeaderCode, arithmeticStep, Function.iterate_succ_apply', hPC, hActive, hLen] <;> omega
  obtain ⟨hp, hl, ha, hr, h19, h20, h21, h22, h23, h24, h56⟩ := hCtl
  have hKeep (j : ℕ) (hj : a + 3 ≤ j) : t.nm j = s.nm j := by
    rw [hNat]
    simp only [Function.update_of_ne (by omega : j ≠ a + 2),
      Function.update_of_ne (by omega : j ≠ a + 1), Function.update_of_ne (by omega : j ≠ a)]
  refine ⟨hp, hl, childBirthArrays t (s.nr 30) (s.nr 31) (s.rr 1) G
    h21 h22 ?_ ?_ ?_ ?_ ?_ h23 h24 ?_⟩
  · rw [ha, hNat]
    simp
  · rw [ha, hNat]
    simp
  · rw [ha, hNat]
    simp
  · rw [hr, hReal]
    simp
  · intro j
    obtain ⟨hId, hU, hV, hWeight⟩ := hRows j.val j.isLt
    change s.nm (a + 3 + 3 * j.val) = _ at hId
    change s.nm (a + 3 + 3 * j.val + 1) = _ at hU
    change s.nm (a + 3 + 3 * j.val + 2) = _ at hV
    change s.rm (r + 1 + j.val) = _ at hWeight
    simp only [ha, hr]
    rw [hKeep (a + (3 * j.val + 3)) (by omega),
      hKeep (a + (3 * j.val + 4)) (by omega), hKeep (a + (3 * j.val + 5)) (by omega), hReal,
      Function.update_of_ne (by omega : r + (j.val + 1) ≠ r)]
    simp only [Fin.getElem_fin]
    rw [show a + (3 * j.val + 3) = a + 3 + 3 * j.val by omega,
      show a + (3 * j.val + 4) = a + 3 + 3 * j.val + 1 by omega,
      show a + (3 * j.val + 5) = a + 3 + 3 * j.val + 2 by omega,
      show r + (j.val + 1) = r + 1 + j.val by omega]
    exact ⟨hId, hU, hV, hWeight⟩
  · intro j hlo hhi
    have hj : j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 := by omega
    rcases hj with rfl | rfl | rfl | rfl
    · simpa [a, ha, h21, h56] using hSpace.1
    · simpa [r, hr, h22, h56] using hSpace.2.1
    · simpa [h19, h23, h56] using hSpace.2.2.1
    · simpa [h20, h24, h56] using hSpace.2.2.2

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- A restart can reuse the original input buffer. The live graph is
shorter and still has unit weights, so only the natural rows and the
header need to be written. The reserved boundary remains fixed. -/
theorem expanderRestartHeader_of_copiedRows (old s : ArithmeticState)
    (birth G : Graph) (n cap : ℕ) (eta : ℝ) (message : EncodedUpdate)
    (hInput : ChildInputArrays old n cap eta birth message) (hSize : G.length ≤ birth.length)
    (hOldUnit : UnweightedInput birth) (hUnit : UnweightedInput G)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hN : s.nr 30 = n)
    (hCap : s.nr 31 = G.length) (hLen : s.nr 32 = G.length)
    (hPointers : ∀ j, (17 ≤ j ∧ j ≤ 20) ∨ j = 56 → s.nr j = old.nr j)
    (hWeights : s.rm = old.rm)
    (hRows : ∀ i (hi : i < G.length),
      s.nm (s.nr 17 + 3 + 3 * i) = G[i].id ∧
      s.nm (s.nr 17 + 3 + 3 * i + 1) = G[i].u ∧
      s.nm (s.nr 17 + 3 + 3 * i + 2) = G[i].v) :
    let t := (arithmeticStep expanderScanHeaderCode)^[15] s
    t.pc = 15 ∧ t.halted = false ∧ ChildInputArrays t n G.length (s.rr 1) G ([], []) := by
  have hBuffer : ExpanderScanBuffer s.nm s.rm (s.nr 17 + 3) (s.nr 18 + 1) G := by
    intro i hi
    obtain ⟨hId, hU, hV⟩ := hRows i hi
    refine ⟨hId, hU, hV, ?_⟩
    have hIndex : i < birth.length := hi.trans_le hSize
    have hReal := hInput.initR.cells (i+1) (by simpa [initialRealInput] using Nat.succ_lt_succ hIndex)
    rw [hWeights, hPointers 18 (by decide)]
    change old.rm (old.nr 18 + 1 + i) = G[i].weight
    rw [show old.nr 18 + 1 + i = old.nr 18 + (i + 1) by omega, hReal]
    have hA : birth[i].weight = 1 := hOldUnit _ (List.getElem_mem hIndex)
    have hB : G[i].weight = 1 := hUnit _ (List.getElem_mem hi)
    simpa [initialRealInput, hA, hB]
  have hSpaceN := hInput.reserved 17 (by decide) (by decide)
  have hSpaceR := hInput.reserved 18 (by decide) (by decide)
  have hUpdateN := hInput.reserved 19 (by decide) (by decide)
  have hUpdateR := hInput.reserved 20 (by decide) (by decide)
  have hNLen := hInput.initN.length_eq
  have hRLen := hInput.initR.length_eq
  rw [weighted_initialNatInput_length] at hNLen
  simp only [initialRealInput, List.length_cons, List.length_map] at hRLen
  have hSpace : s.nr 17 + (3 * G.length + 3) ≤ s.nr 56 ∧
      s.nr 18 + (G.length + 1) ≤ s.nr 56 ∧ s.nr 19 ≤ s.nr 56 ∧ s.nr 20 ≤ s.nr 56 := by
    rw [hPointers 17 (by decide), hPointers 18 (by decide), hPointers 19 (by decide),
      hPointers 20 (by decide), hPointers 56 (by decide)]
    change old.nr 17 + old.nr 21 ≤ _ at hSpaceN
    change old.nr 18 + old.nr 22 ≤ _ at hSpaceR
    change old.nr 19 + old.nr 23 ≤ _ at hUpdateN
    change old.nr 20 + old.nr 24 ≤ _ at hUpdateR
    omega
  simpa only [hN, hCap] using expanderScanHeaderCode_correct s G hPC hLive hLen hBuffer hSpace

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderScanHeader_effect (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) :
    let t := (arithmeticStep expanderScanHeaderCode)^[15] s
    t.halted = false ∧
    (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 21 → j ≠ 22 → j ≠ 23 → j ≠ 24 → t.nr j = s.nr j) ∧
    t.nm = Function.update (Function.update (Function.update s.nm (s.nr 17) (s.nr 30))
      (s.nr 17+1) (s.nr 31)) (s.nr 17+2) (s.nr 32) ∧
    t.rm = Function.update s.rm (s.nr 18) (s.rr 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [expanderScanHeaderCode, arithmeticStep, Function.iterate_succ_apply', pc, live]
  · intro j a b c d e f
    simp [expanderScanHeaderCode, arithmeticStep, Function.iterate_succ_apply', pc, live,
      Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c,
      Function.update_of_ne d, Function.update_of_ne e, Function.update_of_ne f]
  · simp [expanderScanHeaderCode, arithmeticStep, Function.iterate_succ_apply', pc, live, Nat.add_assoc]
  · simp [expanderScanHeaderCode, arithmeticStep, Function.iterate_succ_apply', pc, live]

/-- The restart header overwrites three natural input cells and the
tolerance cell. It leaves the context banks and coefficient metadata alone. -/
theorem expanderRestartHeader_frame (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) :
    let t := (arithmeticStep expanderRestartHeaderCode)^[20] s
    (∀ j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ), t.nr j = s.nr j) ∧
    (∀ j, j ≠ s.nr 17 → j ≠ s.nr 17+1 → j ≠ s.nr 17+2 → t.nm j = s.nm j) ∧
    (∀ j, t.rm j = s.rm j) := by
  let step := arithmeticStep expanderRestartHeaderCode
  let prepared := step^[5] s
  let localStart : ArithmeticState := {prepared with pc := 0}
  have prep : prepared.pc = 5 ∧ prepared.halted = false ∧ prepared.nm = s.nm ∧
      prepared.rm = s.rm ∧ prepared.rr 1 = s.rm (s.nr 18) ∧
      (∀ j, j ≠ 8 → j ≠ 30 → j ≠ 31 → j ≠ 32 → prepared.nr j = s.nr j) := by
    simp [prepared, step, expanderRestartHeaderCode, expanderNewHeader, arithmeticStep,
      Function.iterate_succ_apply', pc, live]
    intro j a b c d
    simp [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c, Function.update_of_ne d]
  obtain ⟨entry, active, initN, initR, eta, regs⟩ := prep
  obtain ⟨liveEnd, ctl, nat, real⟩ := expanderScanHeader_effect localStart rfl active
  have mount : step^[15] prepared =
      shiftPC 5 ((arithmeticStep expanderScanHeaderCode)^[15] localStart) := by
    have shift : shiftPC 5 localStart = prepared := by simp [shiftPC, localStart, ← entry]
    have h := relocateBranch_liveRun expanderNewHeader expanderScanHeaderCode [] localStart 15 liveEnd
    simpa only [step, expanderRestartHeaderCode, List.append_nil,
      show expanderNewHeader.length = 5 from rfl, shift] using h
  change let t := step^[20] s; _
  dsimp only
  rw [show (20 : ℕ) = 15+5 from rfl, Function.iterate_add_apply, mount]
  refine ⟨?_, ?_, ?_⟩
  · intro j h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact (ctl j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (regs j (by omega) (by omega) (by omega) (by omega))
  · intro j a b c
    change ((arithmeticStep expanderScanHeaderCode)^[15] localStart).nm j = s.nm j
    rw [nat]
    change Function.update (Function.update (Function.update prepared.nm (prepared.nr 17) _)
      (prepared.nr 17+1) _) (prepared.nr 17+2) _ j = _
    rw [regs 17 (by decide) (by decide) (by decide) (by decide), initN]
    simp only [Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  · intro j
    change ((arithmeticStep expanderScanHeaderCode)^[15] localStart).rm j = s.rm j
    rw [real]
    change Function.update prepared.rm (prepared.nr 18) (prepared.rr 1) j = _
    rw [initR, eta, regs 18 (by decide) (by decide) (by decide) (by decide), Function.update_eq_self]

theorem expanderRestartHeader_correct (old s : ArithmeticState)
    (birth G : Graph) (n cap : ℕ) (eta : ℝ) (message : EncodedUpdate)
    (hInput : ChildInputArrays old n cap eta birth message) (hSize : G.length ≤ birth.length)
    (hOldUnit : UnweightedInput birth) (hUnit : UnweightedInput G)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hN : s.nr 62 = n) (hCount : s.nr 60 = G.length)
    (hPointers : ∀ j, (17 ≤ j ∧ j ≤ 20) ∨ j = 56 → s.nr j = old.nr j)
    (hWeights : s.rm = old.rm)
    (hRows : ∀ i (hi : i < G.length),
      s.nm (s.nr 17 + 3 + 3 * i) = G[i].id ∧
      s.nm (s.nr 17 + 3 + 3 * i + 1) = G[i].u ∧
      s.nm (s.nr 17 + 3 + 3 * i + 2) = G[i].v) :
    let t := (arithmeticStep expanderRestartHeaderCode)^[20] s
    t.pc = 20 ∧ t.halted = false ∧ ChildInputArrays t n G.length eta G ([], []) := by
  let step := arithmeticStep expanderRestartHeaderCode
  let prepared := step^[5] s
  let reset := {prepared with pc := 0}
  have hEta : s.rm (s.nr 18) = eta := by
    rw [hWeights, hPointers 18 (by decide)]
    simpa [initialRealInput] using hInput.initR.cells 0 (by simp [initialRealInput])
  have hPre : prepared.pc = 5 ∧ prepared.halted = false ∧ prepared.nr 30 = n ∧
      prepared.nr 31 = G.length ∧ prepared.nr 32 = G.length ∧ prepared.rr 1 = eta ∧
      prepared.nm = s.nm ∧ prepared.rm = s.rm ∧
      (∀ j, (17 ≤ j ∧ j ≤ 20) ∨ j = 56 → prepared.nr j = s.nr j) := by
    simp [prepared, step, expanderRestartHeaderCode, expanderNewHeader, arithmeticStep,
      Function.iterate_succ_apply', hPC, hLive, hN, hCount, hEta]
    intro j hj
    simp [Function.update_of_ne (show j ≠ 8 by omega), Function.update_of_ne (show j ≠ 30 by omega),
      Function.update_of_ne (show j ≠ 31 by omega), Function.update_of_ne (show j ≠ 32 by omega)]
  obtain ⟨hAt, hRunning, hN', hCap, hLen, hEta', hNat, hReal, hFrame⟩ := hPre
  have hReset : shiftPC 5 reset = prepared := by simp [shiftPC, reset, ← hAt]
  have base j (hj : (17 ≤ j ∧ j ≤ 20) ∨ j = 56) : reset.nr j = old.nr j :=
    (hFrame j hj).trans (hPointers j hj)
  have copied (i : ℕ) (hi : i < G.length) :
      reset.nm (reset.nr 17 + 3 + 3 * i) = G[i].id ∧
      reset.nm (reset.nr 17 + 3 + 3 * i + 1) = G[i].u ∧
      reset.nm (reset.nr 17 + 3 + 3 * i + 2) = G[i].v := by
    change prepared.nm (prepared.nr 17 + 3 + 3 * i) = _ ∧
      prepared.nm (prepared.nr 17 + 3 + 3 * i + 1) = _ ∧
      prepared.nm (prepared.nr 17 + 3 + 3 * i + 2) = _
    rw [hNat, hFrame 17 (by decide)]
    exact hRows i hi
  have hRun := expanderRestartHeader_of_copiedRows old reset birth G n cap eta message hInput hSize
    hOldUnit hUnit rfl hRunning hN' hCap hLen base (hReal.trans hWeights) copied
  obtain ⟨hFinish, hLive', hArray⟩ := hRun
  let t := (arithmeticStep expanderScanHeaderCode)^[15] reset
  have hMounted : step^[15] prepared = shiftPC 5 t := by
    have h := relocateBranch_liveRun expanderNewHeader expanderScanHeaderCode [] reset 15 hLive'
    simpa only [step, t, expanderRestartHeaderCode, List.append_nil,
      show expanderNewHeader.length = 5 from rfl, hReset] using h
  have hEta'' : reset.rr 1 = eta := hEta'
  rw [hEta''] at hArray
  obtain ⟨initN, initR, updateN, updateR, reserved⟩ := hArray
  dsimp only
  rw [show (20 : ℕ) = 15 + 5 from rfl, Function.iterate_add_apply, hMounted]
  exact ⟨congrArg (5 + ·) hFinish, hLive', ⟨initN, initR, updateN, updateR, reserved⟩⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The two adjacent blocks export the scanned rows and commit the
replacement birth header in the reusable input region. -/
theorem expanderRestartCommit (pre post : OnlineProgram) (n m T cap childPC a r : ℕ)
    (eps eta : ℝ) (G birth live : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (oldMessage : EncodedUpdate) (hPC : s.machine.pc = 0) (hRunning : s.done = false)
    (hLive : s.machine.halted = false) (hCount : s.machine.nr 60 = live.length)
    (hLabels : s.machine.nr 62 = n)
    (hArrays : ChildInputArrays s.machine n cap eta birth oldMessage)
    (hShort : live.length ≤ birth.length) (hBirthUnit : UnweightedInput birth)
    (hUnit : UnweightedInput live)
    (hCursor : (activeChildState s.machine childPC).nr 25 = a + 3 * live.length)
    (hRows : ExpanderScanBuffer (activeChildState s.machine childPC).nm
      (activeChildState s.machine childPC).rm a r live) :
    let front := embedCoreBlock pre expanderRestartCopyCode []
    let P := embedCoreBlock front expanderRestartHeaderCode post
    let ticks := 21 * live.length + 8 * s.machine.nr 2 + 48
    let start := {s with machine := shiftPC pre.length s.machine}
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] start
    t.machine.pc = pre.length + 60 ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      ChildInputArrays t.machine n live.length eta live ([], []) ∧
      (∀ j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ), t.machine.nr j = s.machine.nr j) ∧
      (∀ i ≥ s.machine.nr 56, t.machine.nm i = s.machine.nm i) ∧ t.machine.rm = s.machine.rm := by
  let front := embedCoreBlock pre expanderRestartCopyCode []
  let tail := embedCoreBlock front expanderRestartHeaderCode post
  let suffix := (expanderRestartHeaderCode.map fun op => .core (relocateBranch front.length op)) ++ post
  have hLayout : tail = embedCoreBlock pre expanderRestartCopyCode suffix := by
    simp only [tail, front, suffix, embedCoreBlock, List.append_nil, List.append_assoc]
  have hRoom : s.machine.nr 17 + 3 + 3 * live.length ≤ s.machine.nr 56 := by
    have bound := hArrays.reserved 17 (by decide) (by decide)
    change s.machine.nr 17 + s.machine.nr 21 ≤ s.machine.nr 56 at bound
    have count : s.machine.nr 21 = 3 + 3 * birth.length := by
      have raw := hArrays.initN.length_eq
      simp [initialNatInput] at raw
      omega
    omega
  let copyTicks := (21 * live.length + 3) + ((4 * s.machine.nr 2 + 10) + (4 * s.machine.nr 2 + 15))
  let copied := (arithmeticStep expanderRestartCopyCode)^[copyTicks] s.machine
  obtain ⟨hCopyEnd, hCopyLive, hReal, hReg, hHigh, hCopiedRows⟩ :=
    expanderRestartCopy_correct s.machine live childPC a r hPC hLive hCount hCursor hRows hRoom
  let u : InteractionState := {s with machine := shiftPC pre.length copied, work := s.work + copyTicks}
  have hCopy := embedCoreBlock_liveRun pre expanderRestartCopyCode suffix n m 0 T eps G true S tape
    s copyTicks hRunning hCopyLive
  change (onlineStep (embedCoreBlock pre expanderRestartCopyCode suffix) n m 0 T eps G true S tape)^[copyTicks]
    {s with machine := shiftPC pre.length s.machine} = u at hCopy
  rw [← hLayout] at hCopy
  let raw : InteractionState := {u with machine := {u.machine with pc := 0}}
  have hStartHeader : {raw with machine := shiftPC front.length raw.machine} = u := by
    have hFront : front.length = pre.length + 40 := by simp [front, embedCoreBlock, show expanderRestartCopyCode.length = 40 from rfl]
    simp only [raw, u, shiftPC, Nat.add_zero, hFront, show copied.pc = 40 from hCopyEnd]
  have hPointers (j : ℕ) (hj : (17 ≤ j ∧ j ≤ 20) ∨ j = 56) : raw.machine.nr j = s.machine.nr j := by
    apply hReg
    simp
    omega
  have hFields : ∀ i (hi : i < live.length),
      raw.machine.nm (raw.machine.nr 17 + 3 + 3 * i) = live[i].id ∧
      raw.machine.nm (raw.machine.nr 17 + 3 + 3 * i + 1) = live[i].u ∧
      raw.machine.nm (raw.machine.nr 17 + 3 + 3 * i + 2) = live[i].v := by
    intro i hi
    rw [hPointers 17 (by decide)]
    exact hCopiedRows i hi
  obtain ⟨hHeaderEnd, hHeaderLive, hNewInput⟩ :=
    expanderRestartHeader_correct s.machine raw.machine birth live n cap eta oldMessage hArrays hShort
      hBirthUnit hUnit rfl hCopyLive ((hReg 62 (by decide)).trans hLabels)
      ((hReg 60 (by decide)).trans hCount) hPointers hReal hFields
  have hHeader := embedCoreBlock_liveRun front expanderRestartHeaderCode post n m 0 T eps G true S tape
    raw 20 hRunning hHeaderLive
  dsimp only at hHeader ⊢
  rw [hStartHeader] at hHeader
  rw [show 21 * live.length + 8 * s.machine.nr 2 + 48 = 20 + copyTicks by dsimp only [copyTicks]; omega,
    Function.iterate_add_apply, hCopy, hHeader]
  have hAt : front.length + ((arithmeticStep expanderRestartHeaderCode)^[20] raw.machine).pc =
      pre.length + 60 := by
    rw [hHeaderEnd]
    simp [front, embedCoreBlock, show expanderRestartCopyCode.length = 40 from rfl, Nat.add_assoc]
  obtain ⟨headerRegs, headerNat, headerReal⟩ := expanderRestartHeader_frame raw.machine rfl hCopyLive
  refine ⟨hAt, hHeaderLive, by simp [raw, u, Nat.add_assoc, Nat.add_comm copyTicks 20],
    ⟨hNewInput.initN, hNewInput.initR, hNewInput.updateN, hNewInput.updateR, hNewInput.reserved⟩, ?_, ?_, ?_⟩
  · intro j hj
    exact (headerRegs j hj).trans (hReg j hj)
  · intro i hi
    have h17 : raw.machine.nr 17 = s.machine.nr 17 := hPointers 17 (by decide)
    exact (headerNat i (by omega) (by omega) (by omega)).trans (hHigh i hi)
  · exact (funext headerReal).trans hReal

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderClearOutput_loop (s : ArithmeticState) (start fuel : ℕ)
    (hPC : s.pc = 4) (hLive : s.halted = false) (hPos : s.nr 8 = start)
    (hEnd : s.nr 11 = start + fuel) (hOne : s.nr 9 = 1)
    (hNat : s.nr 10 = 0) (hReal : s.rr 10 = 0) :
    let t := (arithmeticStep expanderClearOutputCode)^[5 * fuel + 1] s
    t.pc = 9 ∧ t.halted = false ∧
      (∀ a, t.nm a = if start ≤ a ∧ a < start + fuel then 0 else s.nm a) ∧
      (∀ a, t.rm a = if start ≤ a ∧ a < start + fuel then 0 else s.rm a) := by
  induction fuel generalizing s start with
  | zero =>
      simp [expanderClearOutputCode, arithmeticStep, hPC, hLive, hPos, hEnd]
  | succ fuel ih =>
      let step := arithmeticStep expanderClearOutputCode
      let u : ArithmeticState :=
        {s with
          nr := Function.update s.nr 8 (start + 1)
          nm := Function.update s.nm start 0
          rm := Function.update s.rm start 0}
      have hBranch : ¬start + (fuel + 1) ≤ start := by omega
      have first : step^[5] s = u := by
        simp [step, expanderClearOutputCode, arithmeticStep, Function.iterate_succ_apply',
          hPC, hLive, hPos, hEnd, hOne, hNat, hReal, hBranch, u]
      have hRemaining : u.nr 11 = start + 1 + fuel := by
        change s.nr 11 = _
        omega
      have next := ih u (start + 1) hPC hLive (by simp [u]) hRemaining hOne hNat hReal
      obtain ⟨hDone, hActive, hn, hr⟩ := next
      dsimp only
      rw [show 5 * (fuel + 1) + 1 = (5 * fuel + 1) + 5 by omega, Function.iterate_add_apply, first]
      refine ⟨hDone, hActive, ?_, ?_⟩
      · intro a
        rw [hn]
        by_cases same : a = start
        · subst a
          simp [u]
        · simp only [u, Function.update_of_ne same,
            show start + 1 ≤ a ∧ a < start + 1 + fuel ↔ start ≤ a ∧ a < start + (fuel + 1) by omega]
      · intro a
        rw [hr]
        by_cases same : a = start
        · subst a
          simp [u]
        · simp only [u, Function.update_of_ne same,
            show start + 1 ≤ a ∧ a < start + 1 + fuel ↔ start ≤ a ∧ a < start + (fuel + 1) by omega]

theorem expanderClearOutput_correct (s : ArithmeticState) (limit : ℕ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hLimit : s.nr 11 = limit) :
    let t := (arithmeticStep expanderClearOutputCode)^[5 * limit + 5] s
    t.pc = 9 ∧ t.halted = false ∧
      (∀ a, t.nm a = if a < limit then 0 else s.nm a) ∧
      (∀ a, t.rm a = if a < limit then 0 else s.rm a) := by
  let step := arithmeticStep expanderClearOutputCode
  let u := step^[4] s
  have hStart : u.pc = 4 ∧ u.halted = false ∧ u.nr 8 = 0 ∧ u.nr 11 = 0 + limit ∧
      u.nr 9 = 1 ∧ u.nr 10 = 0 ∧ u.rr 10 = 0 ∧ u.nm = s.nm ∧ u.rm = s.rm := by
    simp [u, step, expanderClearOutputCode, arithmeticStep, Function.iterate_succ_apply',
      hPC, hLive, hLimit]
  obtain ⟨hReady, hUnhalted, hPos, hEnd, hOne, hN, hR, hNat, hReal⟩ := hStart
  have hClear := expanderClearOutput_loop u 0 limit hReady hUnhalted hPos hEnd hOne hN hR
  dsimp only
  rw [show 5 * limit + 5 = (5 * limit + 1) + 4 by omega, Function.iterate_add_apply]
  change let t := step^[5 * limit + 1] u; _
  simpa only [step, Nat.zero_le, true_and, Nat.zero_add, hNat, hReal] using hClear

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderRestartClearRotateCode : List ArithmeticInstruction :=
  expanderClearLimit ++ expanderClearOutputCode.map (relocateBranch 4) ++ expanderRotatePhase

/-- Change from a retiring phase to its next slot. The public prefix is
zeroed for the fresh child, and its input and data banks are preserved. -/
theorem expanderRestartClearRotate (s : ArithmeticState) (hPC : s.pc = 0) (hLive : s.halted = false) :
    let limit := 3 * s.nr 60 + 1
    let ticks := 5 * limit + 13
    let t := (arithmeticStep expanderRestartClearRotateCode)^[ticks] s
    t.pc = 17 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 + 1 ∧ t.nr 61 = s.nr 60 ∧
      (∀ i, t.nm i = if i < limit then 0 else s.nm i) ∧
      (∀ i, t.rm i = if i < limit then 0 else s.rm i) ∧
      (∀ j ∉ ([1, 8, 9, 10, 11, 61] : List ℕ), t.nr j = s.nr j) ∧
      (∀ j, j ≠ 10 → t.rr j = s.rr j) := by
  let limit := 3 * s.nr 60 + 1
  let step := arithmeticStep expanderRestartClearRotateCode
  let u := step^[4] s
  have hSetup : u.pc = 4 ∧ u.halted = false ∧ u.nr 11 = limit ∧
      u.nr 1 = s.nr 1 ∧ u.nr 60 = s.nr 60 ∧ u.nm = s.nm ∧ u.rm = s.rm := by
    simp [u, step, expanderRestartClearRotateCode, expanderClearLimit, arithmeticStep,
      Function.iterate_succ_apply', hPC, hLive, limit] <;> omega
  obtain ⟨uPC, uLive, uLimit, uSlot, uCount, uNat, uReal⟩ := hSetup
  let raw := {u with pc := 0}
  let v := (arithmeticStep expanderClearOutputCode)^[5 * limit + 5] raw
  obtain ⟨vPC, vLive, vNat, vReal⟩ := expanderClearOutput_correct raw limit rfl uLive uLimit
  have hShift : shiftPC 4 raw = u := by simp [shiftPC, raw, ← uPC]
  have hMiddle : step^[5 * limit + 5] u = shiftPC 4 v := by
    have mounted := relocateBranch_liveRun expanderClearLimit expanderClearOutputCode expanderRotatePhase
      raw (5 * limit + 5) vLive
    simpa only [step, expanderRestartClearRotateCode, show expanderClearLimit.length = 4 from rfl,
      hShift, v] using mounted
  have clearFrame (j : ℕ) (hJ : j = 1 ∨ j = 60) : v.nr j = u.nr j := by
    apply arithmeticRegister_frame expanderClearOutputCode false j _ raw (5 * limit + 5)
    intro op hOp hWritten
    have hMap := List.mem_map_of_mem (f := writtenRegister) hOp
    rw [hWritten] at hMap
    simp [expanderClearOutputCode, writtenRegister] at hMap
    omega
  let next : ArithmeticState :=
    {v with
      pc := 17
      nr := Function.update (Function.update (Function.update (Function.update v.nr 8 1) 1 (s.nr 1 + 1)) 8 0) 61 (s.nr 60)}
  change v.pc = 9 at vPC
  change v.halted = false at vLive
  have hLast : step^[4] (shiftPC 4 v) = next := by
    simp [step, expanderRestartClearRotateCode, expanderClearLimit, expanderClearOutputCode,
      expanderRotatePhase, relocateBranch, arithmeticStep, Function.iterate_succ_apply', shiftPC, next, vPC, vLive,
      show v.nr 1 = s.nr 1 from (clearFrame 1 (by decide)).trans uSlot,
      show v.nr 60 = s.nr 60 from (clearFrame 60 (by decide)).trans uCount]
  have hRun : step^[5 * limit + 13] s = next := by
    rw [show 5 * limit + 13 = 4 + ((5 * limit + 5) + 4) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply step (5 * limit + 5) 4, hMiddle, hLast]
  have hFrames :
      (∀ j ∉ ([1, 8, 9, 10, 11, 61] : List ℕ), (step^[5 * limit + 13] s).nr j = s.nr j) ∧
      (∀ j, j ≠ 10 → (step^[5 * limit + 13] s).rr j = s.rr j) := by
    constructor
    · intro j hJ
      apply arithmeticRegister_frame expanderRestartClearRotateCode false j _ s _
      intro op hOp hw
      have hm := List.mem_map_of_mem (f := writtenRegister) hOp
      rw [hw] at hm
      exact hJ (by
        simp [expanderRestartClearRotateCode, expanderClearLimit, expanderClearOutputCode, expanderRotatePhase,
          relocateBranch, writtenRegister] at hm ⊢
        tauto)
    · intro j hj
      apply arithmeticRegister_frame expanderRestartClearRotateCode true j _ s _
      intro op hOp hw
      have hm := List.mem_map_of_mem (f := writtenRegister) hOp
      rw [hw] at hm
      exact hj (by
        simpa [expanderRestartClearRotateCode, expanderClearLimit, expanderClearOutputCode, expanderRotatePhase,
          relocateBranch, writtenRegister] using hm)
  change (step^[5 * limit + 13] s).pc = 17 ∧ (step^[5 * limit + 13] s).halted = false ∧
    (step^[5 * limit + 13] s).nr 1 = s.nr 1 + 1 ∧ (step^[5 * limit + 13] s).nr 61 = s.nr 60 ∧
    (∀ i, (step^[5 * limit + 13] s).nm i = if i < limit then 0 else s.nm i) ∧
    (∀ i, (step^[5 * limit + 13] s).rm i = if i < limit then 0 else s.rm i) ∧
    ((∀ j ∉ ([1, 8, 9, 10, 11, 61] : List ℕ), (step^[5 * limit + 13] s).nr j = s.nr j) ∧
      (∀ j, j ≠ 10 → (step^[5 * limit + 13] s).rr j = s.rr j))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hFrames⟩
  · rw [hRun]
  · rw [hRun]
    exact vLive
  · rw [hRun]
    simp [next]
  · rw [hRun]
    simp [next]
  · intro i
    rw [hRun]
    exact (vNat i).trans (by rw [show raw.nm = u.nm from rfl, uNat])
  · intro i
    rw [hRun]
    exact (vReal i).trans (by rw [show raw.rm = u.rm from rfl, uReal])

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Mount an absolute-address core block. The padded arithmetic run
also bounds every instruction address before the block's exit. -/
theorem expanderAbsoluteCore_liveRun (pre post : OnlineProgram) (code : List ArithmeticInstruction)
    (n m T ticks : ℕ) (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape)
    (s : InteractionState) (hDone : s.done = false)
    (hActive : ((arithmeticStep (List.replicate pre.length .halt ++ code))^[ticks] s.machine).halted = false) :
    let p := List.replicate pre.length ArithmeticInstruction.halt ++ code
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let step := onlineStep P n m 0 T eps G true S tape
    (∀ i ≤ ticks, step^[i] s = {s with machine := (arithmeticStep p)^[i] s.machine, work := s.work + i}) ∧
    ∀ i < ticks, pre.length ≤ (step^[i] s).machine.pc ∧ (step^[i] s).machine.pc < pre.length + code.length := by
  let leading : List ArithmeticInstruction := List.replicate pre.length .halt
  let p := leading ++ code
  let P := pre ++ code.map OnlineInstruction.core ++ post
  let raw (i : ℕ) := (arithmeticStep p)^[i] s.machine
  let step := onlineStep P n m 0 T eps G true S tape
  have len : leading.length = pre.length := by simp [leading]
  have range (i : ℕ) (hi : i < ticks) : pre.length ≤ (raw i).pc ∧ (raw i).pc < p.length := by
    have liveUntil := arithmeticRun_live_prefix p s.machine ticks hActive
    have hLower : pre.length ≤ (raw i).pc := by
      by_contra! lower
      have hFetch : p[(raw i).pc]? = some .halt := by
        change (leading ++ code)[(raw i).pc]? = _
        rw [List.getElem?_append_left (by simpa only [len] using lower)]
        simp [leading, lower]
      have next := liveUntil (i + 1) (by omega)
      change (raw (i + 1)).halted = false at next
      dsimp only [raw] at hFetch next
      rw [Function.iterate_succ_apply'] at next
      simp [arithmeticStep, liveUntil i hi.le, hFetch] at next
    exact ⟨hLower, arithmeticRun_live_addresses p s.machine ticks hActive i hi⟩
  have matchStep (i : ℕ) (hi : i < ticks) :
      step {s with machine := raw i, work := s.work + i} =
        {s with machine := raw (i + 1), work := s.work + (i + 1)} := by
    obtain ⟨hLo, hHi⟩ := range i hi
    obtain ⟨op, fetch⟩ : ∃ op, p[(raw i).pc]? = some op :=
      ⟨p[(raw i).pc], List.getElem?_eq_getElem hHi⟩
    have hRaw : code[(raw i).pc - pre.length]? = some op := by
      change (leading ++ code)[(raw i).pc]? = some op at fetch
      rwa [List.getElem?_append_right (by rwa [len]), len] at fetch
    have hTable : (raw i).pc - pre.length < code.length := (List.getElem?_eq_some_iff.mp hRaw).1
    have hFetch : P[(raw i).pc]? = some (.core op) := by
      unfold P
      rw [List.append_assoc, List.getElem?_append_right hLo,
        List.getElem?_append_left (by simpa only [List.length_map]), List.getElem?_map, hRaw]
      rfl
    have live := arithmeticRun_live_prefix p s.machine ticks hActive i hi.le
    have core : (onlineCoreCode P)[(raw i).pc]? = some op := by
      simp only [onlineCoreCode, List.getElem?_map, hFetch, Option.map_some]
    have hNext : raw (i + 1) = arithmeticStep p (raw i) := by simp only [raw, Function.iterate_succ_apply']
    change (raw i).halted = false at live
    have equiv : arithmeticStep (onlineCoreCode P) (raw i) = arithmeticStep p (raw i) := by
      have fetch' : p[(raw i).pc]? = some op := fetch
      simp only [arithmeticStep, core, fetch', live, Bool.false_eq_true, if_false]
    unfold onlineCoreCode at equiv
    simp only [step, onlineStep, hDone, live, hFetch, Bool.false_eq_true, or_self,
      if_false, hNext, Nat.add_assoc]
    exact congrArg (fun machine => {s with machine := machine, work := s.work + (i + 1), done := false}) equiv
  have run (i : ℕ) (hi : i ≤ ticks) : step^[i] s = {s with machine := raw i, work := s.work + i} := by
    induction i with
    | zero => simp [raw]
    | succ i ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        exact matchStep i (by omega)
  refine ⟨run, ?_⟩
  intro i hi
  change pre.length ≤ (step^[i] s).machine.pc ∧ (step^[i] s).machine.pc < pre.length + code.length
  rw [run i hi.le]
  have inside := range i hi
  simpa only [p, List.length_append, len] using inside

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Coordinator work with no draws runs unchanged in the routed tape
model, even when it changes the selected context. -/
theorem expander_routed_no_draw (slots : ℕ) (P : OnlineProgram) (n m T : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (ticks : ℕ) :
    let selected := tapes (schedulerActiveSlot slots s)
    let tape := schedulerSegmentTape (fun _ => 0) selected s.history.2.2.length 0
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
    t.history.2.2.length = s.history.2.2.length →
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s, tapes) = (t, tapes) := by
  let j := schedulerActiveSlot slots s
  let tape := schedulerSegmentTape (fun _ => 0) (tapes j) s.history.2.2.length 0
  let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
  dsimp only
  intro hCount
  change t.history.2.2.length = s.history.2.2.length at hCount
  have hStream : tapes j = fun i => tape (s.history.2.2.length + i) := by
    funext i
    simp [tape, schedulerSegmentTape_tail]
  have none := noDraw_of_equal_count P n m 0 T eps G true S tape s ticks hCount
  have hRoute := schedulerRouted_from_single slots P n m 0 T eps G true S s tapes tape ticks
    hStream (fun i hi hd => (none i hi hd).elim)
  dsimp only at hRoute ⊢
  rw [show ((onlineStep P n m 0 T eps G true S tape)^[ticks] s).history.2.2.length =
    s.history.2.2.length from hCount, ← hStream, Function.update_eq_self] at hRoute
  exact hRoute

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderFreshBanks_of_childFrame {s t : ArithmeticState} (j : ℕ)
    (frame : ChildRunFrame s t) (hRange : j < 2 ^ s.nr 2) (hSlot : j ≠ s.nr 1) (hLog : j ≠ 0)
    (hNat : contextBankView s.nm (s.nr 56) (s.nr 2) j = fun _ => 0)
    (hReal : contextBankView s.rm (s.nr 56) (s.nr 2) j = fun _ => 0) :
    contextBankView t.nm (t.nr 56) (t.nr 2) j = (fun _ => 0) ∧
      contextBankView t.rm (t.nr 56) (t.nr 2) j = (fun _ => 0) := by
  have floor := frame.control 56 (by decide)
  have bits := frame.control 2 (by decide)
  rw [floor, bits]
  constructor <;> funext i
  · exact (frame.privateCell j hRange hSlot i (Or.inl hLog)).1.trans (congrFun hNat i)
  · exact (frame.privateCell j hRange hSlot i (Or.inl hLog)).2.trans (congrFun hReal i)

/-- Restore the zero registers of an unused phase slot with the
existing context loader. Both physical memory banks are preserved. -/
theorem expanderRestoreFreshRouted (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T slots : ℕ) (eps : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = pre.length) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hSupported : RegistersSupported regs (activeChildState s.machine 0))
    (hNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 1) = fun _ => 0)
    (hReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 1) = fun _ => 0) :
    let P := pre ++ (restoreChildRegistersCode pre.length regs).map OnlineInstruction.core ++ post
    let ticks := regs.length * (4 * s.machine.nr 2 + 11)
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧
      t.machine.pc = pre.length + 14 * regs.length ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      activeChildState t.machine 0 = ({} : ArithmeticState) ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 8 ≤ j ∧ j < 64 → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 8 ≤ j ∧ j < 64 → t.machine.rr j = s.machine.rr j) ∧
      (∀ i < ticks, pre.length ≤ ((routed^[i]) (s,tapes)).1.machine.pc) := by
  let code := restoreChildRegistersCode pre.length regs
  let leading : List ArithmeticInstruction := List.replicate pre.length .halt
  let P := pre ++ code.map OnlineInstruction.core ++ post
  let ticks := regs.length * (4 * s.machine.nr 2 + 11)
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  have len : leading.length = pre.length := by simp [leading]
  have saved := StoredChild.fresh regs s.machine hNat hReal
  have view := restore_stored_child leading [] regs s.machine {} (hPC.trans len.symm) hLive hSupported saved
  have certified := restoreChildRegistersCode_correct leading [] regs s.machine (hPC.trans len.symm) hLive
  dsimp only at certified view
  rw [len, List.append_nil] at certified view
  obtain ⟨pc, active, nm, rm, nr, rr, _, _⟩ := certified
  obtain ⟨physicalRun, inBlock⟩ := expanderAbsoluteCore_liveRun pre post code n m T ticks eps G S tape s hDone active
  have run := physicalRun ticks le_rfl
  have count : ((onlineStep P n m 0 T eps G true S tape)^[ticks] s).history.2.2.length =
      s.history.2.2.length := by rw [run]
  have route := expander_routed_no_draw slots P n m T eps G S s tapes ticks count
  dsimp only at route ⊢
  rw [route, run]
  refine ⟨rfl, pc, active, rfl, view, nm, rm, ?_, ?_, ?_⟩
  · intro j hj
    exact nr j (by omega) (fun i _ => by unfold childReg; omega)
  · intro j hj
    exact rr j (by omega) (fun i _ => by unfold childReg; omega)
  · intro i hi
    have noReads : ((onlineStep P n m 0 T eps G true S tape)^[i] s).history.2.2.length =
        s.history.2.2.length := by rw [physicalRun i hi.le]
    rw [expander_routed_no_draw slots P n m T eps G S s tapes i noReads]
    exact (inBlock i hi).1

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- A raw arithmetic passage mounted at a physical offset cannot
visit any instruction preceding that offset before its live exit. -/
theorem expanderRouted_core_lower {slots : ℕ} (pre post : OnlineProgram)
    (code : List ArithmeticInstruction) (n m T ticks : ℕ) (eps : ℝ) (G : Graph) (S : Strategy)
    (raw : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (opened : raw.done = false) (exits : ((arithmeticStep code)^[ticks] raw.machine).halted = false) :
    let P := embedCoreBlock pre code post
    let physical := {raw with machine := shiftPC pre.length raw.machine}
    let step := optionalSchedulerDraw (schedulerDrawStates P)
      (fun u r => onlineStep P n m 0 T eps G true S (fun _ => r) u)
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    ∀ i ≤ ticks, pre.length ≤ ((step^[i]) (physical,tapes)).1.machine.pc := by
  let P := embedCoreBlock pre code post
  let physical := {raw with machine := shiftPC pre.length raw.machine}
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots physical))
    physical.history.2.2.length 0
  dsimp only
  intro i hi
  have running := arithmeticRun_live_prefix code raw.machine ticks exits i hi
  have linked := embedCoreBlock_liveRun pre code post n m 0 T eps G true S tape raw i opened running
  change (onlineStep P n m 0 T eps G true S tape)^[i] physical = _ at linked
  have reads : ((onlineStep P n m 0 T eps G true S tape)^[i] physical).history.2.2.length =
      physical.history.2.2.length := by rw [linked]
  have routed := expander_routed_no_draw slots P n m T eps G S physical tapes i reads
  rw [routed, linked]
  exact Nat.le_add_right _ _

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderCoordinator_restartCommitRouted (D q K n m T slots cap childPC a r : ℕ)
    (eps eta : ℝ) (G birth live : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots + 1) → BucketTape) (oldMessage : EncodedUpdate)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).restart)
    (hRunning : s.done = false) (hLive : s.machine.halted = false)
    (hCount : s.machine.nr 60 = live.length) (hLabels : s.machine.nr 62 = n)
    (hArrays : ChildInputArrays s.machine n cap eta birth oldMessage)
    (hShort : live.length ≤ birth.length) (hBirthUnit : UnweightedInput birth)
    (hUnit : UnweightedInput live)
    (hCursor : (activeChildState s.machine childPC).nr 25 = a + 3 * live.length)
    (hRows : ExpanderScanBuffer (activeChildState s.machine childPC).nm
      (activeChildState s.machine childPC).rm a r live) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let ticks := 21 * live.length + 8 * s.machine.nr 2 + 48
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.restart + 60 ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      ChildInputArrays t.machine n live.length eta live ([], []) ∧
      (∀ j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ), t.machine.nr j = s.machine.nr j) ∧
      (∀ i ≥ s.machine.nr 56, t.machine.nm i = s.machine.nm i) ∧ t.machine.rm = s.machine.rm := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  let ticks := 21 * live.length + 8 * s.machine.nr 2 + 48
  obtain ⟨front, hFront, hCode⟩ := expanderCoordinator_restartLayout D q K
  change front.length = A.restart at hFront
  let rows := embedCoreBlock front expanderRestartCopyCode []
  let regs := switchRegistersWithStrength (exactStorageOnlineProgram ++ expanderRestartScanChild)
    (configurableAdditiveProgram 2000 2001)
  let tail := (expanderRestartContinuation A.restart A.exactChild A.sampledChild regs).drop 60
  have hMount : P = embedCoreBlock rows expanderRestartHeaderCode tail := by
    change expanderCoordinatorProgram D q K = _
    rw [hCode]
    simp only [tail, expanderRestartContinuation, expanderCoreAt, rows, embedCoreBlock, List.append_nil,
      List.length_append, List.length_map, hFront, List.append_assoc] <;> rfl
  let raw := {s with machine := {s.machine with pc := 0}}
  have hShift : {raw with machine := shiftPC front.length raw.machine} = s := by
    change s.machine.pc = A.restart at hPC
    simp only [raw, shiftPC, Nat.add_zero, hFront, ← hPC]
  have arrays : ChildInputArrays raw.machine n cap eta birth oldMessage :=
    ⟨hArrays.initN, hArrays.initR, hArrays.updateN, hArrays.updateR, hArrays.reserved⟩
  have commit := expanderRestartCommit front tail n m T cap childPC a r eps eta G birth live S tape raw
    oldMessage rfl hRunning hLive hCount hLabels arrays hShort hBirthUnit hUnit hCursor hRows
  dsimp only at commit
  rw [← hMount, hShift] at commit
  obtain ⟨exit, active, state, input, regs, nat, real⟩ := commit
  have count := congrArg (fun u : InteractionState => u.history.2.2.length) state
  have route := expander_routed_no_draw slots P n m T eps G S s tapes ticks count
  dsimp only at route ⊢
  rw [route]
  exact ⟨rfl, exit.trans (congrArg (· + 60) hFront), active, state, input, regs, nat, real⟩

def expanderRestartSeedTail (D q K : ℕ) (base : ℕ) : OnlineProgram :=
  let A := expanderCoordinatorAddresses D q K
  expanderCoreAt base storeLogArenaCode ++
    expanderRestoreCoefficient.map .core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild A.exactChild A.sampledChild]

def expanderRestartRestoreTail (D q K : ℕ) : OnlineProgram :=
  let base := (expanderCoordinatorAddresses D q K).restart + 77
  let restore := restoreChildRegistersCode base expanderRestartRegisters
  restore.map OnlineInstruction.core ++ expanderRestartSeedTail D q K (base + restore.length)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem expanderCoordinator_rotateLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ pre : OnlineProgram, pre.length = A.restart + 60 ∧
      expanderCoordinatorProgram D q K =
        embedCoreBlock pre expanderRestartClearRotateCode (expanderRestartRestoreTail D q K) := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  obtain ⟨front, hFront, hCode⟩ := expanderCoordinator_restartLayout D q K
  change front.length = A.restart at hFront
  let pre := front ++ expanderCoreAt A.restart expanderRestartCopyCode ++
    expanderCoreAt (A.restart + 40) expanderRestartHeaderCode
  let regs := expanderRestartRegisters
  let tail := expanderRestartRestoreTail D q K
  have preLen : pre.length = A.restart + 60 := by
    simp only [pre, expanderCoreAt, List.length_append, List.length_map, hFront,
      show expanderRestartCopyCode.length = 40 from rfl, show expanderRestartHeaderCode.length = 20 from rfl]
  have hMount : P = embedCoreBlock pre expanderRestartClearRotateCode tail := by
    change P = front ++ expanderRestartContinuation A.restart A.exactChild A.sampledChild regs at hCode
    rw [hCode]
    unfold embedCoreBlock
    rw [preLen]
    simp only [pre, tail, expanderRestartRestoreTail, expanderRestartSeedTail,
      expanderRestartContinuation, expanderCoreAt, expanderRestartClearRotateCode,
      List.map_append, List.map_map, Function.comp_def, List.length_append, List.length_map,
      show expanderRestartCopyCode.length = 40 from rfl, show expanderRestartHeaderCode.length = 20 from rfl,
      show expanderClearLimit.length = 4 from rfl, show expanderClearOutputCode.length = 9 from rfl,
      show expanderRotatePhase.length = 4 from rfl, List.append_assoc, Nat.add_assoc, Nat.reduceAdd]
    simp only [expanderClearLimit, expanderClearOutputCode, expanderRotatePhase, List.map_cons,
      List.map_nil, relocateBranch, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd,
      regs, A]
  exact ⟨pre, preLen, hMount⟩

theorem expanderCoordinator_restoreLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ pre : OnlineProgram, pre.length = A.restart + 77 ∧
      expanderCoordinatorProgram D q K = pre ++ expanderRestartRestoreTail D q K := by
  let A := expanderCoordinatorAddresses D q K
  obtain ⟨front, len, layout⟩ := expanderCoordinator_rotateLayout D q K
  let pre := embedCoreBlock front expanderRestartClearRotateCode []
  refine ⟨pre, ?_, ?_⟩
  · simp only [pre, embedCoreBlock, List.length_append, List.length_nil, List.length_map, Nat.add_zero,
      len, show expanderRestartClearRotateCode.length = 17 from rfl]
  · simpa only [pre, embedCoreBlock, List.append_nil] using layout

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem expanderCoordinator_restartRotateRouted (D q K n m T slots : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).restart + 60)
    (hRunning : s.done = false) (hLive : s.machine.halted = false) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let limit := 3 * s.machine.nr 60 + 1
    let ticks := 5 * limit + 13
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.restart + 77 ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      t.machine.nr 1 = s.machine.nr 1 + 1 ∧ t.machine.nr 61 = s.machine.nr 60 ∧
      (∀ i, t.machine.nm i = if i < limit then 0 else s.machine.nm i) ∧
      (∀ i, t.machine.rm i = if i < limit then 0 else s.machine.rm i) ∧
      (∀ j ∉ ([1, 8, 9, 10, 11, 61] : List ℕ), t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j ≠ 10 → t.machine.rr j = s.machine.rr j) ∧
      (∀ i < ticks, A.restart + 60 ≤ ((routed^[i]) (s,tapes)).1.machine.pc) := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  let limit := 3 * s.machine.nr 60 + 1
  let ticks := 5 * limit + 13
  obtain ⟨pre, preLen, hMount⟩ := expanderCoordinator_rotateLayout D q K
  let tail := expanderRestartRestoreTail D q K
  let raw := {s with machine := {s.machine with pc := 0}}
  have hShift : {raw with machine := shiftPC pre.length raw.machine} = s := by
    change s.machine.pc = A.restart + 60 at hPC
    change pre.length = A.restart + 60 at preLen
    simp only [raw, shiftPC, Nat.add_zero, preLen, ← hPC]
  obtain ⟨exit, active, slot, birth, nm, rm, nr, rr⟩ :=
    expanderRestartClearRotate raw.machine rfl hLive
  have mounted := embedCoreBlock_liveRun pre expanderRestartClearRotateCode tail
    n m 0 T eps G true S tape raw ticks hRunning active
  rw [← hMount, hShift] at mounted
  have count : ((onlineStep P n m 0 T eps G true S tape)^[ticks] s).history.2.2.length =
      s.history.2.2.length := by rw [mounted]
  have route := expander_routed_no_draw slots P n m T eps G S s tapes ticks count
  dsimp only at route ⊢
  rw [route, mounted]
  have out : pre.length + ((arithmeticStep expanderRestartClearRotateCode)^[ticks] raw.machine).pc =
      A.restart + 77 := by
    rw [exit, preLen]
  have range := expanderRouted_core_lower pre tail expanderRestartClearRotateCode n m T ticks eps G S
    raw tapes hRunning active
  rw [← hMount, hShift, preLen] at range
  exact ⟨rfl, out, active, rfl, slot, birth, nm, rm, nr, rr, fun i hi => range i hi.le⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
theorem expanderCoordinator_restartRestoreRouted (D q K n m T slots : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).restart + 77)
    (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hSupported : RegistersSupported expanderRestartRegisters (activeChildState s.machine 0))
    (hNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 1) = fun _ => 0)
    (hReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 1) = fun _ => 0) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let ticks := expanderRestartRegisters.length * (4 * s.machine.nr 2 + 11)
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧
      t.machine.pc = A.restart + 77 + 14 * expanderRestartRegisters.length ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      activeChildState t.machine 0 = ({} : ArithmeticState) ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 8 ≤ j ∧ j < 64 → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 8 ≤ j ∧ j < 64 → t.machine.rr j = s.machine.rr j) ∧
      (∀ i < ticks, A.restart + 77 ≤ ((routed^[i]) (s,tapes)).1.machine.pc) := by
  let A := expanderCoordinatorAddresses D q K
  obtain ⟨pre, len, code⟩ := expanderCoordinator_restoreLayout D q K
  change pre.length = A.restart + 77 at len
  let restore := restoreChildRegistersCode pre.length expanderRestartRegisters
  let tail := expanderRestartSeedTail D q K (pre.length + restore.length)
  have layout : expanderCoordinatorProgram D q K =
      pre ++ (restoreChildRegistersCode pre.length expanderRestartRegisters).map OnlineInstruction.core ++ tail := by
    rw [code]
    simp only [tail, restore, expanderRestartRestoreTail, len, List.append_assoc] <;> rfl
  have run := expanderRestoreFreshRouted pre tail expanderRestartRegisters
    n m T slots eps G S s tapes (hPC.trans len.symm) hLive hDone hSupported hNat hReal
  dsimp only at run ⊢
  simp only [← layout] at run
  obtain ⟨sameTape, atPC, active, state, view, nat, real, nr, rr, range⟩ := run
  exact ⟨sameTape, atPC.trans (congrArg (· + 14 * expanderRestartRegisters.length) len),
    active, state, view, nat, real, nr, rr, fun i hi => len ▸ range i hi⟩

theorem expanderCoordinator_seedLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    let base := A.restart + 77
    let afterRestore := base + (restoreChildRegistersCode base expanderRestartRegisters).length
    ∃ pre : OnlineProgram, pre.length = afterRestore ∧
      expanderCoordinatorProgram D q K = pre ++ expanderRestartSeedTail D q K afterRestore := by
  let A := expanderCoordinatorAddresses D q K
  let base := A.restart + 77
  let restore := restoreChildRegistersCode base expanderRestartRegisters
  obtain ⟨front, len, layout⟩ := expanderCoordinator_restoreLayout D q K
  let pre := front ++ restore.map OnlineInstruction.core
  refine ⟨pre, ?_, ?_⟩
  · change front.length = base at len
    simp only [pre, List.length_append, List.length_map, len] <;> rfl
  · simpa only [pre, restore, base, A, expanderRestartRestoreTail, List.append_assoc] using layout

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- The geometry of a committed replacement input before its slot is
rotated. Its input arrays are above the region cleared by rotation. -/
structure ExpanderCommittedLayout {x : ExpanderLoopInput} (s : InteractionState) (birth : Graph) : Prop where
  ready : s.machine.pc = x.addresses.restart + 60
  opened : s.done = false
  live : s.machine.halted = false
  count : s.machine.nr 60 = birth.length
  labels : s.machine.nr 62 = x.n
  bits : s.machine.nr 2 = x.bits
  inputs : ChildInputArrays s.machine x.n birth.length x.eta birth ([], [])
  outside : ∀ j, 17 ≤ j → j ≤ 20 → 3 * birth.length < s.machine.nr j
  sep : s.machine.nr 17 + s.machine.nr 21 ≤ s.machine.nr 19
  room : s.machine.nr 19 + 2 ≤ s.machine.nr 56
  metaBelowFloor : s.machine.nr 57 < s.machine.nr 56
  metaRegion : 3 * birth.length < s.machine.nr 57
  coefficient : s.machine.rm (s.machine.nr 57) = ((10000*x.childStrength : ℕ) : ℝ)

theorem expanderLoop_committedLayout {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks scanned committed : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (old : ExpanderLoopMachineCheckpoint tapes tick p)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (retired : q.retires (x.run tapes q.callbackTick).1)
    (pc : (x.run tapes committed).1.machine.pc = x.addresses.restart + 60)
    (opened : (x.run tapes committed).1.done = false) (live : (x.run tapes committed).1.machine.halted = false)
    (input : ChildInputArrays (x.run tapes committed).1.machine x.n (q.child tapes).G.length x.eta
      (q.child tapes).G ([], []))
    (registers : ∀ j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ),
      (x.run tapes committed).1.machine.nr j = (x.run tapes (q.callbackTick+dispatchTicks)).1.machine.nr j)
    (real : (x.run tapes committed).1.machine.rm = (x.run tapes scanned).1.machine.rm)
    (scan : ChildRunFrame (x.run tapes (q.callbackTick+dispatchTicks)).1.machine (x.run tapes scanned).1.machine) :
    ExpanderCommittedLayout (x := x) (x.run tapes committed).1 (q.child tapes).G := by
  let m := (x.run tapes committed).1.machine
  let prev := (x.run tapes tick).1.machine
  let start := (x.run tapes (q.callbackTick+dispatchTicks)).1.machine
  have preserved (j : ℕ) (h : j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 61, 62] : List ℕ)) :
      m.nr j = prev.nr j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact (registers j (by simp; omega)).trans
      ((d.registers j (by omega) (by omega) (by omega)).trans
        ((a.runFrame.control j (by omega)).trans (a.registers j (by simp; omega))))
  have short : (q.child tapes).G.length ≤ p.birth.length := by
    have h := retired.2.2
    rw [a.graph, ← a.childGraph, a.birth] at h
    omega
  have upper : (q.child tapes).G.length ≤ x.m := short.trans ready.birthCapacity
  have count : m.nr 60 = (q.child tapes).G.length := by
    rw [registers 60 (by decide), d.retirementCount retired, a.graph, ← a.childGraph]
  have metaBelow : prev.nr 57 < prev.nr 56 := by rw [old.location, old.floor]; omega
  have scanMeta : prev.nr 57 < start.nr 56 := by
    rw [← registers 56 (by decide), preserved 56 (by decide)]
    exact metaBelow
  have childMeta : prev.nr 57 < ((x.run tapes mounted).1.machine.nr 56) := by
    rwa [a.registers 56 (by decide)]
  refine ⟨pc, opened, live, count, (preserved 62 (by decide)).trans ready.labels,
    (preserved 2 (by decide)).trans ready.bits, input, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j lo hi
    rw [preserved j (by simp; omega)]
    exact (Nat.mul_le_mul_left _ short).trans_lt (ready.inputOutside j lo hi)
  · rw [preserved 17 (by decide), preserved 19 (by decide)]
    have oldSep := ready.inputSep
    have length := input.initN.length_eq
    have oldLength := ready.input.initN.length_eq
    rw [weighted_initialNatInput_length] at length oldLength
    change prev.nr 17 + m.nr 21 ≤ prev.nr 19
    change m.nr 21 = 3 * (q.child tapes).G.length + 3 at length
    change prev.nr 21 = 3 * p.birth.length + 3 at oldLength
    change prev.nr 17 + prev.nr 21 ≤ prev.nr 19 at oldSep
    omega
  · rw [preserved 19 (by decide), preserved 56 (by decide)]
    exact ready.room
  · rw [preserved 57 (by decide), preserved 56 (by decide)]
    exact metaBelow
  · rw [preserved 57 (by decide), old.location]
    omega
  · rw [preserved 57 (by decide), real]
    exact (scan.realCell _ scanMeta).trans ((congrFun d.real _).trans
      ((a.runFrame.realCell _ childMeta).trans ((congrFun a.realPrefix _).trans old.coefficient)))

/-- The untouched banks remain untouched through the part of rotation
that clears precisely the public buffer. -/
theorem expanderLoop_rotatedBank {x : ExpanderLoopInput} {tapes : x.Tapes}
    {start : ℕ} {birth : Graph}
    (layout : ExpanderCommittedLayout (x := x) (x.run tapes start).1 birth)
    (unusedN : contextBankView (x.run tapes start).1.machine.nm ((x.run tapes start).1.machine.nr 56)
      ((x.run tapes start).1.machine.nr 2) ((x.run tapes start).1.machine.nr 1 + 1) = (fun _ => 0))
    (unusedR : contextBankView (x.run tapes start).1.machine.rm ((x.run tapes start).1.machine.nr 56)
      ((x.run tapes start).1.machine.nr 2) ((x.run tapes start).1.machine.nr 1 + 1) = (fun _ => 0)) :
    let s := (x.step^[5 * (3 * birth.length + 1) + 13]) (x.run tapes start)
    contextBankView s.1.machine.nm (s.1.machine.nr 56) (s.1.machine.nr 2) (s.1.machine.nr 1) = (fun _ => 0) ∧
    contextBankView s.1.machine.rm (s.1.machine.nr 56) (s.1.machine.nr 2) (s.1.machine.nr 1) = (fun _ => 0) := by
  let s := x.run tapes start
  have run := expanderCoordinator_restartRotateRouted x.D x.q x.strength x.n x.m x.T x.slots
    x.eps x.graph x.strategy s.1 s.2 layout.ready layout.opened layout.live
  dsimp only at run
  rw [layout.count] at run
  obtain ⟨_, _, _, _, slot, _, nat, real, regs, _, _⟩ := run
  have high : 3 * birth.length < s.1.machine.nr 56 := layout.metaRegion.trans layout.metaBelowFloor
  obtain ⟨sameN, sameR⟩ :=
    expanderLoop_bankOutside (3 * birth.length) (s.1.machine.nr 1 + 1) high
      (regs 56 (by simp)) (regs 2 (by simp)) (by
        intro i hi
        simp only [nat, real, if_neg (show ¬ i < 3 * birth.length + 1 by omega), and_self])
  dsimp only
  change ((x.step^[5 * (3 * birth.length + 1) + 13]) (x.run tapes start)).1.machine.nr 1 =
    (x.run tapes start).1.machine.nr 1 + 1 at slot
  rw [slot]
  exact ⟨sameN.trans unusedN, sameR.trans unusedR⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The physical scheduler can change its low-memory buffers and its
control registers without changing the mounted child's resumed state. -/
theorem expanderActiveChildState_frame {s t : ArithmeticState} (pc : ℕ)
    (hSlot : t.nr 1 = s.nr 1) (hBits : t.nr 2 = s.nr 2) (hBase : t.nr 56 = s.nr 56)
    (hHalt : t.halted = s.halted)
    (hRegs : ∀ j ≥ 64, t.nr j = s.nr j ∧ t.rr j = s.rr j)
    (hMemory : ∀ i ≥ s.nr 56, t.nm i = s.nm i ∧ t.rm i = s.rm i) :
    activeChildState t pc = activeChildState s pc := by
  let u := activeChildState t pc
  let v := activeChildState s pc
  have hHigh (j : ℕ) : 64 ≤ childReg j := by simp [childReg]
  have hAddress (j : ℕ) :
      s.nr 56 ≤ contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + childDataCell j) := by
    have scale := Nat.le_mul_of_pos_right (s.nr 56 + childDataCell j)
      (show 0 < (2 : ℕ) ^ s.nr 2 by positivity)
    unfold contextAddress
    omega
  have hNR : u.nr = v.nr := funext fun j => (hRegs _ (hHigh j)).1
  have hRR : u.rr = v.rr := funext fun j => (hRegs _ (hHigh j)).2
  have hNM : u.nm = v.nm := by
    funext j
    simpa only [u, v, activeChildState, contextBankView, hSlot, hBits, hBase] using
      (hMemory _ (hAddress j)).1
  have hRM : u.rm = v.rm := by
    funext j
    simpa only [u, v, activeChildState, contextBankView, hSlot, hBits, hBase] using
      (hMemory _ (hAddress j)).2
  have hPC : u.pc = v.pc := rfl
  have hActive : u.halted = v.halted := hHalt
  change u = v
  cases hu : u
  cases hv : v
  simp only [hu, hv, ArithmeticState.mk.injEq] at hPC hNR hRR hNM hRM hActive ⊢
  exact ⟨hPC, hNR, hRR, hNM, hRM, hActive⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderSeedPhase_correct (s : ArithmeticState) (pc : ℕ) (coefficient : ℝ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hStrength : s.rr 62 = coefficient)
    (hZero : s.rr 63 = 0) :
    let t := (arithmeticStep expanderSeedPhaseCode)^[7] s
    t.pc = 7 ∧ t.halted = false ∧ t.nr 35 = s.nr 40 ∧ t.nr 63 = 0 ∧
      (activeChildState t pc).rr 2000 = coefficient ∧ (activeChildState t pc).rr 2001 = 0 ∧
      t.nm = s.nm ∧ t.rm = Function.update s.rm (s.nr 57) coefficient ∧
      (∀ j, j ≠ 8 → j ≠ 35 → j ≠ 63 → t.nr j = s.nr j) := by
  simp [expanderSeedPhaseCode, arithmeticStep, Function.iterate_succ_apply', activeChildState, virtualState,
    childReg, hPC, hLive, hStrength, hZero, Function.update_apply]
  intro j h8 h35 h63
  simp [h8, h35, h63]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Seeding changes the active virtual state only at the two reserved
real registers. The persistent coefficient lives below its data bank. -/
theorem expanderSeedPhase_activeView (s : ArithmeticState) (pc : ℕ) (coefficient : ℝ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hCoefficient : s.rr 62 = coefficient)
    (hZero : s.rr 63 = 0) (hMetadata : s.nr 57 < s.nr 56) :
    let t := (arithmeticStep expanderSeedPhaseCode)^[7] s
    let view := activeChildState s pc
    activeChildState t pc =
      {view with rr := Function.update (Function.update view.rr 2001 0) 2000 coefficient} := by
  let t := (arithmeticStep expanderSeedPhaseCode)^[7] s
  let v := activeChildState s pc
  let u := activeChildState t pc
  obtain ⟨_, active, _, _, value, zero, hNat, hReal, hReg⟩ :=
    expanderSeedPhase_correct s pc coefficient hPC hLive hCoefficient hZero
  change t.nm = s.nm at hNat
  change t.rm = Function.update s.rm (s.nr 57) coefficient at hReal
  have hTReal (j : ℕ) (h8 : j ≠ 8) (hCoefficientReg : j ≠ childReg 2000)
      (hZeroReg : j ≠ childReg 2001) : t.rr j = s.rr j := by
    simp [t, expanderSeedPhaseCode, arithmeticStep, Function.iterate_succ_apply', hPC, hLive,
      Function.update_of_ne h8, Function.update_of_ne hCoefficientReg, Function.update_of_ne hZeroReg]
  have hNR : u.nr = v.nr := by
    funext j
    change t.nr (childReg j) = s.nr (childReg j)
    exact hReg _ (by simp [childReg]; omega) (by simp [childReg]; omega) (by simp [childReg]; omega)
  have hRR : u.rr = Function.update (Function.update v.rr 2001 0) 2000 coefficient := by
    funext j
    by_cases hC : j = 2000
    · subst j
      simpa only [Function.update_self] using value
    · by_cases hZ : j = 2001
      · subst j
        simpa only [Function.update_of_ne (by decide : (2001 : ℕ) ≠ 2000), Function.update_self] using zero
      · rw [Function.update_of_ne hC, Function.update_of_ne hZ]
        change t.rr (childReg j) = s.rr (childReg j)
        exact hTReal _ (by simp [childReg]; omega)
          (by simp only [childReg]; omega) (by simp only [childReg]; omega)
  have control (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 56) : t.nr j = s.nr j := by
    exact hReg j (by omega) (by omega) (by omega)
  have hNM : u.nm = v.nm := by
    simp only [u, v, activeChildState, hNat, control 1 (by decide), control 2 (by decide),
      control 56 (by decide)]
  have hRM : u.rm = v.rm := by
    funext i
    have power : 0 < (2 : ℕ) ^ s.nr 2 := by positivity
    have lower : s.nr 56 ≤ contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + childDataCell i) := by
      have fact := Nat.le_mul_of_pos_right (s.nr 56 + childDataCell i) power
      unfold contextAddress
      omega
    simp only [u, v, activeChildState, contextBankView, control 1 (by decide), control 2 (by decide),
      control 56 (by decide), hReal, Function.update_of_ne (show
        contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + childDataCell i) ≠ s.nr 57 by omega)]
  have hHalt : u.halted = v.halted := active.trans hLive.symm
  have hPos : u.pc = v.pc := rfl
  change u = {v with rr := Function.update (Function.update v.rr 2001 0) 2000 coefficient}
  cases hu : u
  cases hv : v
  simp only [hu, hv, ArithmeticState.mk.injEq] at hPos hNR hRR hNM hRM hHalt ⊢
  exact ⟨hPos, hNR, hRR, hNM, hRM, hHalt⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Seed a fresh child and choose its storage branch after the input
dimensions and coefficient are ready. Used for initialization and restart. -/
theorem expanderSeedEntry_online (before rest : OnlineProgram) (exactEntry sampledEntry n m T : ℕ)
    (eps coefficient : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = before.length) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hCoefficient : s.machine.rr 62 = coefficient) (hZero : s.machine.rr 63 = 0)
    (hMetadata : s.machine.nr 57 < s.machine.nr 56) :
    let P := embedCoreBlock before expanderSeedPhaseCode
      ([expanderSelectChild exactEntry sampledEntry] ++ rest)
    let t := (onlineStep P n m 0 T eps G true S tape)^[8] s
    t.machine.pc = (if s.machine.nr 61 ≤ s.machine.nr 62 then exactEntry else sampledEntry) ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + 8} ∧
      t.machine.nr 35 = s.machine.nr 40 ∧ t.machine.nr 63 = 0 ∧
      (activeChildState t.machine 0).rr 2000 = coefficient ∧ (activeChildState t.machine 0).rr 2001 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = Function.update s.machine.rm (s.machine.nr 57) coefficient ∧
      (∀ j, j ≠ 8 → j ≠ 35 → j ≠ 63 → t.machine.nr j = s.machine.nr j) ∧
      activeChildState t.machine 0 = {activeChildState s.machine 0 with
        rr := Function.update (Function.update (activeChildState s.machine 0).rr 2001 0) 2000 coefficient} ∧
      (∀ i < 8, before.length ≤ ((onlineStep P n m 0 T eps G true S tape)^[i] s).machine.pc) := by
  let after := [expanderSelectChild exactEntry sampledEntry] ++ rest
  let P := embedCoreBlock before expanderSeedPhaseCode after
  let step := onlineStep P n m 0 T eps G true S tape
  let raw := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep expanderSeedPhaseCode)^[7] raw.machine
  let seeded : InteractionState := {raw with machine := shiftPC before.length u, work := raw.work + 7}
  obtain ⟨hExit, hActive, hLog, hFlag, hValue, hClear, hNat, hReal, hFrame⟩ :=
    expanderSeedPhase_correct raw.machine 0 coefficient rfl hLive hCoefficient hZero
  have hMount := embedCoreBlock_liveRun before expanderSeedPhaseCode after n m 0 T eps G true
    S tape raw 7 hDone hActive
  have hShift : {raw with machine := shiftPC before.length raw.machine} = s := by
    simp only [raw, shiftPC, Nat.add_zero, ← hPC]
  have hFirst : step^[7] s = seeded := by
    simpa only [step, hShift, seeded, u] using hMount
  have hFetch : P[seeded.machine.pc]? = some (expanderSelectChild exactEntry sampledEntry) := by
    unfold P
    have loc : seeded.machine.pc = before.length + 7 := by change before.length + u.pc = _; rw [hExit]
    have len : (embedCoreBlock before expanderSeedPhaseCode []).length = before.length + 7 := by
      simp [embedCoreBlock, expanderSeedPhaseCode]
    rw [show embedCoreBlock before expanderSeedPhaseCode after =
        embedCoreBlock before expanderSeedPhaseCode [] ++ after by simp only [embedCoreBlock, List.append_nil],
      loc, ← len, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  let branch := if s.machine.nr 61 ≤ s.machine.nr 62 then exactEntry else sampledEntry
  let final : InteractionState := {seeded with machine := {seeded.machine with pc := branch}, work := seeded.work + 1}
  have hSecond : step seeded = final := by
    have keep (i : ℕ) (hi : i = 61 ∨ i = 62) : seeded.machine.nr i = s.machine.nr i :=
      hFrame i (by omega) (by omega) (by omega)
    simp only [step, onlineStep, show seeded.done = false from hDone,
      show seeded.machine.halted = false from hActive, hFetch, Bool.false_eq_true, or_self, if_false,
      expanderSelectChild, arithmeticStep, List.getElem?_map, Option.map_some, keep 61 (by decide),
      keep 62 (by decide), final, branch]
  have hRun : (onlineStep P n m 0 T eps G true S tape)^[8] s = final := by
    change step (step^[7] s) = final
    rw [hFirst]
    exact hSecond
  dsimp only
  rw [hRun]
  have hView := expanderSeedPhase_activeView raw.machine 0 coefficient rfl hLive hCoefficient hZero hMetadata
  refine ⟨rfl, hActive, by simp [final, seeded, raw, Nat.add_assoc], hLog, hFlag,
    hValue, hClear, hNat, hReal, hFrame, hView, ?_⟩
  intro i hi
  have alive := arithmeticRun_live_prefix expanderSeedPhaseCode raw.machine 7 hActive i (by omega)
  have atI := embedCoreBlock_liveRun before expanderSeedPhaseCode after n m 0 T eps G true S tape raw i hDone alive
  rw [hShift] at atI
  change before.length ≤ (step^[i] s).machine.pc
  rw [atI]
  exact Nat.le_add_right _ _

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

set_option maxHeartbeats 800000

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem storeLogArena_full (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 42 ≤ j → t.nr j = s.nr j) := by
  let f := arithmeticStep storeLogArenaCode
  let ticks := 4*s.nr 2+6
  let front : List ArithmeticInstruction := [.natConst 0 1]
  let tail := logPointerSetup ++ contextAddressCode.map (relocateBranch 16) ++
    [.natSub 38 4 1] ++ resetStoreLogCode
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 0 1}
  have first : f s = shiftPC 1 u := by
    simp [f,storeLogArenaCode,u,shiftPC,arithmeticStep,hp,hl]
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  obtain ⟨pos,live,addr,nat,real,_,rr⟩ := contextAddressCode_correct [] u rfl hl
  simp only [List.append_nil,show u.nr 2 = s.nr 2 by simp [u]] at pos live addr nat real rr
  change v.pc = 9 at pos
  change v.halted = false at live
  have regs (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 7 ≤ j) : v.nr j = s.nr j := by
    have h0 : j ≠ 0 := by omega
    simpa [u,h0] using (contextAddressCode_registers u ticks j (by omega)).1
  have physical : v.nr 4 = 2^s.nr 2+s.nr 1 := by
    change v.nr 4 = _ at addr
    rw [addr]
    simp [u,contextAddress]
  have calcStride := relocateBranch_liveRun front contextAddressCode tail u ticks live
  change f^[ticks] (shiftPC 1 u) = shiftPC 1 v at calcStride
  let w : ArithmeticState := {v with
    pc := 0
    nr := Function.update (Function.update v.nr 41 (8*2^s.nr 2)) 0 (s.nr 56+5)}
  have setup : f^[6] (shiftPC 1 v) = shiftPC 16 w := by
    have stride : v.nr 4 - v.nr 1 = 2^s.nr 2 := by rw [physical,regs 1 (by simp),Nat.add_sub_cancel]
    have g0 : storeLogArenaCode[10]? = some (.natSub 41 4 1) := rfl
    have g1 : storeLogArenaCode[11]? = some (.natAdd 41 41 41) := rfl
    have g2 : storeLogArenaCode[12]? = some (.natAdd 41 41 41) := rfl
    have g3 : storeLogArenaCode[13]? = some (.natAdd 41 41 41) := rfl
    have g4 : storeLogArenaCode[14]? = some (.natConst 0 5) := rfl
    have g5 : storeLogArenaCode[15]? = some (.natAdd 0 56 0) := rfl
    simp [f,w,shiftPC,arithmeticStep,Function.iterate_succ_apply',
      pos,live,stride,regs 56 (by omega),g0,g1,g2,g3,g4,g5]
    funext j
    by_cases h0 : j = 0 <;> by_cases h41 : j = 41 <;> simp [h0,h41] <;> ring
  let before := front ++ contextAddressCode.map (relocateBranch 1) ++ logPointerSetup
  let after : List ArithmeticInstruction := [.natSub 38 4 1] ++ resetStoreLogCode
  let z := (arithmeticStep contextAddressCode)^[ticks] w
  have wb : w.nr 2 = s.nr 2 := by simp [w,regs 2 (by simp)]
  obtain ⟨pz,lz,az,nz,rz,_,rrz⟩ := contextAddressCode_correct [] w rfl live
  simp only [List.append_nil,wb] at pz lz az nz rz rrz
  change z.pc = 9 at pz
  change z.halted = false at lz
  have stored (j : ℕ) (safe : j < 3 ∨ 7 ≤ j) : z.nr j = w.nr j := by
    simpa only [wb] using (contextAddressCode_registers w (4*w.nr 2+6) j safe).1
  have value : z.nr 4-z.nr 1 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 := by
    have h : z.nr 4 = contextAddress (s.nr 2) (w.nr 1) (w.nr 0) := az
    rw [h,stored 1 (by omega)]
    simp [ledgerLogAddress,w,contextAddress]
  have calcPointer := relocateBranch_liveRun before contextAddressCode after w ticks lz
  change f^[ticks] (shiftPC 16 w) = shiftPC 16 z at calcPointer
  let destination := ledgerLogAddress (s.nr 2) (s.nr 56) 0
  have finish : f^[3] (shiftPC 16 z) = {z with
      pc := 28
      nr := Function.update (Function.update (Function.update z.nr 38 destination) 8 0) 40 destination} := by
    have g0 : storeLogArenaCode[25]? = some (.natSub 38 4 1) := rfl
    have g1 : storeLogArenaCode[26]? = some (.natConst 8 0) := rfl
    have g2 : storeLogArenaCode[27]? = some (.natAdd 40 38 8) := rfl
    simp [f,arithmeticStep,shiftPC,pz,lz,Function.iterate_succ_apply',value,destination,g0,g1,g2]
  change let t := f^[2*ticks+10] s; _
  dsimp only
  rw [show 2*ticks+10 = 3+(ticks+(6+(ticks+1))) by omega,
    Function.iterate_add_apply f 3 (ticks+(6+(ticks+1))),
    Function.iterate_add_apply f ticks (6+(ticks+1)),Function.iterate_add_apply f 6 (ticks+1),
    Function.iterate_add_apply f ticks 1,Function.iterate_one,first,calcStride,setup,calcPointer,finish]
  refine ⟨rfl,lz,?_,?_,?_,by simp [destination],by simp,?_,nz.trans nat,rz.trans real,rrz.trans rr,?_⟩
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · intro j hj
    simp only [Function.update_of_ne (by omega : j ≠ 38),Function.update_of_ne (by omega : j ≠ 8),
      Function.update_of_ne (by omega : j ≠ 40),stored j (by omega)]
    simp [w,Function.update_of_ne (by omega : j ≠ 41),Function.update_of_ne (by omega : j ≠ 0),regs j (by omega)]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLog_nrFrame (s : ArithmeticState) (ticks j : ℕ)
    (low : 17 ≤ j) (high : j ≤ 24) :
    ((arithmeticStep storeLogArenaCode)^[ticks] s).nr j = s.nr j := by
  induction ticks with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      let t := (arithmeticStep storeLogArenaCode)^[k] s
      change (arithmeticStep storeLogArenaCode t).nr j = s.nr j
      by_cases bound : t.pc < 28
      · generalize h : t.pc = cursor at bound
        cases halted : t.halted <;> interval_cases cursor <;>
          simp [storeLogArenaCode, logPointerSetup, resetStoreLogCode, contextAddressCode,
            arithmeticStep, relocateBranch, h, halted, Function.update_apply, show j ≠ 0 by omega,
            show j ≠ 3 by omega, show j ≠ 4 by omega, show j ≠ 5 by omega, show j ≠ 6 by omega,
            show j ≠ 8 by omega, show j ≠ 38 by omega, show j ≠ 40 by omega,
            show j ≠ 41 by omega] <;> exact ih
      · have fetched : storeLogArenaCode[t.pc]? = none := List.getElem?_eq_none (by
          rw [storeLogArenaCode_length]; omega)
        cases halted : t.halted <;> simpa [arithmeticStep, fetched, halted] using ih

/-- The fresh context needs its own empty log before its first draw.
Reinitializing the physical log preserves both memory banks and the
child's virtual registers. -/
theorem expanderCoordinator_restartLogRouted (D q K n m T slots : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : let base := (expanderCoordinatorAddresses D q K).restart + 77
      s.machine.pc = base + (restoreChildRegistersCode base expanderRestartRegisters).length)
    (hLive : s.machine.halted = false) (hDone : s.done = false) (hSlot : 0 < s.machine.nr 1) :
    let P := expanderCoordinatorProgram D q K
    let base := (expanderCoordinatorAddresses D q K).restart + 77
    let ticks := 2 * (4 * s.machine.nr 2 + 6) + 10
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧
      t.machine.pc = base + (restoreChildRegistersCode base expanderRestartRegisters).length + 28 ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      (∀ j ≥ 42, t.machine.nr j = s.machine.nr j) ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
      (∀ pc, activeChildState t.machine pc = activeChildState s.machine pc) ∧
      (∀ j, 17 ≤ j → j ≤ 24 → t.machine.nr j = s.machine.nr j) ∧
      (∀ i < ticks, base ≤ ((routed^[i]) (s,tapes)).1.machine.pc) := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let base := A.restart + 77
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  let ticks := 2 * (4 * s.machine.nr 2 + 6) + 10
  obtain ⟨pre, len, code⟩ := expanderCoordinator_seedLayout D q K
  change pre.length = base + (restoreChildRegistersCode base expanderRestartRegisters).length at len
  let tail := expanderRestoreCoefficient.map OnlineInstruction.core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild A.exactChild A.sampledChild]
  have mount : P = embedCoreBlock pre storeLogArenaCode tail := by
    change expanderCoordinatorProgram D q K = _
    rw [code]
    unfold embedCoreBlock
    rw [len]
    simp only [tail, expanderRestartSeedTail, expanderCoreAt, List.append_assoc] <;> rfl
  let raw := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep storeLogArenaCode)^[ticks] raw.machine
  obtain ⟨pc, active, slot, bits, floor, logBase, cursor, stride, nat, real, reals, regs⟩ :=
    storeLogArena_full raw.machine rfl hLive
  have hShift : {raw with machine := shiftPC pre.length raw.machine} = s := by
    change s.machine.pc = base + (restoreChildRegistersCode base expanderRestartRegisters).length at hPC
    simp only [raw, shiftPC, Nat.add_zero, len, ← hPC]
  have mounted := embedCoreBlock_liveRun pre storeLogArenaCode tail
    n m 0 T eps G true S tape raw ticks hDone active
  rw [← mount, hShift] at mounted
  have count : ((onlineStep P n m 0 T eps G true S tape)^[ticks] s).history.2.2.length =
      s.history.2.2.length := by rw [mounted]
  have route := expander_routed_no_draw slots P n m T eps G S s tapes ticks count
  dsimp only at route ⊢
  rw [route, mounted]
  have hAt : pre.length + u.pc = base + (restoreChildRegistersCode base expanderRestartRegisters).length + 28 := by
    rw [len, show u.pc = 28 from pc]
  have empty : u.nr 40 = ledgerLogAddress (u.nr 2) (u.nr 56) 0 := by
    rw [cursor, logBase, bits, floor]
  have configured : ChildLogConfigured (shiftPC pre.length u) :=
    ⟨slot.symm ▸ hSlot, bits.symm ▸ stride, ⟨0, empty⟩⟩
  refine ⟨rfl, hAt, active, rfl, configured, empty, slot, bits, regs, nat, real, reals, ?_, ?_, ?_⟩
  · intro childPC
    exact expanderActiveChildState_frame childPC slot bits floor (active.trans hLive.symm)
      (fun j hi => ⟨regs j (by omega), congrFun reals j⟩)
      (fun i _ => ⟨congrFun nat i, congrFun real i⟩)
  · intro j lo hi
    exact expanderLog_nrFrame raw.machine ticks j lo hi
  · intro i hi
    have range := expanderRouted_core_lower pre tail storeLogArenaCode n m T ticks eps G S raw tapes hDone active
    rw [← mount, hShift, len] at range
    exact (Nat.le_add_right base _).trans (range i hi.le)

theorem expanderCoordinator_restartSeedRouted (D q K n m T slots : ℕ) (eps coefficient : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : let base := (expanderCoordinatorAddresses D q K).restart + 77
      s.machine.pc = base + (restoreChildRegistersCode base expanderRestartRegisters).length + 28)
    (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hCoefficient : s.machine.rm (s.machine.nr 57) = coefficient)
    (hMetadata : s.machine.nr 57 < s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[10]) (s, tapes)).1
    ((routed^[10]) (s, tapes)).2 = tapes ∧
      t.machine.pc = (if s.machine.nr 61 ≤ s.machine.nr 62 then A.exactChild else A.sampledChild) ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + 10} ∧
      t.machine.nr 35 = s.machine.nr 40 ∧ t.machine.nr 63 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j ≠ 8 → j ≠ 35 → j ≠ 63 → t.machine.nr j = s.machine.nr j) ∧
      activeChildState t.machine 0 = {activeChildState s.machine 0 with
        rr := Function.update (Function.update (activeChildState s.machine 0).rr 2001 0) 2000 coefficient} ∧
      (∀ i < 10, A.restart + 77 ≤ ((routed^[i]) (s,tapes)).1.machine.pc) := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let base := A.restart + 77
  let setup := base + (restoreChildRegistersCode base expanderRestartRegisters).length
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  let step := onlineStep P n m 0 T eps G true S tape
  obtain ⟨front, len, code⟩ := expanderCoordinator_seedLayout D q K
  change front.length = setup at len
  let pre := embedCoreBlock front storeLogArenaCode []
  let choose := [expanderSelectChild A.exactChild A.sampledChild]
  let tail := expanderSeedPhaseCode.map OnlineInstruction.core ++ choose
  have preLen : pre.length = setup + 28 := by
    simp only [pre, embedCoreBlock, List.length_append, List.length_map, List.length_nil,
      Nat.add_zero, len, storeLogArenaCode_length]
  have layout : P = embedCoreBlock pre expanderRestoreCoefficient tail := by
    change expanderCoordinatorProgram D q K = _
    rw [code]
    simp only [expanderRestartSeedTail, pre, tail, choose, expanderCoreAt, embedCoreBlock,
      expanderRestoreCoefficient, List.map_cons, List.map_nil, relocateBranch, len,
      List.append_nil, List.append_assoc] <;> rfl
  let raw := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep expanderRestoreCoefficient)^[2] raw.machine
  let regs := Function.update (Function.update s.machine.rr 62 coefficient) 63 0
  have reload : u = {raw.machine with pc := 2, rr := regs} := by
    simp [u, raw, expanderRestoreCoefficient, arithmeticStep, Function.iterate_succ_apply',
      hLive, hCoefficient, regs]
  have uLive : u.halted = false := by rw [reload]; exact hLive
  have hShift : {raw with machine := shiftPC pre.length raw.machine} = s := by
    change s.machine.pc = setup + 28 at hPC
    simp only [raw, shiftPC, Nat.add_zero, preLen, ← hPC]
  have uRun := embedCoreBlock_liveRun pre expanderRestoreCoefficient tail n m 0 T eps G true S tape raw 2 hDone uLive
  rw [← layout, hShift] at uRun
  let loaded := step^[2] s
  have loadedEq : loaded = {s with
      machine := {s.machine with pc := pre.length + 2, rr := regs}
      work := s.work + 2} := by
    change (onlineStep P n m 0 T eps G true S tape)^[2] s = _
    rw [uRun]
    change {raw with machine := shiftPC pre.length u, work := raw.work + 2} = _
    rw [reload] <;> rfl
  let seedPre := pre ++ expanderRestoreCoefficient.map OnlineInstruction.core
  have seedLen : seedPre.length = pre.length + 2 := by
    simp [seedPre, expanderRestoreCoefficient]
  have seedLayout : P = embedCoreBlock seedPre expanderSeedPhaseCode choose := by
    rw [layout]
    simp only [seedPre, tail, embedCoreBlock, expanderRestoreCoefficient, expanderSeedPhaseCode,
      List.map_cons, List.map_nil, relocateBranch, List.cons_append, List.nil_append, List.append_assoc]
  have loadedPC : loaded.machine.pc = seedPre.length := by rw [loadedEq, seedLen]
  have loadedLive : loaded.machine.halted = false := by rw [loadedEq]; exact hLive
  have loadedDone : loaded.done = false := by rw [loadedEq]; exact hDone
  have loadedCoeff : loaded.machine.rr 62 = coefficient := by
    rw [loadedEq]
    simp [regs, Function.update_apply]
  have loadedZero : loaded.machine.rr 63 = 0 := by rw [loadedEq]; simp [regs]
  have loadedMeta : loaded.machine.nr 57 < loaded.machine.nr 56 := by rw [loadedEq]; exact hMetadata
  have seed := expanderSeedEntry_online seedPre [] A.exactChild A.sampledChild n m T eps coefficient
    G S tape loaded loadedPC loadedLive loadedDone loadedCoeff loadedZero loadedMeta
  have chosenLayout : P = embedCoreBlock seedPre expanderSeedPhaseCode
      ([expanderSelectChild A.exactChild A.sampledChild] ++ []) := seedLayout
  dsimp only at seed
  rw [← chosenLayout] at seed
  let t := step^[8] loaded
  obtain ⟨pc, live, state, cursor, flag, _, _, nat, real, nr, child, seedRange⟩ := seed
  have run : step^[10] s = t := Function.iterate_add_apply step 8 2 s
  have work : t = {s with machine := t.machine, work := s.work + 10} := by
    have stepState : t = {loaded with machine := t.machine, work := loaded.work + 8} := state
    have moved := congrArg (fun z : InteractionState =>
      {z with machine := t.machine, work := z.work + 8}) loadedEq
    exact stepState.trans moved
  have count : (step^[10] s).history.2.2.length = s.history.2.2.length := by rw [run, work]
  have route := expander_routed_no_draw slots P n m T eps G S s tapes 10 count
  dsimp only at route ⊢
  rw [route, run]
  have current : activeChildState loaded.machine 0 = activeChildState s.machine 0 := by
    rw [loadedEq]
    apply expanderActiveChildState_frame (s := s.machine)
      (t := {s.machine with pc := pre.length + 2, rr := regs}) 0 rfl rfl rfl rfl _
      (fun _ _ => ⟨rfl, rfl⟩)
    intro j high
    exact ⟨rfl, by simp [regs, Function.update_of_ne (show j ≠ 62 by omega),
      Function.update_of_ne (show j ≠ 63 by omega)]⟩
  refine ⟨rfl, ?_, live, work, ?_, flag, ?_, ?_, ?_, ?_, ?_⟩
  · exact pc.trans (by rw [loadedEq])
  · exact cursor.trans (by rw [loadedEq])
  · exact nat.trans (by rw [loadedEq])
  · rw [real, loadedEq]
    exact Function.update_eq_self_iff.mpr hCoefficient.symm
  · intro j h8 h35 h63
    exact (nr j h8 h35 h63).trans (by rw [loadedEq])
  · exact child.trans (by rw [current])
  · intro i hi
    have lo := schedulerDrawCount_mono P n m 0 T eps G true S tape s (Nat.zero_le i)
    have up := schedulerDrawCount_mono P n m 0 T eps G true S tape s hi.le
    change (step^[i] s).history.2.2.length ≤ (step^[10] s).history.2.2.length at up
    change s.history.2.2.length ≤ (step^[i] s).history.2.2.length at lo
    have read : (step^[i] s).history.2.2.length = s.history.2.2.length := by rw [count] at up; omega
    rw [expander_routed_no_draw slots P n m T eps G S s tapes i read]
    change base ≤ (step^[i] s).machine.pc
    have firstBase : base ≤ pre.length := by rw [preLen]; dsimp [setup]; omega
    by_cases reload : i < 2
    · have running := arithmeticRun_live_prefix expanderRestoreCoefficient raw.machine 2 uLive i reload.le
      have atI := embedCoreBlock_liveRun pre expanderRestoreCoefficient tail n m 0 T eps G true S tape raw i hDone running
      rw [← layout, hShift] at atI
      change (step^[i] s) = _ at atI
      rw [atI]
      exact firstBase.trans (Nat.le_add_right _ _)
    · rw [show i = (i-2)+2 by omega, Function.iterate_add_apply]
      exact (firstBase.trans (by rw [seedLen]; omega)).trans (seedRange _ (by omega))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

attribute [local irreducible] expanderRestartRegisters

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
/-- Rotate into the fresh slot after commit. The premises are facts
about that one slot and the commit's protected register fields. -/
theorem expanderLoop_seedReplacement (x : ExpanderLoopInput) (tapes : x.Tapes)
    (start : ℕ) (birth : Graph) (coefficient : ℝ)
    (hPC : (x.run tapes start).1.machine.pc = x.addresses.restart + 60)
    (hDone : (x.run tapes start).1.done = false) (hLive : (x.run tapes start).1.machine.halted = false)
    (hCount : (x.run tapes start).1.machine.nr 60 = birth.length)
    (hLabels : (x.run tapes start).1.machine.nr 62 = x.n)
    (hMetadata : (x.run tapes start).1.machine.nr 57 < (x.run tapes start).1.machine.nr 56)
    (hCoeffRegion : 3 * birth.length < (x.run tapes start).1.machine.nr 57)
    (hCoefficient : (x.run tapes start).1.machine.rm ((x.run tapes start).1.machine.nr 57) = coefficient)
    (hFresh :
      let s := (x.step^[5 * (3 * birth.length + 1) + 13]) (x.run tapes start)
      RegistersSupported expanderRestartRegisters (activeChildState s.1.machine 0) ∧
      contextBankView s.1.machine.nm (s.1.machine.nr 56) (s.1.machine.nr 2) (s.1.machine.nr 1) = (fun _ => 0) ∧
      contextBankView s.1.machine.rm (s.1.machine.nr 56) (s.1.machine.nr 2) (s.1.machine.nr 1) = (fun _ => 0)) :
    ∃ finish, start < finish ∧
      let t := x.run tapes finish
      t.2 = (x.run tapes start).2 ∧
      t.1.machine.pc = (if birth.length ≤ x.n then x.addresses.exactChild else x.addresses.sampledChild) ∧
      t.1.done = false ∧ t.1.machine.halted = false ∧
      t.1.G = (x.run tapes start).1.G ∧ t.1.outputs = (x.run tapes start).1.outputs ∧
      t.1.machine.nr 1 = (x.run tapes start).1.machine.nr 1 + 1 ∧
      t.1.machine.nr 61 = birth.length ∧ t.1.machine.nr 63 = 0 ∧
      (∀ i ≤ 3 * birth.length, t.1.machine.nm i = 0 ∧ t.1.machine.rm i = 0) ∧
      ChildLogConfigured t.1.machine ∧
      t.1.machine.nr 40 = ledgerLogAddress (t.1.machine.nr 2) (t.1.machine.nr 56) 0 ∧
      activeChildState t.1.machine 0 = {({} : ArithmeticState) with
        rr := Function.update (fun _ => 0) 2000 coefficient} ∧
      let ticks := (5*(3*birth.length+1)+13) +
        expanderRestartRegisters.length*(4*(x.run tapes start).1.machine.nr 2+11) +
        (2*(4*(x.run tapes start).1.machine.nr 2+6)+10) + 10
      finish = start+ticks ∧ t.1.work = (x.run tapes start).1.work+ticks ∧
      t.1.history = (x.run tapes start).1.history ∧
      (∀ j, j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ j = 56 ∨ j = 57 ∨ j = 60 ∨ j = 62 →
        t.1.machine.nr j = (x.run tapes start).1.machine.nr j) ∧
      (∀ i > 3*birth.length, t.1.machine.nm i = (x.run tapes start).1.machine.nm i ∧
        t.1.machine.rm i = (x.run tapes start).1.machine.rm i) ∧
      (∀ i < ticks, x.addresses.restart+60 ≤ (x.run tapes (start+i)).1.machine.pc) := by
  let initial := x.run tapes start
  let rotateTicks := 5 * (3 * birth.length + 1) + 13
  let rotated := x.step^[rotateTicks] initial
  have rotate := expanderCoordinator_restartRotateRouted x.D x.q x.strength x.n x.m x.T x.slots
    x.eps x.graph x.strategy initial.1 initial.2 hPC hDone hLive
  dsimp only at rotate
  rw [hCount] at rotate
  obtain ⟨rotateTape, rotatePC, rotateLive, rotateState, rotateSlot, rotateBirth, rotateNat, rotateReal,
    rotateRegs, _, rotateRange⟩ := rotate
  change rotated.1 = {initial.1 with machine := rotated.1.machine, work := initial.1.work+rotateTicks} at rotateState
  change ∀ i, rotated.1.machine.nm i = if i < 3*birth.length+1 then 0 else initial.1.machine.nm i at rotateNat
  change ∀ i, rotated.1.machine.rm i = if i < 3*birth.length+1 then 0 else initial.1.machine.rm i at rotateReal
  have rotateDone : rotated.1.done = false := (congrArg InteractionState.done rotateState).trans hDone
  have ⟨supported, natFresh, realFresh⟩ := hFresh
  let restoreTicks := expanderRestartRegisters.length * (4 * rotated.1.machine.nr 2 + 11)
  let restored := x.step^[restoreTicks] rotated
  obtain ⟨restoreTape, restorePC, restoreLive, restoreState, restoreView, restoreNat, restoreReal, restoreRegs,
    _, restoreRange⟩ :=
    expanderCoordinator_restartRestoreRouted x.D x.q x.strength x.n x.m x.T x.slots x.eps x.graph
      x.strategy rotated.1 rotated.2 rotatePC rotateLive rotateDone supported natFresh realFresh
  change restored.1 = {rotated.1 with machine := restored.1.machine, work := rotated.1.work+restoreTicks} at restoreState
  change activeChildState restored.1.machine 0 = ({} : ArithmeticState) at restoreView
  change restored.1.machine.nm = rotated.1.machine.nm at restoreNat
  have restoreDone : restored.1.done = false := (congrArg InteractionState.done restoreState).trans rotateDone
  have logPC : restored.1.machine.pc = x.addresses.restart + 77 +
      (restoreChildRegistersCode (x.addresses.restart + 77) expanderRestartRegisters).length := by
    have length (base : ℕ) (regs : List (Bool × ℕ)) :
        (restoreChildRegistersCode base regs).length = 14 * regs.length := by
      induction regs generalizing base with
      | nil => simp [restoreChildRegistersCode]
      | cons r rs ih =>
        rcases r with ⟨bank, index⟩
        have one : (registerLoadCode bank index).length = 14 := by cases bank <;> rfl
        simp only [restoreChildRegistersCode, List.length_append, List.length_map, one, ih, List.length_cons]
        omega
    have pc' : restored.1.machine.pc = x.addresses.restart + 77 + 14 * expanderRestartRegisters.length := restorePC
    exact pc'.trans (congrArg ((x.addresses.restart + 77) + ·) (length _ _).symm)
  have restoreSlot : restored.1.machine.nr 1 = initial.1.machine.nr 1 + 1 :=
    (restoreRegs 1 (by decide)).trans rotateSlot
  let logTicks := 2 * (4 * restored.1.machine.nr 2 + 6) + 10
  let logged := x.step^[logTicks] restored
  obtain ⟨logTape, logEnd, logLive, logState, config, zeroLog, logSlot, logBits, logRegisters, logNat,
    logReal, _, logView, logInput, logRange⟩ :=
    expanderCoordinator_restartLogRouted x.D x.q x.strength x.n x.m x.T x.slots x.eps x.graph x.strategy
      restored.1 restored.2 logPC restoreLive restoreDone (by rw [restoreSlot]; exact Nat.succ_pos _)
  change logged.1 = {restored.1 with machine := logged.1.machine, work := restored.1.work+logTicks} at logState
  change ∀ pc, activeChildState logged.1.machine pc = activeChildState restored.1.machine pc at logView
  change logged.1.machine.nm = restored.1.machine.nm at logNat
  change logged.1.machine.rm = restored.1.machine.rm at logReal
  change restored.1.machine.rm = rotated.1.machine.rm at restoreReal
  have logDone : logged.1.done = false := (congrArg InteractionState.done logState).trans restoreDone
  have reserved (j : ℕ) (h : j = 57 ∨ j = 56 ∨ j = 62) :
      logged.1.machine.nr j = initial.1.machine.nr j :=
    (logRegisters j (by omega)).trans ((restoreRegs j (by omega)).trans (rotateRegs j (by simp; omega)))
  have coefficientAtLog : logged.1.machine.rm (logged.1.machine.nr 57) = coefficient := by
    have region : 3 * birth.length < initial.1.machine.nr 57 := hCoeffRegion
    have outside : ¬ initial.1.machine.nr 57 < 3 * birth.length + 1 :=
      Nat.not_lt.mpr (Nat.succ_le_of_lt region)
    rw [reserved 57 (by decide), logReal, restoreReal, rotateReal, if_neg outside]
    exact hCoefficient
  have logBirth : logged.1.machine.nr 61 = birth.length :=
    (logRegisters 61 (by decide)).trans ((restoreRegs 61 (by decide)).trans rotateBirth)
  let seeded := x.step^[10] logged
  obtain ⟨seedTape, seedPC, seedLive, seedState, _, flag, seedNat, seedReal, seedRegs, seedView, seedRange⟩ :=
    expanderCoordinator_restartSeedRouted x.D x.q x.strength x.n x.m x.T x.slots x.eps coefficient
      x.graph x.strategy logged.1 logged.2 logEnd logLive logDone coefficientAtLog
      (by rw [reserved 57 (by decide), reserved 56 (by decide)]; exact hMetadata)
  change seeded.1 = {logged.1 with machine := seeded.1.machine, work := logged.1.work+10} at seedState
  change seeded.1.machine.nm = logged.1.machine.nm at seedNat
  change seeded.1.machine.rm = logged.1.machine.rm at seedReal
  change ∀ j, j ≠ 8 → j ≠ 35 → j ≠ 63 → seeded.1.machine.nr j = logged.1.machine.nr j at seedRegs
  change activeChildState seeded.1.machine 0 = {activeChildState logged.1.machine 0 with
    rr := Function.update (Function.update (activeChildState logged.1.machine 0).rr 2001 0) 2000 coefficient} at seedView
  let finish := start + rotateTicks + restoreTicks + logTicks + 10
  have joined : x.run tapes finish = seeded := by
    dsimp only [finish, seeded, logged, restored, rotated, initial]
    rw [x.run_add, x.run_add, x.run_add, x.run_add]
  have rBits : rotated.1.machine.nr 2 = initial.1.machine.nr 2 := rotateRegs 2 (by simp)
  have vBits : restored.1.machine.nr 2 = initial.1.machine.nr 2 :=
    (restoreRegs 2 (by decide)).trans rBits
  have keep (j : ℕ) (hj : j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ j = 56 ∨ j = 57 ∨ j = 60 ∨ j = 62) :
      seeded.1.machine.nr j = initial.1.machine.nr j := by
    have oldLog (j : ℕ) (hj : j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ j = 56 ∨ j = 57 ∨ j = 60 ∨ j = 62) :
        logged.1.machine.nr j = restored.1.machine.nr j := by
      rcases hj with h | hs | h
      · exact h ▸ logBits
      · exact logInput j hs.1 hs.2
      · exact logRegisters j (by omega)
    exact (seedRegs j (by omega) (by omega) (by omega)).trans
      ((oldLog j hj).trans ((restoreRegs j (by omega)).trans (rotateRegs j (by simp; omega))))
  refine ⟨finish, by dsimp [finish]; omega, ?_⟩
  dsimp only
  rw [joined]
  refine ⟨seedTape.trans (logTape.trans (restoreTape.trans rotateTape)), ?_,
    (congrArg InteractionState.done seedState).trans logDone, seedLive, ?_, ?_,
    (seedRegs 1 (by decide) (by decide) (by decide)).trans (logSlot.trans restoreSlot),
    (seedRegs 61 (by decide) (by decide) (by decide)).trans logBirth, flag, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, keep, ?_, ?_⟩
  · rwa [logBirth, reserved 62 (by decide), hLabels] at seedPC
  · have a := congrArg InteractionState.G seedState
    have b := congrArg InteractionState.G logState
    have c := congrArg InteractionState.G restoreState
    have d := congrArg InteractionState.G rotateState
    exact a.trans (b.trans (c.trans d))
  · have a := congrArg InteractionState.outputs seedState
    have b := congrArg InteractionState.outputs logState
    have c := congrArg InteractionState.outputs restoreState
    have d := congrArg InteractionState.outputs rotateState
    exact a.trans (b.trans (c.trans d))
  · intro i hi
    have h : i < 3 * birth.length + 1 := by omega
    exact ⟨(congrFun seedNat i).trans ((congrFun logNat i).trans
      ((congrFun restoreNat i).trans (by simpa only [if_pos h] using rotateNat i))),
      (congrFun seedReal i).trans ((congrFun logReal i).trans
        ((congrFun restoreReal i).trans (by simpa only [if_pos h] using rotateReal i)))⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [seedRegs 1 (by decide) (by decide) (by decide)]
      exact config.active
    · rw [seedRegs 41 (by decide) (by decide) (by decide), seedRegs 2 (by decide) (by decide) (by decide)]
      exact config.stride
    · rw [seedRegs 40 (by decide) (by decide) (by decide), seedRegs 2 (by decide) (by decide) (by decide),
        seedRegs 56 (by decide) (by decide) (by decide)]
      exact config.cursor
  · rw [seedRegs 40 (by decide) (by decide) (by decide), seedRegs 2 (by decide) (by decide) (by decide),
      seedRegs 56 (by decide) (by decide) (by decide)]
    exact zeroLog
  · rw [seedView, logView 0, restoreView]
    have unset : Function.update (fun _ : ℕ => (0 : ℝ)) 2001 0 = fun _ => 0 := by
      funext i
      simp [Function.update_apply]
    simp only [unset]
  · change finish = start + (rotateTicks + expanderRestartRegisters.length*(4*initial.1.machine.nr 2+11) +
      (2*(4*initial.1.machine.nr 2+6)+10) + 10)
    dsimp only [finish, restoreTicks, logTicks]
    rw [rBits, vBits]
    omega
  · change seeded.1.work = initial.1.work + (rotateTicks + expanderRestartRegisters.length*(4*initial.1.machine.nr 2+11) +
      (2*(4*initial.1.machine.nr 2+6)+10) + 10)
    rw [seedState, logState, restoreState, rotateState]
    dsimp only [restoreTicks, logTicks]
    rw [rBits, vBits]
    omega
  · change seeded.1.history = initial.1.history
    rw [seedState, logState, restoreState, rotateState]
  · intro i hi
    have h : ¬ i < 3*birth.length+1 := by omega
    rw [seedNat, seedReal, logNat, logReal, restoreNat, restoreReal, rotateNat, rotateReal]
    simp only [if_neg h, initial, and_self]
  · intro i hi
    have reached : i < rotateTicks + restoreTicks + logTicks + 10 := by
      simpa only [restoreTicks, logTicks, rBits, vBits] using hi
    by_cases rotate : i < rotateTicks
    · rw [x.run_add tapes start i]
      exact rotateRange i rotate
    by_cases restore : i < rotateTicks + restoreTicks
    · rw [show start+i = start+rotateTicks+(i-rotateTicks) by omega, x.run_add, x.run_add]
      exact (by omega : x.addresses.restart+60 ≤ x.addresses.restart+77).trans (restoreRange _ (by omega))
    by_cases preparing : i < rotateTicks+restoreTicks+logTicks
    · rw [show start+i = start+rotateTicks+restoreTicks+(i-(rotateTicks+restoreTicks)) by omega,
        x.run_add, x.run_add, x.run_add]
      exact (by omega : x.addresses.restart+60 ≤ x.addresses.restart+77).trans (logRange _ (by omega))
    · rw [show start+i = start+rotateTicks+restoreTicks+logTicks+
          (i-(rotateTicks+restoreTicks+logTicks)) by omega, x.run_add, x.run_add, x.run_add, x.run_add]
      exact (by omega : x.addresses.restart+60 ≤ x.addresses.restart+77).trans (seedRange _ (by omega))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- The fixed restart setup changes the active bank and clears the
buffer below the input arrays. Its loaded input and the coefficient
are available at the new entry. -/
structure ExpanderInstalledLayout {x : ExpanderLoopInput} (s t : InteractionState)
    (birth : Graph) (ticks : ℕ) : Prop where
  entry : t.machine.pc = if birth.length ≤ x.n then x.addresses.exactChild else x.addresses.sampledChild
  openState : t.done = false
  live : t.machine.halted = false
  graph : t.G = s.G
  publishedPrefix : t.outputs = s.outputs
  work : t.work = s.work + ticks
  slot : t.machine.nr 1 = s.machine.nr 1 + 1
  controls : ∀ j, j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ j = 56 ∨ j = 57 ∨ j = 60 ∨ j = 62 → t.machine.nr j = s.machine.nr j
  capacity : t.machine.nr 61 = birth.length
  flag : t.machine.nr 63 = 0
  zeros : ∀ i ≤ 3*birth.length, t.machine.nm i = 0 ∧ t.machine.rm i = 0
  log : ChildLogConfigured t.machine
  zeroLog : t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0
  virtual : activeChildState t.machine 0 =
    {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 ((10000*x.childStrength : ℕ) : ℝ)}
  input : ChildInputArrays t.machine x.n birth.length x.eta birth ([], [])
  memory : ∀ i, 3*birth.length < i → i < s.machine.nr 56 →
    t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i
  history : t.history = s.history
  future : ∀ j : Fin (x.slots+1), t.machine.nr 1 < j.val →
    contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) j.val = (fun _ => 0) →
    contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) j.val = (fun _ => 0) →
    contextBankView t.machine.nm (t.machine.nr 56) (t.machine.nr 2) j.val = (fun _ => 0) ∧
    contextBankView t.machine.rm (t.machine.nr 56) (t.machine.nr 2) j.val = (fun _ => 0)

/-- Use the execution facts of the four checked restart blocks, then
transport the committed input through the memory clearing and setup. -/
theorem expanderLoop_installLayout {x : ExpanderLoopInput} {tapes : x.Tapes}
    {committed : ℕ} {birth : Graph}
    (layout : ExpanderCommittedLayout (x := x) (x.run tapes committed).1 birth)
    (fresh :
      let rot := (x.step^[5*(3*birth.length+1)+13]) (x.run tapes committed)
      RegistersSupported expanderRestartRegisters (activeChildState rot.1.machine 0) ∧
      contextBankView rot.1.machine.nm (rot.1.machine.nr 56) (rot.1.machine.nr 2) (rot.1.machine.nr 1) = (fun _ => 0) ∧
      contextBankView rot.1.machine.rm (rot.1.machine.nr 56) (rot.1.machine.nr 2) (rot.1.machine.nr 1) = (fun _ => 0)) :
    let ticks := (5*(3*birth.length+1)+13) + expanderRestartRegisters.length*(4*x.bits+11) +
      (2*(4*x.bits+6)+10) + 10
    let t := x.run tapes (committed+ticks)
    t.2 = (x.run tapes committed).2 ∧ ExpanderInstalledLayout (x := x) (x.run tapes committed).1 t.1 birth ticks ∧
      ∀ i < ticks, (x.run tapes (committed+i)).1.machine.pc ≠ x.addresses.sampledChild := by
  let s := x.run tapes committed
  let coefficient : ℝ := ((10000*x.childStrength : ℕ) : ℝ)
  let duration := (5*(3*birth.length+1)+13) + expanderRestartRegisters.length*(4*x.bits+11) +
    (2*(4*x.bits+6)+10) + 10
  obtain ⟨finish, time, tape, pc, opened, live, graph, outputs, slot, cap, flag, zeros, log, cursor,
    view, endpoint, work, history, controls, memory, lower⟩ :=
    expanderLoop_seedReplacement x tapes committed birth coefficient layout.ready layout.opened layout.live
      layout.count layout.labels layout.metaBelowFloor layout.metaRegion layout.coefficient fresh
  have atEnd : finish = committed+duration := by simpa only [duration, layout.bits] using endpoint
  rw [atEnd] at tape pc opened live graph outputs slot cap flag zeros log cursor view work history controls memory
  have arrays : ChildInputArrays (x.run tapes (committed+duration)).1.machine x.n birth.length x.eta birth ([], []) :=
    ChildInputArrays.preserveAbove layout.inputs layout.outside
      (fun j h => controls j (by omega)) memory
  have future (j : Fin (x.slots+1)) (high : (x.run tapes (committed+duration)).1.machine.nr 1 < j.val)
      (n : contextBankView s.1.machine.nm (s.1.machine.nr 56) (s.1.machine.nr 2) j.val = fun _ => 0)
      (r : contextBankView s.1.machine.rm (s.1.machine.nr 56) (s.1.machine.nr 2) j.val = fun _ => 0) :
      contextBankView (x.run tapes (committed+duration)).1.machine.nm
        ((x.run tapes (committed+duration)).1.machine.nr 56)
        ((x.run tapes (committed+duration)).1.machine.nr 2) j.val = (fun _ => 0) ∧
      contextBankView (x.run tapes (committed+duration)).1.machine.rm
        ((x.run tapes (committed+duration)).1.machine.nr 56)
        ((x.run tapes (committed+duration)).1.machine.nr 2) j.val = (fun _ => 0) := by
    obtain ⟨sameNat, sameReal⟩ := expanderLoop_bankOutside (3*birth.length) j.val
      (layout.metaRegion.trans layout.metaBelowFloor) (controls 56 (by decide)) (controls 2 (by decide)) memory
    exact ⟨sameNat.trans n, sameReal.trans r⟩
  dsimp only
  refine ⟨tape, ⟨pc, opened, live, graph, outputs, by simpa only [duration, layout.bits] using work, slot, controls,
    cap, flag, zeros, log, cursor, view, arrays, fun i hi _ => memory i hi, history, future⟩, ?_⟩
  intro i hi
  have order : x.addresses.sampledChild < x.addresses.restart+60 := by
    unfold ExpanderLoopInput.addresses expanderCoordinatorAddresses expanderCoordinatorAssembly
    simp only [schedulerChildEntry]
    omega
  exact ne_of_gt (order.trans_le (lower i (by simpa only [duration, layout.bits] using hi)))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPausedHistory (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (tape : BucketTape) (s : InteractionState)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) :
    (pausedYield P n m 0 T eta G true tape s).history = preYieldHistory s := by
  change (onlineStep P n m 0 T eta G true (fun _ => ([], [])) tape s).history = _
  rw [onlineStep_finalYield P n m 0 T eta G true (fun _ => ([], [])) tape s hDone hLive hYield
    (Or.inr (deliver_empty_message n m 0 true s.G))]

/-- The callback ordinal is the number of already completed child
output-and-update pairs plus the yield currently being processed. -/
theorem expanderPausedOrdinal (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (tape : BucketTape) (s : InteractionState)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield)
    (hPrefix : RecordedUpdatePrefix s.outputs.length s.history.1) :
    childYieldCount (pausedYield P n m 0 T eta G true tape s).history = s.outputs.length + 1 := by
  rw [expanderPausedHistory P n m T eta G tape s hDone hLive hYield]
  exact childYieldCount_preYieldHistory hPrefix

/-- A child activation ending before its next yield preserves the
natural transcript prefix, including the ordinal of every prior deletion. -/
theorem expanderChildTranscript_between (P : OnlineProgram) (n m T : ℕ) (eta : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState) (ticks : ℕ) :
    let step := onlineStep P n m 0 T eta G true S tape
    let t := step^[ticks] s
    t.outputs.length = s.outputs.length → RecordedUpdatePrefix s.outputs.length s.history.1 →
      RecordedUpdatePrefix t.outputs.length t.history.1 := by
  let step := onlineStep P n m 0 T eta G true S tape
  have counts : Monotone (fun k => ((step^[k]) s).outputs.length) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [Function.iterate_succ_apply']
    exact (onlineStep_outputs_prefix P n m 0 T eta G true S tape _).length_le
  dsimp only
  intro hCount hTranscript
  change ((step^[ticks]) s).outputs.length = _ at hCount
  rw [hCount]
  suffices h : ((step^[ticks]) s).history.1 = s.history.1 by rw [h]; exact hTranscript
  induction ticks with
  | zero => rfl
  | succ k ih =>
      let u := (step^[k]) s
      have same : u.outputs.length = s.outputs.length := by
        have leStart := counts (Nat.zero_le k)
        have leEnd := counts (Nat.le_succ k)
        change s.outputs.length ≤ u.outputs.length at leStart
        change u.outputs.length ≤ ((step^[k + 1]) s).outputs.length at leEnd
        exact le_antisymm (leEnd.trans hCount.le) leStart
      rw [Function.iterate_succ_apply']
      suffices h : (step u).history.1 = u.history.1 from h.trans (ih same)
      by_cases inactive : u.done = true ∨ u.machine.halted = true
      · simp [step, onlineStep, inactive]
      have hDone : u.done = false := Bool.eq_false_iff.mpr (not_or.mp inactive).1
      have hLive : u.machine.halted = false := Bool.eq_false_iff.mpr (not_or.mp inactive).2
      cases fetched : P[u.machine.pc]? with
      | none => simp [step, onlineStep, inactive, fetched]
      | some op =>
          by_cases yield : op = .yield
          · subst op
            have adds := onlineStep_yield_outputs P n m 0 T eta G true S tape u hDone hLive fetched
            change (step u).outputs = _ at adds
            rw [Function.iterate_succ_apply', adds, List.length_append, List.length_singleton] at hCount
            omega
          · exact (onlineStep_nonYield_fields P n m 0 T eta G true S tape u hDone hLive fetched yield).2.2.2.2

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopPhase.childVisible {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (opened : (p.child tapes).done = false) (live : (p.child tapes).machine.halted = false)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield) :
    ∀ i < (p.paused tapes).history.2.2.length, tapes p.slot i = replayTape (p.paused tapes).history i := by
  have pausedDraws : (p.paused tapes).history.2.2 = (p.child tapes).history.2.2 :=
    (pausedYield_visible_frame (P := p.program) (n := x.n) (m := p.birth.length) (b := 0)
      (T := p.birth.length) (ε := x.eta) (G := p.birth) (dec := true) (ω := tapes p.slot)
      opened live yielded).2.2.2.2
  cases mode : p.sampled
  · have draws := congrArg (fun s : InteractionState => s.history.2.2) (p.exactRun tapes mode p.childTick)
    exact expanderChildReplayTape exactStorageOnlineProgram x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.childTick (p.paused tapes).history
      (pausedDraws.trans draws)
  · have draws := congrArg (fun s : InteractionState => s.history.2.2) (p.sampledRun tapes mode p.childTick)
    exact expanderChildReplayTape (sampledRefreshProgram x.childStrength) x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.childTick (p.paused tapes).history
      (pausedDraws.trans draws)

theorem ExpanderLoopPhase.callback_count_one {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (tick : ℕ)
    (address : (x.run tapes tick).1.machine.pc = x.addresses.publication)
    (slot : schedulerActiveSlot x.slots (x.run tapes tick).1 = p.slot) :
    (p.trace tapes (tick + 1)).1.2 p.slot = (p.trace tapes tick).1.2 p.slot + 1 := by
  classical
  have h := expanderDeliveryTrace_count x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy
    tapes p.slot tick 1
  dsimp only at h
  let hit i := (x.run tapes (tick + i)).1.machine.pc = x.addresses.publication ∧
    schedulerActiveSlot x.slots (x.run tapes (tick + i)).1 = p.slot
  change (p.trace tapes (tick + 1)).1.2 p.slot = (p.trace tapes tick).1.2 p.slot +
    ((List.range 1).filter fun i => decide (hit i)).length at h
  have atZero : hit 0 := by dsimp only [hit]; rw [Nat.add_zero]; exact ⟨address, slot⟩
  simpa only [List.range_one, List.filter_cons, atZero, decide_true, if_true,
    List.filter_nil, List.length_singleton] using h

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPhaseRestartFailure_good {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (entry callback resume K : ℕ) (eps eta confidence : ℝ) (G birth : Graph) (S : Strategy)
    (slot : Fin (slots + 1)) (tapes : Fin (slots + 1) → BucketTape)
    (hBirth : expanderBirthData P n m T entry eps G S slot tapes =
      (true, initialNatInput n birth.length birth))
    (hValid : ValidGraph n birth) (hUnit : UnweightedInput birth)
    (hClean : tapes ∉ expanderPhaseRestartFailure P n m T entry callback resume K eps eta confidence G S slot) :
    let bits := capacityBits (max 2 m)
    let strength := K * bits ^ 2
    let bounds := sampledTransferBounds strength ((bits : ℝ) * confidence)
    let response := expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot
    Successful (sampledRefreshProgram strength) bounds n birth.length 0 birth.length eta birth true response
      (fun live output => opNorm (laplacian n output - laplacian n live) ≤ eta * initialMaxDegree n birth)
      (tapes slot) ∧
    (n < birth.length ∧ budgetSamplingRate strength birth.length eta (initialMaxDegree n birth) ≠ 1 →
      ExpanderSamplerScans (sampledRefreshProgram strength) n birth.length birth.length eta birth
        response (tapes slot)) := by
  let words := initialNatInput n birth.length birth
  let response := expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot
  have hLabels : words.headD 0 = n := rfl
  have hGraph : schedulerBirthGraph words = birth := by
    simp [words, schedulerBirthGraph, initialNatInput, unitEdgeWords_input birth hUnit]
  have hSuccess : expanderBirthRestartSuccess K m confidence eta words response (tapes slot) := by
    by_contra hFailure
    apply hClean
    change (expanderBirthData P n m T entry eps G S slot tapes).1 = true ∧
      ValidGraph ((expanderBirthData P n m T entry eps G S slot tapes).2.headD 0)
        (schedulerBirthGraph (expanderBirthData P n m T entry eps G S slot tapes).2) ∧
      ¬ expanderBirthRestartSuccess K m confidence eta (expanderBirthData P n m T entry eps G S slot tapes).2
        response (tapes slot)
    rw [hBirth]
    exact ⟨rfl, by change ValidGraph (words.headD 0) (schedulerBirthGraph words); rwa [hLabels, hGraph], hFailure⟩
  unfold expanderBirthRestartSuccess sampledBirthSuccess at hSuccess
  dsimp only at hSuccess
  rw [hGraph] at hSuccess
  exact hSuccess

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderStep_of_sameFetch (P Q : OnlineProgram) (n m T : ℕ) (eps : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (fetch : P[s.machine.pc]? = Q[s.machine.pc]?) :
    onlineStep P n m 0 T eps G dec S tape s = onlineStep Q n m 0 T eps G dec S tape s := by
  cases rhs : Q[s.machine.pc]? with
  | none =>
      rw [rhs] at fetch
      simp only [onlineStep, fetch, rhs]
  | some op =>
      rw [rhs] at fetch
      cases op <;> simp only [onlineStep, fetch, rhs, arithmeticStep, List.getElem?_map, Option.map_some]

/-- Use a halted prefix and an omitted suffix to verify the address
range of a private execution. Replacing those excluded instructions
then preserves the entire routed prefix, including unread tapes. -/
theorem expanderRouted_interval (pre body post : OnlineProgram) (slots n m T ticks : ℕ)
    (eps : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (start : InteractionState × (Fin (slots + 1) → BucketTape)) :
    let pad : OnlineProgram := List.replicate pre.length (.core .halt)
    let P := pad ++ body
    let Q := pre ++ body ++ post
    let routed (R : OnlineProgram) :=
      optionalSchedulerDraw (schedulerDrawStates R)
        (fun u x => onlineStep R n m 0 T eps G dec S (fun _ => x) u)
        (fun u => popActivationTape (schedulerActiveSlot slots u))
    (((routed P)^[ticks]) start).1.done = false →
    (((routed P)^[ticks]) start).1.machine.halted = false →
    (∀ i ≤ ticks, ((routed Q)^[i]) start = ((routed P)^[i]) start) ∧
    ∀ i < ticks, pre.length ≤ (((routed P)^[i]) start).1.machine.pc ∧
      (((routed P)^[i]) start).1.machine.pc < pre.length + body.length := by
  let pad : OnlineProgram := List.replicate pre.length (.core .halt)
  let P := pad ++ body
  let Q := pre ++ body ++ post
  let routed (R : OnlineProgram) :=
    optionalSchedulerDraw (schedulerDrawStates R)
      (fun u x => onlineStep R n m 0 T eps G dec S (fun _ => x) u)
      (fun u => popActivationTape (schedulerActiveSlot slots u))
  let trace i := ((routed P)^[i]) start
  change (trace ticks).1.done = false → (trace ticks).1.machine.halted = false → _
  intro hDone hLive
  have hPad : pad.length = pre.length := List.length_replicate
  have frozen (p : InteractionState × (Fin (slots + 1) → BucketTape))
      (stopped : p.1.done = true ∨ p.1.machine.halted = true) : routed P p = p := by
    have notDraw : p.1 ∉ schedulerDrawStates P := by
      intro hit
      rcases stopped with h | h
      · simp [schedulerDrawStates, h] at hit
      · simp [schedulerDrawStates, h] at hit
    dsimp only [routed]
    rw [optionalSchedulerDraw, if_neg notDraw]
    simp [onlineStep, stopped]
  have active (i : ℕ) (hi : i ≤ ticks) :
      (trace i).1.done = false ∧ (trace i).1.machine.halted = false := by
    by_contra! h
    have stopped : (trace i).1.done = true ∨ (trace i).1.machine.halted = true := by
      cases hD : (trace i).1.done <;> cases hL : (trace i).1.machine.halted <;> simp_all
    have stay : trace ticks = trace i := by
      have split : ticks = (ticks - i) + i := by omega
      change (routed P)^[ticks] start = trace i
      rw [split, Function.iterate_add_apply]
      exact Function.iterate_fixed (frozen (trace i) stopped) _
    rw [← stay] at stopped
    simp [hDone, hLive] at stopped
  have inside (i : ℕ) (hi : i < ticks) :
      pre.length ≤ (trace i).1.machine.pc ∧ (trace i).1.machine.pc < pre.length + body.length := by
    let p := trace i
    have hp : p.1.done = false ∧ p.1.machine.halted = false := active i hi.le
    have hNext := (active (i + 1) (Nat.succ_le_of_lt hi)).2
    change (trace (i + 1)).1.machine.halted = false at hNext
    have successor : trace (i + 1) = routed P p := by
      simp only [trace, Function.iterate_succ_apply', p]
    rw [successor] at hNext
    have exclude (bad : P[p.1.machine.pc]? = none ∨ P[p.1.machine.pc]? = some (.core .halt)) : False := by
      rcases bad with fetch | fetch <;>
        simp [routed, optionalSchedulerDraw, schedulerDrawStates, hp.1, hp.2,
          onlineStep, fetch, arithmeticStep, List.getElem?_map] at hNext
    constructor
    · by_contra! below
      apply exclude
      right
      change (pad ++ body)[p.1.machine.pc]? = _
      rw [List.getElem?_append_left (by rw [hPad]; exact below)]
      change p.1.machine.pc < pre.length at below
      simp [pad, below]
    · by_contra! above
      apply exclude
      left
      apply List.getElem?_eq_none_iff.mpr
      simpa only [P, List.length_append, hPad] using above
  refine ⟨?_, inside⟩
  intro i hi
  change (routed Q)^[i] start = trace i
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have successor : trace (i + 1) = routed P (trace i) := by
        simp only [trace, Function.iterate_succ_apply']
      rw [successor]
      obtain ⟨lower, upper⟩ := inside i (by omega)
      let p := trace i
      have same : Q[p.1.machine.pc]? = P[p.1.machine.pc]? := by
        change (pre ++ body ++ post)[p.1.machine.pc]? = (pad ++ body)[p.1.machine.pc]?
        calc
          _ = ((pre ++ body) ++ post)[p.1.machine.pc]? := by simp only [List.append_assoc]
          _ = _ := by
            rw [List.getElem?_append_left (by simpa only [List.length_append] using upper),
              List.getElem?_append_right lower, List.getElem?_append_right (by rw [hPad]; exact lower), hPad]
      have draw : p.1 ∈ schedulerDrawStates Q ↔ p.1 ∈ schedulerDrawStates P := by
        simp only [schedulerDrawStates, Set.mem_setOf_eq, same]
      dsimp only [routed]
      by_cases h : p.1 ∈ schedulerDrawStates P
      · rw [optionalSchedulerDraw, optionalSchedulerDraw, if_pos (draw.mpr h), if_pos h]
        exact Prod.ext (expanderStep_of_sameFetch Q P n m T eps G dec S
          (fun _ => (popActivationTape (schedulerActiveSlot slots p.1) p.2).1) p.1 same) rfl
      · rw [optionalSchedulerDraw, optionalSchedulerDraw, if_neg (fun hQ => h (draw.mp hQ)), if_neg h]
        exact Prod.ext (expanderStep_of_sameFetch Q P n m T eps G dec S (fun _ => 0) p.1 same) rfl

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Run a private activation with the verified context compiler. Its
intermediate PCs stay inside the child block. A callback outside that
block is reached only at the end of the activation. -/
theorem expanderBoundedActivation (slots : ℕ) (leading trailing child : OnlineProgram)
    (coord n m T cn cm cT : ℕ) (eps eta : ℝ) (G birth : Graph)
    (S childS : Strategy) (s ch : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (childTape : BucketTape)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm eta birth ch.message)
    (fits : s.machine.nr 1 < 2 ^ s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (tape : tapes (schedulerActiveSlot slots s) = fun i => childTape (ch.history.2.2.length + i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm 0 cT eta birth true childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k * (4 * s.machine.nr 2 + 18) + 2 ∧ ∃ stores,
      let v := (onlineStep child cn cm 0 cT eta birth true childS childTape)^[k] ch
      let paused := pausedYield child cn cm 0 cT eta birth true childTape v
      let P := compiledSchedulerChild leading coord child trailing
      let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun u => popActivationTape (schedulerActiveSlot slots u))
      let t := ((routed^[ticks]) (s, tapes)).1
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc + 1) ∧
      t.work = s.work + ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧
      activeChildState t.machine (v.machine.pc + 1) = paused.machine ∧
      ChildRunFrame s.machine t.machine ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ v.G = ch.G ∧ v.work = ch.work + k ∧
      t.done = false ∧ t.machine.halted = false ∧
      ((routed^[ticks]) (s, tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length + i)) ∧
      (∀ j < ticks, let atTick := ((routed^[j]) (s, tapes)).1.machine.pc
        leading.length ≤ atTick ∧ atTick < schedulerChildEntry leading.length child child.length + 1) ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      ∀ j < ticks, let u := ((routed^[j]) (s, tapes)).1
        u ∈ schedulerDrawStates P → schedulerActiveSlot slots u = schedulerActiveSlot slots s := by
  let pad : OnlineProgram := List.replicate leading.length (.core .halt)
  have padLength : pad.length = leading.length := List.length_replicate
  let body := blocks (schedulerChildEntry leading.length child) coord 0 child ++ [.core .halt]
  let short := pad ++ body
  let long := leading ++ body ++ trailing
  let routed (P : OnlineProgram) :=
    optionalSchedulerDraw (schedulerDrawStates P) (fun u x => onlineStep P n m 0 T eps G true S (fun _ => x) u)
      (fun u => popActivationTape (schedulerActiveSlot slots u))
  have shortCode : compiledSchedulerChild pad coord child [] = short := by
    simp only [short, body, compiledSchedulerChild, padLength, List.append_nil, List.append_assoc]
  have longCode : compiledSchedulerChild leading coord child trailing = long := by
    simp only [long, body, compiledSchedulerChild, List.append_assoc]
  have endAddr : leading.length + body.length = schedulerChildEntry leading.length child child.length + 1 := by
    have len := expanderCompiledChild_length leading [] child coord
    have headCode : compiledSchedulerChild leading coord child [] = leading ++ body := by
      simp only [body, compiledSchedulerChild, List.append_nil, List.append_assoc]
    rw [headCode, List.length_append, Nat.add_zero] at len
    exact len
  have shortPC : s.machine.pc = schedulerChildEntry pad.length child ch.machine.pc := by rwa [padLength]
  obtain ⟨k, ticks, cost, stores, hRun⟩ := expander_routed_activation slots pad [] child coord n m T
    cn cm cT eps eta G birth true true S childS s ch tapes childTape shortPC machine inputs fits log running tape more
  dsimp only at hRun
  rw [shortCode, padLength] at hRun
  obtain ⟨atPC, saved, work, outs, graph, _, _, _, _, view, frame, segment, trace, count,
    openChild, liveChild, fetched, childOut, childWork, openOuter, liveOuter, tapeAfter, draws, owned⟩ := hRun
  have ⟨same, interior⟩ := expanderRouted_interval leading body trailing slots n m T ticks eps G true S
    (s, tapes) openOuter liveOuter
  let step := onlineStep child cn cm 0 cT eta birth true childS childTape
  have childGraph := expanderGraph_of_sameOutputCount child cn cm cT eta birth childS childTape ch k
    (congrArg List.length childOut)
  refine ⟨k, ticks, cost, stores, ?_⟩
  dsimp only
  rw [longCode]
  change let t := ((routed long)^[ticks] (s, tapes)).1
    t.machine.pc = coord ∧ _
  have passage (i : ℕ) (hi : i ≤ ticks) : (routed long)^[i] (s, tapes) = (routed short)^[i] (s, tapes) :=
    same i hi
  rw [passage ticks le_rfl]
  refine ⟨atPC, saved, work, outs, graph, view, frame, segment, trace, count, openChild,
    liveChild, fetched, childOut, childGraph, childWork, openOuter, liveOuter, tapeAfter, ?_, draws, ?_⟩
  · intro j hj
    rw [passage j hj.le, ← endAddr]
    exact interior j hj
  · intro j hj
    rw [passage j hj.le]
    let u := ((routed short)^[j] (s, tapes)).1
    obtain ⟨lo, hi⟩ := interior j hj
    change leading.length ≤ u.machine.pc at lo
    change u.machine.pc < leading.length + body.length at hi
    have hFetch : long[u.machine.pc]? = short[u.machine.pc]? := by
      change ((leading ++ body) ++ trailing)[u.machine.pc]? = (pad ++ body)[u.machine.pc]?
      calc
        _ = (leading ++ body)[u.machine.pc]? :=
          List.getElem?_append_left (by simpa only [List.length_append] using hi)
        _ = body[u.machine.pc - leading.length]? := List.getElem?_append_right lo
        _ = (pad ++ body)[u.machine.pc]? := by
          have h : pad.length ≤ u.machine.pc := by rwa [padLength]
          exact (by simpa only [padLength] using
            (List.getElem?_append_right (l₁ := pad) (l₂ := body) h).symm)
    intro hDraw
    change u ∈ schedulerDrawStates long at hDraw
    apply owned j hj
    change u ∈ schedulerDrawStates short
    simpa only [schedulerDrawStates, Set.mem_setOf_eq, ← hFetch] using hDraw

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPrepareReplay_correct (s : ArithmeticState)
    (hPC : s.pc = 0) (hLive : s.halted = false) :
    let t := (arithmeticStep expanderPrepareReplayCode)^[4 * s.nr 2 + 16] s
    t.pc = 19 ∧ t.halted = false ∧
      t.nr 35 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧
      t.nr 36 = 2 * (3 * s.nr 61) + 1 ∧ t.nr 37 = s.nr 2 + 2 ∧
      t.nr 40 = s.nr 40 ∧ t.nr 41 = s.nr 41 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  let step := arithmeticStep expanderPrepareReplayCode
  let u := step^[9] s
  have setup : u.pc = 9 ∧ u.halted = false ∧ u.nr 0 = s.nr 56 + 5 ∧
      u.nr 36 = 2 * (3 * s.nr 61) + 1 ∧ u.nr 37 = s.nr 2 + 2 ∧
      u.nr 40 = s.nr 40 ∧ u.nr 41 = s.nr 41 ∧ u.nr 56 = s.nr 56 ∧
      u.nr 1 = s.nr 1 ∧ u.nr 2 = s.nr 2 ∧ u.nm = s.nm ∧ u.rm = s.rm := by
    simp [u, step, expanderPrepareReplayCode, prepareReplayControl, arithmeticStep,
      Function.iterate_succ_apply', hPC, hLive] <;> omega
  obtain ⟨hAt, hActive, hBase, hGuard, hWidth, hEnd, hStride, hArena, hCtx, hBits, hNat, hReal⟩ := setup
  let reset := {u with pc := 0}
  have hPre : shiftPC 9 reset = u := by simp [shiftPC, reset, ← hAt]
  have hRaw := expanderContextZeroAddress_correct reset 35 rfl hActive (by decide)
  have hBits' : reset.nr 2 = s.nr 2 := hBits
  dsimp only at hRaw
  rw [hBits'] at hRaw
  obtain ⟨hPC', hLive', hAddress, hNat', hReal', hFrame⟩ := hRaw
  have merge := relocateBranch_liveRun prepareReplayControl (expanderContextZeroAddressCode 35) []
    reset (4 * s.nr 2 + 7) hLive'
  let v := (arithmeticStep (expanderContextZeroAddressCode 35))^[4 * s.nr 2 + 7] reset
  have mount : step^[4 * s.nr 2 + 7] u = shiftPC 9 v := by
    simpa only [step, expanderPrepareReplayCode, List.append_nil, hPre, v,
      show prepareReplayControl.length = 9 from rfl] using merge
  have hAddr : v.nr 35 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 := by
    change v.nr 35 = u.nr 0 * 2 ^ s.nr 2 at hAddress
    rw [hAddress, hBase]
    simp [ledgerLogAddress, contextAddress]
  dsimp only
  rw [show 4 * s.nr 2 + 16 = (4 * s.nr 2 + 7) + 9 by omega, Function.iterate_add_apply,
    show step^[9] s = u from rfl, mount]
  refine ⟨congrArg (9 + ·) hPC', hLive', hAddr, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hNat'.trans hNat, hReal'.trans hReal⟩
  · exact (hFrame 36 (by decide)).trans hGuard
  · exact (hFrame 37 (by decide)).trans hWidth
  · exact (hFrame 40 (by decide)).trans hEnd
  · exact (hFrame 41 (by decide)).trans hStride
  · exact (hFrame 56 (by decide)).trans hArena
  · exact (hFrame 1 (by decide)).trans hCtx
  · exact (hFrame 2 (by decide)).trans hBits

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderOutputCell_correct (s : ArithmeticState) (pc addr : ℕ)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hSrc : s.nr 0 = s.nr 56 + childDataCell addr) (hDst : s.nr 8 = addr)
    (hBelow : addr < s.nr 56) :
    let t := (arithmeticStep expanderOutputCellCode)^[4 * s.nr 2 + 10] s
    t.pc = 13 ∧ t.halted = false ∧
      t.nm = Function.update s.nm addr ((activeChildState s pc).nm addr) ∧
      t.rm = Function.update s.rm addr ((activeChildState s pc).rm addr) ∧
      (∀ j ≥ s.nr 56, t.nm j = s.nm j ∧ t.rm j = s.rm j) := by
  let finish : List ArithmeticInstruction := [.natLoad 7 4, .realLoad 7 4, .natStore 8 7, .realStore 8 7]
  let u := (arithmeticStep expanderOutputCellCode)^[4 * s.nr 2 + 6] s
  obtain ⟨hAt, hLive, hAddr, hNat, hReal, _, _⟩ := contextAddressCode_correct finish s hPC hActive
  change u.pc = 9 at hAt
  change u.halted = false at hLive
  change u.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) at hAddr
  rw [hSrc] at hAddr
  change u.nr 4 = physicalChildCell s addr at hAddr
  change u.nm = s.nm at hNat
  change u.rm = s.rm at hReal
  have hSafe : ∀ op ∈ expanderOutputCellCode, writtenRegister op ≠ some (false, 8) := by
    intro op ho hw
    have h := List.mem_map_of_mem (f := writtenRegister) ho
    rw [hw] at h
    simpa [expanderOutputCellCode, contextAddressCode, writtenRegister] using h
  have hKeep := arithmeticRegister_frame expanderOutputCellCode false 8 hSafe s (4 * s.nr 2 + 6)
  change u.nr 8 = s.nr 8 at hKeep
  rw [hDst] at hKeep
  let step := arithmeticStep expanderOutputCellCode
  have hTail :
      let t := step^[4] u
      t.pc = 13 ∧ t.halted = false ∧
        t.nm = Function.update s.nm addr ((activeChildState s pc).nm addr) ∧
        t.rm = Function.update s.rm addr ((activeChildState s pc).rm addr) := by
    change let t := step^[4] u
      t.pc = 13 ∧ t.halted = false ∧
        t.nm = Function.update s.nm addr (s.nm (physicalChildCell s addr)) ∧
        t.rm = Function.update s.rm addr (s.rm (physicalChildCell s addr))
    simp [step, arithmeticStep, Function.iterate_succ_apply', expanderOutputCellCode,
      contextAddressCode, hAt, hLive, hAddr, hNat, hReal, hKeep]
  dsimp only
  rw [show 4 * s.nr 2 + 10 = 4 + (4 * s.nr 2 + 6) by omega, Function.iterate_add_apply]
  change (step^[4] u).pc = 13 ∧ _
  obtain ⟨hEnd, hEndLive, hEndN, hEndR⟩ := hTail
  refine ⟨hEnd, hEndLive, hEndN, hEndR, ?_⟩
  intro j hj
  have hNe : j ≠ addr := by omega
  rw [hEndN, hEndR, Function.update_of_ne hNe, Function.update_of_ne hNe]
  exact ⟨rfl, rfl⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The scheduler encodes the written bank in the low bit. The verified
quotient block recovers the logical output address in polylogarithmic time
after a bounds check on the encoded record. -/
theorem expanderOutputDecode_correct (s : ArithmeticState) (bits addr : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hRecord : s.nr 31 = encodeLoggedStore (bank, addr))
    (hSize : addr < 2 ^ bits) (hBits : s.nr 32 = bits)
    (hZero : s.nr 8 = 0) (hOne : s.nr 9 = 1) (hPrefix : s.nr 33 = 0) :
    ∃ ticks ≤ 1 + bits * (11 + 4 * bits),
      let t := (arithmeticStep (schedulerQuotientCode false))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = addr ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j) := by
  have hValue : s.nr 31 = 2 * addr + (if bank then 1 else 0) := hRecord
  have hThreshold : s.nr 31 < smallDivisor false * 2 ^ bits := by
    rw [hValue]
    cases bank <;> simp [smallDivisor] <;> omega
  have hStart : s.nr 33 = s.nr 31 / (smallDivisor false * 2 ^ bits) := by
    rw [hPrefix, Nat.div_eq_of_lt hThreshold]
  have hAddress : s.nr 31 / smallDivisor false = addr := by
    rw [hValue]
    cases bank <;> simp [smallDivisor] <;> omega
  simpa only [hAddress] using schedulerQuotient_correct false s bits hPC hActive hBits hZero hOne hStart

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderOutputRecord_gate (s : ArithmeticState) (addr cap : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hRecord : s.nm (s.nr 35) = encodeLoggedStore (bank, addr))
    (hCap : s.nr 36 = 2 * cap + 1) :
    let ticks := if addr ≤ cap then 6 else 2
    let t := (arithmeticStep expanderOutputRecordCode)^[ticks] s
    t.pc = (if addr ≤ cap then 6 else 39) ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (addr ≤ cap → t.nr 31 = encodeLoggedStore (bank, addr) ∧ t.nr 32 = s.nr 37 ∧
        t.nr 33 = 0 ∧ t.nr 8 = 0 ∧ t.nr 9 = 1) := by
  have hCompare : encodeLoggedStore (bank, addr) ≤ 2 * cap + 1 ↔ addr ≤ cap := by
    cases bank <;> simp [encodeLoggedStore] <;> omega
  by_cases hInside : addr ≤ cap <;>
    simp [expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, arithmeticStep,
      Function.iterate_succ_apply', hPC, hActive, hRecord, hCap, hCompare, hInside]

theorem expanderOutputRecord_addresses (s : ArithmeticState) (addr : ℕ)
    (hPC : s.pc = 20) (hActive : s.halted = false) (hAddr : s.nr 33 = addr) :
    let t := (arithmeticStep expanderOutputRecordCode)^[6] s
    t.pc = 26 ∧ t.halted = false ∧ t.nr 8 = addr ∧ t.nr 0 = s.nr 56 + childDataCell addr ∧
      t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  simp [expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, schedulerQuotientCode,
    expanderRecordAddressSetup, arithmeticStep, Function.iterate_succ_apply', hPC, hActive, hAddr,
    childDataCell] <;> omega

/-- The quotient block and address calculation reach the existing copy
block with the same memory, context, and stride. -/
theorem expanderOutputRecord_prepared (s : ArithmeticState) (addr cap : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hRecord : s.nm (s.nr 35) = encodeLoggedStore (bank, addr))
    (hCap : s.nr 36 = 2 * cap + 1) (hInside : addr ≤ cap) (hBits : addr < 2 ^ s.nr 37) :
    ∃ ticks ≤ 13 + s.nr 37 * (11 + 4 * s.nr 37),
      let t := (arithmeticStep expanderOutputRecordCode)^[ticks] s
      t.pc = 26 ∧ t.halted = false ∧ t.nr 8 = addr ∧ t.nr 0 = s.nr 56 + childDataCell addr ∧
      t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  let f := arithmeticStep expanderOutputRecordCode
  let gate := f^[6] s
  have hGate := expanderOutputRecord_gate s addr cap bank hPC hActive hRecord hCap
  simp only [if_pos hInside] at hGate
  obtain ⟨hGatePC, hGateActive, hGateNat, hGateReal, hRegisters⟩ := hGate
  obtain ⟨hTag, hSize, hZero, hScratch, hOne⟩ := hRegisters hInside
  let reset := {gate with pc := 0}
  have hMountGate : shiftPC 6 reset = gate := by
    change gate.pc = 6 at hGatePC
    simp [shiftPC, reset, ← hGatePC]
  obtain ⟨q, hQ, hPCQ, hActiveQ, hAddr, hNat, hReal, _, hKeep⟩ :=
    expanderOutputDecode_correct reset (s.nr 37) addr bank rfl hGateActive hTag
      hBits hSize hScratch hOne hZero
  let decoded := (arithmeticStep (schedulerQuotientCode false))^[q] reset
  let rawTail := expanderRecordAddressSetup ++ expanderOutputCellCode.map (relocateBranch 26)
  have hWhole : f^[q] gate = shiftPC 6 decoded := by
    have hMounted := relocateBranch_liveRun expanderRecordGate (schedulerQuotientCode false)
      rawTail reset q hActiveQ
    simpa only [expanderOutputRecordCode, expanderRecordPrefix, List.append_assoc, rawTail,
      f, show expanderRecordGate.length = 6 from rfl, hMountGate, decoded] using hMounted
  have hAfter := expanderOutputRecord_addresses (shiftPC 6 decoded) addr (by
    change 6 + decoded.pc = 20
    rw [show decoded.pc = 14 from hPCQ]) hActiveQ hAddr
  have hCompare : encodeLoggedStore (bank, addr) ≤ 2 * cap + 1 := by
    cases bank <;> simp [encodeLoggedStore] <;> omega
  have hFixed (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 56) : decoded.nr j = s.nr j := by
    have hKeepGate : gate.nr j = s.nr j := by
      rcases hj with rfl | rfl | rfl <;>
        simp [gate, f, expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate,
          arithmeticStep, Function.iterate_succ_apply', hPC, hActive, hRecord, hCap, hCompare]
    exact (hKeep j (by omega) (by omega) (by omega) (by omega) (by omega)).trans hKeepGate
  refine ⟨6 + (q + 6), by omega, ?_⟩
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [show 6 + (q + 6) = 6 + q + 6 by omega, Function.iterate_add_apply f (6 + q) 6,
    Function.iterate_add_apply f 6 q, show f^[6] s = gate from rfl, hWhole]
  obtain ⟨hEnd, hLive, hDst, hSource, h1, h2, h56, hN, hR⟩ := hAfter
  change _ = decoded.nr 56 + childDataCell addr at hSource
  rw [hFixed 56 (by decide)] at hSource
  refine ⟨hEnd, hLive, hDst, hSource, ?_, ?_, ?_, hN.trans (hNat.trans hGateNat), hR.trans (hReal.trans hGateReal)⟩
  · exact h1.trans (hFixed 1 (by decide))
  · exact h2.trans (hFixed 2 (by decide))
  · exact h56.trans (hFixed 56 (by decide))

/-- One record either changes no output cell or copies both final fields
of its address. In both cases it reaches the same loop continuation. -/
theorem expanderOutputRecord_correct (s : ArithmeticState) (pc addr cap : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false)
    (hRecord : s.nm (s.nr 35) = encodeLoggedStore (bank, addr))
    (hCap : s.nr 36 = 2 * cap + 1) (hBits : cap < 2 ^ s.nr 37) (hRegion : cap < s.nr 56) :
    ∃ ticks ≤ 23 + s.nr 37 * (11 + 4 * s.nr 37) + 4 * s.nr 2,
      let t := (arithmeticStep expanderOutputRecordCode)^[ticks] s
      t.pc = 39 ∧ t.halted = false ∧
      t.nm = (if addr ≤ cap then
        Function.update s.nm addr ((activeChildState s pc).nm addr) else s.nm) ∧
      t.rm = (if addr ≤ cap then
        Function.update s.rm addr ((activeChildState s pc).rm addr) else s.rm) := by
  by_cases hInside : addr ≤ cap
  · obtain ⟨prep, hPrep, hRun⟩ := expanderOutputRecord_prepared s addr cap bank hPC hActive hRecord
      hCap hInside (hInside.trans_lt hBits)
    let run := arithmeticStep expanderOutputRecordCode
    let u := run^[prep] s
    obtain ⟨hPCU, hLive, hDst, hSrc, hCtx, hStride, hBase, hNat, hReal⟩ := hRun
    change u.nr 1 = s.nr 1 at hCtx
    change u.nr 2 = s.nr 2 at hStride
    change u.nr 56 = s.nr 56 at hBase
    change u.nm = s.nm at hNat
    change u.rm = s.rm at hReal
    let start := {u with pc := 0}
    have hStart : shiftPC 26 start = u := by
      change u.pc = 26 at hPCU
      simp [shiftPC, start, ← hPCU]
    have hSource : start.nr 0 = start.nr 56 + childDataCell addr := by
      change u.nr 0 = u.nr 56 + childDataCell addr
      rw [hBase, hSrc]
    have hBelow : addr < start.nr 56 := by
      change addr < u.nr 56
      rw [hBase]
      exact hInside.trans_lt hRegion
    have hCopy := expanderOutputCell_correct start pc addr rfl hLive hSource hDst hBelow
    obtain ⟨hEnd, hEndLive, hCellN, hCellR, _⟩ := hCopy
    let copy := (arithmeticStep expanderOutputCellCode)^[4 * u.nr 2 + 10] start
    have hMount : run^[4 * u.nr 2 + 10] u = shiftPC 26 copy := by
      have h := relocateBranch_liveRun expanderRecordPrefix expanderOutputCellCode []
        start (4 * u.nr 2 + 10) hEndLive
      simpa only [expanderOutputRecordCode, List.append_nil, run,
        show expanderRecordPrefix.length = 26 from rfl, hStart, copy] using h
    have hViewN : (activeChildState start pc).nm addr = (activeChildState s pc).nm addr := by
      simp only [activeChildState, contextBankView, childDataCell, contextAddress, start,
        hBase, hCtx, hStride, hNat]
    have hViewR : (activeChildState start pc).rm addr = (activeChildState s pc).rm addr := by
      simp only [activeChildState, contextBankView, childDataCell, contextAddress, start,
        hBase, hCtx, hStride, hReal]
    refine ⟨(4 * u.nr 2 + 10) + prep, by rw [hStride]; omega, ?_⟩
    dsimp only
    rw [Function.iterate_add_apply, hMount, if_pos hInside, if_pos hInside]
    change copy.nm = Function.update u.nm addr ((activeChildState start pc).nm addr) at hCellN
    change copy.rm = Function.update u.rm addr ((activeChildState start pc).rm addr) at hCellR
    rw [hNat, hViewN] at hCellN
    rw [hReal, hViewR] at hCellR
    exact ⟨congrArg (26 + ·) hEnd, hEndLive, hCellN, hCellR⟩
  · have hGate := expanderOutputRecord_gate s addr cap bank hPC hActive hRecord hCap
    simp only [if_neg hInside] at hGate ⊢
    obtain ⟨hExit, hLive, hN, hR, _⟩ := hGate
    exact ⟨2, by omega, hExit, hLive, hN, hR⟩

theorem expanderOutputRecord_registers (s : ArithmeticState) (ticks j : ℕ)
    (hj : j ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 32, 33] : List ℕ)) :
    ((arithmeticStep expanderOutputRecordCode)^[ticks] s).nr j = s.nr j := by
  apply arithmeticRegister_frame expanderOutputRecordCode false j _ s ticks
  intro op hOp hWritten
  have hMapped := List.mem_map_of_mem (f := writtenRegister) hOp
  rw [hWritten] at hMapped
  exact hj (by
    simp [expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, schedulerQuotientCode,
      expanderRecordAddressSetup, expanderOutputCellCode, contextAddressCode, relocateBranch,
      writtenRegister] at hMapped ⊢
    tauto)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def outputReplayControl := [1, 2, 36, 37, 40, 41, 56]

theorem expanderOutputLog_stop (s : ArithmeticState)
    (hPC : s.pc = 0) (hActive : s.halted = false) (hDone : s.nr 40 ≤ s.nr 35) :
    arithmeticStep expanderOutputLogCode s = {s with pc := 42} := by
  simp [expanderOutputLogCode, outputReplayEntry, arithmeticStep, hPC, hActive, hDone]

/-- One pass of the output replay follows a verified record, preserves
the compiler's addressing metadata, and advances the log pointer. -/
theorem expanderOutputLog_one (s : ArithmeticState) (pc addr cap : ℕ) (bank : Bool)
    (hPC : s.pc = 0) (hActive : s.halted = false) (hMore : s.nr 35 < s.nr 40)
    (hRecord : s.nm (s.nr 35) = encodeLoggedStore (bank, addr))
    (hCap : s.nr 36 = 2 * cap + 1) (hBits : cap < 2 ^ s.nr 37) (hRegion : cap < s.nr 56) :
    ∃ ticks ≤ 26 + s.nr 37 * (11 + 4 * s.nr 37) + 4 * s.nr 2,
      let t := (arithmeticStep expanderOutputLogCode)^[ticks] s
      t.pc = 0 ∧ t.halted = false ∧ t.nr 35 = s.nr 35 + s.nr 41 ∧
      (∀ j ∈ outputReplayControl, t.nr j = s.nr j) ∧
      t.nm = (if addr ≤ cap then Function.update s.nm addr ((activeChildState s pc).nm addr) else s.nm) ∧
      t.rm = (if addr ≤ cap then Function.update s.rm addr ((activeChildState s pc).rm addr) else s.rm) := by
  let run := arithmeticStep expanderOutputLogCode
  have hHead : run s = shiftPC 1 s := by
    simp [run, expanderOutputLogCode, outputReplayEntry, arithmeticStep, hPC, hActive,
      shiftPC, Nat.not_le_of_lt hMore]
  obtain ⟨r, hR, hExit, hLive, hNat, hReal⟩ := expanderOutputRecord_correct s pc addr cap bank
    hPC hActive hRecord hCap hBits hRegion
  let out := (arithmeticStep expanderOutputRecordCode)^[r] s
  have hBody : run^[r] (shiftPC 1 s) = shiftPC 1 out := by
    have h := relocateBranch_liveRun outputReplayEntry expanderOutputRecordCode outputReplayBack s r hLive
    simpa only [expanderOutputLogCode, outputReplayEntry, List.length_cons, List.length_nil, Nat.zero_add,
      run, out] using h
  have hKeep (j : ℕ) (hj : j ∈ outputReplayControl ∨ j = 35) : out.nr j = s.nr j := by
    apply expanderOutputRecord_registers
    simp [outputReplayControl] at hj ⊢
    omega
  have hAt : (shiftPC 1 out).pc = 40 := by
    change 1 + out.pc = 40
    rw [show out.pc = 39 from hExit]
  have hOutLive : (shiftPC 1 out).halted = false := hLive
  have hTail : run^[2] (shiftPC 1 out) =
      {out with pc := 0, nr := Function.update out.nr 35 (out.nr 35 + out.nr 41)} := by
    have h40 : expanderOutputLogCode[40]? = some (.natAdd 35 35 41) := rfl
    have h41 : expanderOutputLogCode[41]? = some (.jump 0) := rfl
    change out.halted = false at hLive
    let next := {out with pc := 41, nr := Function.update out.nr 35 (out.nr 35 + out.nr 41)}
    have first : run (shiftPC 1 out) = next := by
      change arithmeticStep expanderOutputLogCode (shiftPC 1 out) = next
      have hPos : 1 + out.pc = 40 := hAt
      simp only [arithmeticStep, shiftPC, next, hLive, Bool.false_eq_true, if_false, hPos, h40]
    have second : run next = {out with pc := 0, nr := Function.update out.nr 35 (out.nr 35 + out.nr 41)} := by
      change arithmeticStep expanderOutputLogCode next = _
      have hl : next.halted = false := hLive
      have hp : next.pc = 41 := rfl
      simp only [arithmeticStep, hl, Bool.false_eq_true, if_false, hp, h41, next, hLive]
    rw [Function.iterate_succ_apply', Function.iterate_one, first, second]
  refine ⟨2 + (r + 1), by omega, ?_⟩
  change let t := run^[2 + (r + 1)] s; _
  rw [Function.iterate_add_apply run 2 (r + 1), Function.iterate_add_apply run r 1,
    Function.iterate_one, hHead, hBody, hTail]
  refine ⟨rfl, hLive, ?_, ?_, hNat, hReal⟩
  · simp [hKeep 35 (Or.inr rfl), hKeep 41 (by decide)]
  · intro j hj
    have hNe : j ≠ 35 := by
      simp [outputReplayControl] at hj
      omega
    exact (Function.update_of_ne hNe ..).trans (hKeep j (Or.inl hj))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def replayOutputCells {α : Type} (old current : ℕ → α) (addresses : List ℕ) : ℕ → α :=
  addresses.foldl (fun cells a => Function.update cells a (current a)) old

theorem replayOutputCells_apply {α : Type} (old current : ℕ → α)
    (addresses : List ℕ) (i : ℕ) :
    replayOutputCells old current addresses i = if i ∈ addresses then current i else old i := by
  induction addresses generalizing old with
  | nil => simp [replayOutputCells]
  | cons a tail ih =>
      change replayOutputCells (Function.update old a (current a)) current tail i = _
      simp only [ih, List.mem_cons]
      by_cases hi : i ∈ tail
      · simp [hi]
      · by_cases ha : i = a <;> simp [hi, ha, Function.update_apply]

/-- Copying the final values of the logged output addresses recovers the
child's exact checkpoint. Repeated stores need no deduplication, and any
stores outside the reserved output capacity can be skipped. -/
theorem expanderReplayedOutput_correct (childBefore childAfter parent : ArithmeticState)
    (log : List (Bool × ℕ)) (capacity : ℕ)
    (hTrace : ChildStoreTrace childBefore log childAfter)
    (hNat : ∀ a ≤ 3 * capacity, parent.nm a = childBefore.nm a)
    (hReal : ∀ a ≤ 3 * capacity, parent.rm a = childBefore.rm a)
    (hOutput : childAfter.nm 0 ≤ capacity) :
    let addresses := (log.map Prod.snd).filter (· ≤ 3 * capacity)
    let replayed := {parent with
      nm := replayOutputCells parent.nm childAfter.nm addresses
      rm := replayOutputCells parent.rm childAfter.rm addresses}
    (∀ a ≤ 3 * capacity, replayed.nm a = childAfter.nm a ∧ replayed.rm a = childAfter.rm a) ∧
      readOutput replayed = readOutput childAfter := by
  let addresses := (log.map Prod.snd).filter (· ≤ 3 * capacity)
  let replayed := {parent with
    nm := replayOutputCells parent.nm childAfter.nm addresses
    rm := replayOutputCells parent.rm childAfter.rm addresses}
  have hCopy (a : ℕ) (ha : a ≤ 3 * capacity) :
      replayed.nm a = childAfter.nm a ∧ replayed.rm a = childAfter.rm a := by
    change replayOutputCells parent.nm childAfter.nm addresses a = childAfter.nm a ∧
      replayOutputCells parent.rm childAfter.rm addresses a = childAfter.rm a
    rw [replayOutputCells_apply, replayOutputCells_apply]
    by_cases hPresent : a ∈ addresses
    · simp [hPresent]
    · have hNot (bank : Bool) : (bank, a) ∉ log := by
        intro hMem
        apply hPresent
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(bank, a), hMem, rfl⟩, by simpa using ha⟩
      simp only [if_neg hPresent]
      exact ⟨(hNat a ha).trans ((hTrace.outside a).1 (hNot false)).symm,
        (hReal a ha).trans ((hTrace.outside a).2 (hNot true)).symm⟩
  refine ⟨hCopy, ?_⟩
  change readOutput replayed = readOutput childAfter
  unfold readOutput
  rw [(hCopy 0 (by omega)).1]
  apply List.map_congr_left
  intro i hi
  have hBound := List.mem_range.mp hi
  rw [(hCopy (3 * i + 1) (by omega)).1, (hCopy (3 * i + 2) (by omega)).1,
    (hCopy (3 * i + 3) (by omega)).1, (hCopy i (by omega)).2]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem outputReplay_childMemory (s t : ArithmeticState) (pc : ℕ)
    (hCtx : t.nr 1 = s.nr 1) (hBits : t.nr 2 = s.nr 2) (hBase : t.nr 56 = s.nr 56)
    (hMemory : ∀ a ≥ s.nr 56, t.nm a = s.nm a ∧ t.rm a = s.rm a) :
    (activeChildState t pc).nm = (activeChildState s pc).nm ∧
    (activeChildState t pc).rm = (activeChildState s pc).rm := by
  have above (i : ℕ) :
      s.nr 56 ≤ contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + childDataCell i) := by
    have hPower : 0 < (2 : ℕ) ^ s.nr 2 := by positivity
    have hScale := Nat.le_mul_of_pos_right (s.nr 56 + childDataCell i) hPower
    unfold contextAddress
    omega
  constructor
  · funext i
    simpa only [activeChildState, contextBankView, hCtx, hBits, hBase] using
      (hMemory _ (above i)).1
  · funext i
    simpa only [activeChildState, contextBankView, hCtx, hBits, hBase] using
      (hMemory _ (above i)).2

/-- The actual RAM loop copies only addresses that fit the output area
and ends at the publication continuation. The compiled child ledger and
context memory are above that area throughout the loop. -/
theorem expanderOutputLog_correct (s : ArithmeticState) (pc cap : ℕ) (log : List (Bool × ℕ))
    (hPC : s.pc = 0) (hActive : s.halted = false) (hStride : 0 < s.nr 41)
    (hEnd : s.nr 40 = s.nr 35 + log.length * s.nr 41)
    (hLog : ∀ i (hi : i < log.length),
      s.nm (s.nr 35 + i * s.nr 41) = encodeLoggedStore log[i])
    (hStart : s.nr 56 ≤ s.nr 35)
    (hCap : s.nr 36 = 2 * cap + 1) (hBits : cap < 2 ^ s.nr 37) (hRegion : cap < s.nr 56) :
    ∃ ticks ≤ 1 + log.length * (26 + s.nr 37 * (11 + 4 * s.nr 37) + 4 * s.nr 2),
      let t := (arithmeticStep expanderOutputLogCode)^[ticks] s
      let addresses := (log.map Prod.snd).filter (· ≤ cap)
      t.pc = 42 ∧ t.halted = false ∧ t.nr 35 = s.nr 40 ∧
      (∀ j ∈ outputReplayControl, t.nr j = s.nr j) ∧
      t.nm = replayOutputCells s.nm (activeChildState s pc).nm addresses ∧
      t.rm = replayOutputCells s.rm (activeChildState s pc).rm addresses := by
  classical
  induction log generalizing s with
  | nil =>
      simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hEnd
      refine ⟨1, by simp, ?_⟩
      rw [Function.iterate_one, expanderOutputLog_stop s hPC hActive hEnd.le]
      simp [hActive, hEnd, replayOutputCells]
  | cons head tail ih =>
      obtain ⟨bank, addr⟩ := head
      have hMore : s.nr 35 < s.nr 40 := by
        rw [hEnd]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      have hHead : s.nm (s.nr 35) = encodeLoggedStore (bank, addr) := by
        have hRow := hLog 0 (by simp)
        change s.nm (s.nr 35 + 0 * s.nr 41) = encodeLoggedStore (bank, addr) at hRow
        simpa only [Nat.zero_mul, Nat.add_zero] using hRow
      obtain ⟨r, hR, hOne⟩ := expanderOutputLog_one s pc addr cap bank hPC hActive hMore
        hHead hCap hBits hRegion
      let u := (arithmeticStep expanderOutputLogCode)^[r] s
      obtain ⟨hZero, hLive, hPos, hControl, hNat, hReal⟩ := hOne
      have hCtx : u.nr 1 = s.nr 1 := hControl 1 (by decide)
      have hStrideBits : u.nr 2 = s.nr 2 := hControl 2 (by decide)
      have hBase : u.nr 56 = s.nr 56 := hControl 56 (by decide)
      have hStep : u.nr 41 = s.nr 41 := hControl 41 (by decide)
      have hGuard : u.nr 40 = s.nr 40 := hControl 40 (by decide)
      have hWidth : u.nr 37 = s.nr 37 := hControl 37 (by decide)
      have hCapacity : u.nr 36 = s.nr 36 := hControl 36 (by decide)
      have hUpper (a : ℕ) (ha : s.nr 56 ≤ a) : u.nm a = s.nm a ∧ u.rm a = s.rm a := by
        rw [hNat, hReal]
        by_cases hIn : addr ≤ cap
        · simp [hIn, Function.update_of_ne (show a ≠ addr by omega)]
        · simp [hIn]
      obtain ⟨hViewN, hViewR⟩ := outputReplay_childMemory s u pc hCtx hStrideBits hBase hUpper
      have hTailEnd : u.nr 40 = u.nr 35 + tail.length * u.nr 41 := by
        rw [hGuard, hPos, hStep, hEnd]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      have hTailLog (i : ℕ) (hi : i < tail.length) :
          u.nm (u.nr 35 + i * u.nr 41) = encodeLoggedStore tail[i] := by
        rw [hPos, hStep, hUpper _ (by omega : s.nr 56 ≤ s.nr 35 + s.nr 41 + i * s.nr 41) |>.1]
        have hEq : s.nr 35 + s.nr 41 + i * s.nr 41 = s.nr 35 + (i+1) * s.nr 41 := by ring
        rw [hEq]
        have hRow := hLog (i + 1) (by simpa using Nat.succ_lt_succ hi)
        change s.nm (s.nr 35 + (i + 1) * s.nr 41) = encodeLoggedStore tail[i] at hRow
        exact hRow
      obtain ⟨q, hQ, hContinue⟩ := ih u hZero hLive (by rwa [hStep]) hTailEnd hTailLog
        (by rw [hBase, hPos]; omega) (hCapacity.trans hCap)
        (by rwa [hWidth]) (by rwa [hBase])
      rw [hWidth, hStrideBits] at hQ
      refine ⟨q+r, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only
        rw [Function.iterate_add_apply]
        change let t := (arithmeticStep expanderOutputLogCode)^[q] u; _
        obtain ⟨hFinish, hAlive, hPtr, hControl', hN, hReal'⟩ := hContinue
        refine ⟨hFinish, hAlive, hPtr.trans hGuard, fun j hj => (hControl' j hj).trans (hControl j hj), ?_, ?_⟩
        · rw [hN, hViewN, hNat]
          by_cases hIn : addr ≤ cap <;> simp [replayOutputCells, hIn]
        · rw [hReal', hViewR, hReal]
          by_cases hIn : addr ≤ cap <;> simp [replayOutputCells, hIn]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderReplay_registers (s : ArithmeticState) (ticks : ℕ) :
    let t := (arithmeticStep expanderOutputLogCode)^[ticks] s
    (∀ j ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 32, 33, 35] : List ℕ), t.nr j = s.nr j) ∧
    (∀ j, j ≠ 7 → t.rr j = s.rr j) := by
  constructor
  · intro j hJ
    apply arithmeticRegister_frame expanderOutputLogCode false j _ s ticks
    intro op hOp hWritten
    have hMapped := List.mem_map_of_mem (f := writtenRegister) hOp
    rw [hWritten] at hMapped
    exact hJ (by
      simp [expanderOutputLogCode, outputReplayEntry, outputReplayBack,
        expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, schedulerQuotientCode,
        expanderRecordAddressSetup, expanderOutputCellCode, contextAddressCode, relocateBranch,
        writtenRegister] at hMapped ⊢
      tauto)
  · intro j hJ
    apply arithmeticRegister_frame expanderOutputLogCode true j _ s ticks
    intro op hOp hWritten
    have hMapped := List.mem_map_of_mem (f := writtenRegister) hOp
    rw [hWritten] at hMapped
    exact hJ (by
      simpa [expanderOutputLogCode, outputReplayEntry, outputReplayBack,
        expanderOutputRecordCode, expanderRecordPrefix, expanderRecordGate, schedulerQuotientCode,
        expanderRecordAddressSetup, expanderOutputCellCode, contextAddressCode, relocateBranch,
        writtenRegister] using hMapped)

/-- Turn the compiler's store log segment into the input of the output
replay loop, with the cursor at the start of that segment. -/
theorem expanderReplayLog_ready (before s : ArithmeticState) (log : List (Bool × ℕ))
    (hLog : ChildLogSegment before s log) (hBits : s.nr 2 = before.nr 2)
    (hBase : s.nr 56 = before.nr 56)
    (hCursor : s.nr 35 = before.nr 40) (hConfigured : ChildLogConfigured s) :
    s.nr 40 = s.nr 35 + log.length * s.nr 41 ∧
      s.nr 56 ≤ s.nr 35 ∧
      (∀ i (hi : i < log.length), s.nm (s.nr 35 + i * s.nr 41) = encodeLoggedStore log[i]) := by
  obtain ⟨first, hFirst, hLast, hRecords⟩ := hLog
  have hPtr : s.nr 35 = ledgerLogAddress (s.nr 2) (s.nr 56) first := by
    rw [hCursor, hFirst, hBits, hBase]
  have address (i : ℕ) :
      s.nr 35 + i * s.nr 41 = ledgerLogAddress (s.nr 2) (s.nr 56) (first + i) := by
    rw [hPtr, hConfigured.stride]
    unfold ledgerLogAddress contextAddress
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [address, hBits, hBase]
    exact hLast
  · rw [hPtr]
    have hPow : 0 < (2 : ℕ) ^ s.nr 2 := by positivity
    unfold ledgerLogAddress contextAddress
    have hScale := Nat.le_mul_of_pos_right (s.nr 56 + 8 * first + 5) hPow
    omega
  · intro i hi
    rw [address, hBits, hBase]
    exact hRecords ⟨i, hi⟩

/-- The charged replay reaches the outer yield with exactly the
checkpoint produced by the child. Replaying a continuing phase costs
only the number of recorded stores times the address overhead. -/
theorem expanderReplayPublish_ready (pre suffix : OnlineProgram) (n m T bits capacity pc : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (childBefore : ArithmeticState) (log : List (Bool × ℕ))
    (hPC : s.machine.pc = 0) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hTrace : ChildStoreTrace childBefore log (activeChildState s.machine pc))
    (hNat : ∀ a ≤ 3 * capacity, s.machine.nm a = childBefore.nm a)
    (hReal : ∀ a ≤ 3 * capacity, s.machine.rm a = childBefore.rm a)
    (hOutput : (activeChildState s.machine pc).nm 0 ≤ capacity)
    (hStride : 0 < s.machine.nr 41) (hEnd : s.machine.nr 40 = s.machine.nr 35 + log.length * s.machine.nr 41)
    (hLog : ∀ i (hi : i < log.length),
      s.machine.nm (s.machine.nr 35 + i * s.machine.nr 41) = encodeLoggedStore log[i])
    (hStart : s.machine.nr 56 ≤ s.machine.nr 35) (hCap : s.machine.nr 36 = 2 * (3 * capacity) + 1)
    (hDecode : s.machine.nr 37 = bits) (hBits : 3 * capacity < 2 ^ bits)
    (hRegion : 3 * capacity < s.machine.nr 56) :
    let P := embedCoreBlock pre expanderOutputLogCode (.yield :: suffix)
    let start := {s with machine := shiftPC pre.length s.machine}
    ∃ ticks ≤ 1 + log.length * (26 + bits * (11 + 4 * bits) + 4 * s.machine.nr 2),
      let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] start
      t.machine.pc = pre.length + 42 ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      readOutput t.machine = readOutput (activeChildState s.machine pc) ∧
      (∀ a ≤ 3 * capacity, t.machine.nm a = (activeChildState s.machine pc).nm a ∧
        t.machine.rm a = (activeChildState s.machine pc).rm a) ∧
      (∀ a > 3 * capacity, t.machine.nm a = s.machine.nm a ∧ t.machine.rm a = s.machine.rm a) ∧
      (∀ j ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 32, 33, 35] : List ℕ),
        t.machine.nr j = s.machine.nr j) ∧
      (∀ current, activeChildState t.machine current = activeChildState s.machine current) := by
  obtain ⟨ticks, hTicks, hRaw⟩ := expanderOutputLog_correct s.machine pc (3 * capacity) log
    hPC hLive hStride hEnd hLog hStart hCap (by rwa [hDecode]) hRegion
  rw [hDecode] at hTicks
  let u := (arithmeticStep expanderOutputLogCode)^[ticks] s.machine
  obtain ⟨hEndPC, hActive, _, _, hNm, hRm⟩ := hRaw
  obtain ⟨hMatches, hOut⟩ := expanderReplayedOutput_correct childBefore (activeChildState s.machine pc)
    s.machine log capacity hTrace hNat hReal hOutput
  have hEq : readOutput u = readOutput (activeChildState s.machine pc) := by
    change (readOutput {s.machine with
      nm := replayOutputCells s.machine.nm (activeChildState s.machine pc).nm
        ((log.map Prod.snd).filter (· ≤ 3 * capacity))
      rm := replayOutputCells s.machine.rm (activeChildState s.machine pc).rm
        ((log.map Prod.snd).filter (· ≤ 3 * capacity))}) = _ at hOut
    have same := congrArg₂ (fun nm rm => readOutput ({nm := nm, rm := rm} : ArithmeticState)) hNm hRm
    exact same.trans hOut
  have hMounted := embedCoreBlock_liveRun pre expanderOutputLogCode (.yield :: suffix)
    n m 0 T eps G true S tape s ticks hDone hActive
  obtain ⟨hNR, hRR⟩ := expanderReplay_registers s.machine ticks
  have hOutside (a : ℕ) (ha : 3 * capacity < a) : u.nm a = s.machine.nm a ∧ u.rm a = s.machine.rm a := by
    have no : a ∉ ((log.map Prod.snd).filter (· ≤ 3 * capacity)) := by
      intro inside
      exact (Nat.not_le_of_gt ha) (by simpa using (List.mem_filter.mp inside).2)
    rw [hNm, hRm, replayOutputCells_apply, replayOutputCells_apply, if_neg no, if_neg no]
    exact ⟨rfl, rfl⟩
  refine ⟨ticks, hTicks, ?_⟩
  dsimp only
  rw [hMounted]
  refine ⟨congrArg (pre.length + ·) hEndPC, hActive, rfl, hEq, ?_, hOutside, hNR, ?_⟩
  · intro a ha
    have h := hMatches a ha
    exact ⟨(congrFun hNm a).trans h.1, (congrFun hRm a).trans h.2⟩
  · intro current
    apply expanderActiveChildState_frame current
    · exact hNR 1 (by decide)
    · exact hNR 2 (by decide)
    · exact hNR 56 (by decide)
    · exact hActive.trans hLive.symm
    · intro j hj
      exact ⟨hNR j (by simp; omega), hRR j (by omega)⟩
    · intro a ha
      exact hOutside a (hRegion.trans_le ha)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPrepare_registers (s : ArithmeticState) (ticks : ℕ) :
    let u := (arithmeticStep expanderPrepareReplayCode)^[ticks] s
    (∀ j ∉ ([0, 3, 4, 5, 6, 8, 35, 36, 37] : List ℕ), u.nr j = s.nr j) ∧ u.rr = s.rr := by
  constructor
  · intro j hj
    apply arithmeticRegister_frame expanderPrepareReplayCode false j _ s ticks
    intro op mem written
    have value := List.mem_map_of_mem (f := writtenRegister) mem
    rw [written] at value
    exact hj (by
      simp [expanderPrepareReplayCode, prepareReplayControl, expanderContextZeroAddressCode,
        contextAddressCode, relocateBranch, writtenRegister] at value ⊢
      tauto)
  · funext j
    apply arithmeticRegister_frame expanderPrepareReplayCode true j _ s ticks
    intro op mem written
    have value := List.mem_map_of_mem (f := writtenRegister) mem
    rw [written] at value
    simp [expanderPrepareReplayCode, prepareReplayControl, expanderContextZeroAddressCode,
      contextAddressCode, relocateBranch, writtenRegister] at value

/-- Move the callback's log cursor to the start and install the replay
address bounds, preserving the virtual checkpoint. -/
theorem expanderCoordinator_prepareRouted (D q K n m T slots : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).replay)
    (hDone : s.done = false) (hLive : s.machine.halted = false) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let ticks := 4 * s.machine.nr 2 + 16
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := ((routed^[ticks]) (s, tapes)).1
    ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.replay + expanderPrepareReplayCode.length ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      t.machine.nr 35 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0 ∧
      t.machine.nr 36 = 2 * (3 * s.machine.nr 61) + 1 ∧ t.machine.nr 37 = s.machine.nr 2 + 2 ∧
      t.machine.nr 40 = s.machine.nr 40 ∧ t.machine.nr 41 = s.machine.nr 41 ∧
      t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j ∉ ([0, 3, 4, 5, 6, 8, 35, 36, 37] : List ℕ), t.machine.nr j = s.machine.nr j) ∧
      (∀ pc, activeChildState t.machine pc = activeChildState s.machine pc) ∧
      ∀ i < ticks, ((routed^[i]) (s, tapes)).1.machine.pc < A.replay + expanderPrepareReplayCode.length := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  let ticks := 4 * s.machine.nr 2 + 16
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  obtain ⟨front, rest, hFront, hCode⟩ := expanderCoordinator_replayLayout D q K
  change front.length = A.replay at hFront
  let suffix := expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode ++ (.yield :: rest)
  have hMount : P = embedCoreBlock front expanderPrepareReplayCode suffix := by
    change expanderCoordinatorProgram D q K = _
    rw [hCode]
    simp only [embedCoreBlock, suffix, expanderCoreAt, hFront, List.append_assoc] <;> rfl
  let raw := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep expanderPrepareReplayCode)^[ticks] raw.machine
  obtain ⟨uPC, live, logBase, cap, depth, logEnd, stride, base, slot, bits, nm, rm⟩ :=
    expanderPrepareReplay_correct raw.machine rfl hLive
  have hShift : {raw with machine := shiftPC front.length raw.machine} = s := by
    change s.machine.pc = A.replay at hPC
    simp only [raw, shiftPC, Nat.add_zero, hFront, ← hPC]
  let pad : OnlineProgram := List.replicate front.length (.core .halt)
  let body := expanderCoreAt A.replay expanderPrepareReplayCode
  let short := pad ++ body
  have padLen : pad.length = front.length := List.length_replicate
  have hShort : embedCoreBlock pad expanderPrepareReplayCode [] = short := by
    simp only [embedCoreBlock, short, body, expanderCoreAt, padLen, hFront, List.append_nil]
  have hFull : P = front ++ body ++ suffix := by
    rw [hMount]
    simp only [embedCoreBlock, body, expanderCoreAt, hFront, List.append_assoc]
  have hRun := embedCoreBlock_liveRun pad expanderPrepareReplayCode []
    n m 0 T eps G true S tape raw ticks hDone live
  rw [hShort, padLen, hShift] at hRun
  have count : ((onlineStep short n m 0 T eps G true S tape)^[ticks] s).history.2.2.length =
      s.history.2.2.length := by rw [hRun]
  have route := expander_routed_no_draw slots short n m T eps G S s tapes ticks count
  let advance (R : OnlineProgram) u x := onlineStep R n m 0 T eps G true S (fun _ => x) u
  let routed (R : OnlineProgram) := optionalSchedulerDraw (schedulerDrawStates R) (advance R)
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  have shortDone : ((routed short)^[ticks] (s, tapes)).1.done = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route, hRun]
    exact hDone
  have shortLive : ((routed short)^[ticks] (s, tapes)).1.machine.halted = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route, hRun]
    exact live
  obtain ⟨same, inside⟩ := expanderRouted_interval front body suffix slots n m T ticks eps G true S
    (s, tapes) shortDone shortLive
  have compare (i : ℕ) (hi : i ≤ ticks) :
      ((routed P)^[i]) (s, tapes) = ((routed short)^[i]) (s, tapes) := by
    rw [hFull]
    exact same i hi
  dsimp only at route ⊢
  change ((routed P)^[ticks] (s, tapes)).2 = tapes ∧ _
  rw [compare ticks le_rfl, route, hRun]
  have hEnd : (shiftPC front.length u).pc = A.replay + expanderPrepareReplayCode.length := by
    change front.length + u.pc = _
    rw [hFront, show u.pc = 19 from uPC] <;> rfl
  obtain ⟨hRegs, hRRegs⟩ := expanderPrepare_registers raw.machine ticks
  refine ⟨rfl, hEnd, live, rfl, logBase, cap, depth, logEnd, stride, base, slot, bits, nm, rm, hRegs, ?_, ?_⟩
  · intro pc
    exact expanderActiveChildState_frame pc slot bits base (live.trans hLive.symm)
      (fun j high => ⟨hRegs j (by simp; omega), congrFun hRRegs j⟩)
      (fun i _ => ⟨congrFun nm i, congrFun rm i⟩)
  · intro i hi
    change ((routed P)^[i] (s, tapes)).1.machine.pc < _
    rw [compare i hi.le]
    have bound := (inside i hi).2
    change ((routed short)^[i] (s, tapes)).1.machine.pc < front.length + body.length at bound
    have endAddress : front.length + body.length =
        (expanderCoordinatorAddresses D q K).replay + expanderPrepareReplayCode.length := by
      rw [hFront]
      simp only [body, expanderCoreAt, List.length_map, A]
    rwa [endAddress] at bound

/-- The linked replay reaches the real coordinator yield and restores
its output memory from the virtual checkpoint's store trace. -/
theorem expanderCoordinator_replayRouted (D q K n m T slots bits capacity pc : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (childBefore : ArithmeticState) (log : List (Bool × ℕ))
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).replay + expanderPrepareReplayCode.length)
    (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hTrace : ChildStoreTrace childBefore log (activeChildState s.machine pc))
    (hNat : ∀ a ≤ 3 * capacity, s.machine.nm a = childBefore.nm a)
    (hReal : ∀ a ≤ 3 * capacity, s.machine.rm a = childBefore.rm a)
    (hOutput : (activeChildState s.machine pc).nm 0 ≤ capacity)
    (hStride : 0 < s.machine.nr 41) (hEnd : s.machine.nr 40 = s.machine.nr 35 + log.length * s.machine.nr 41)
    (hLog : ∀ i (hi : i < log.length), s.machine.nm (s.machine.nr 35 + i * s.machine.nr 41) = encodeLoggedStore log[i])
    (hStart : s.machine.nr 56 ≤ s.machine.nr 35) (hCap : s.machine.nr 36 = 2 * (3 * capacity) + 1)
    (hDecode : s.machine.nr 37 = bits) (hBits : 3 * capacity < 2 ^ bits)
    (hRegion : 3 * capacity < s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    ∃ ticks ≤ 1 + log.length * (26 + bits * (11 + 4 * bits) + 4 * s.machine.nr 2),
      let t := ((routed^[ticks]) (s, tapes)).1
      ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.publication ∧ t.machine.halted = false ∧
      t = {s with machine := t.machine, work := s.work + ticks} ∧
      readOutput t.machine = readOutput (activeChildState s.machine pc) ∧
      (∀ a ≤ 3 * capacity, t.machine.nm a = (activeChildState s.machine pc).nm a ∧
        t.machine.rm a = (activeChildState s.machine pc).rm a) ∧
      (∀ a > 3 * capacity, t.machine.nm a = s.machine.nm a ∧ t.machine.rm a = s.machine.rm a) ∧
      (∀ j ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 32, 33, 35] : List ℕ),
        t.machine.nr j = s.machine.nr j) ∧
      (∀ current, activeChildState t.machine current = activeChildState s.machine current) ∧
      ∀ i < ticks, (((routed^[i]) (s, tapes)).1.machine.pc) < A.publication + 1 := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  obtain ⟨front, rest, hFront, hCode⟩ := expanderCoordinator_replayLayout D q K
  change front.length = A.replay at hFront
  let pre := front ++ expanderCoreAt A.replay expanderPrepareReplayCode
  have preLen : pre.length = A.replay + expanderPrepareReplayCode.length := by
    simp only [pre, expanderCoreAt, List.length_append, List.length_map, hFront]
  have hMount : P = embedCoreBlock pre expanderOutputLogCode (.yield :: rest) := by
    change expanderCoordinatorProgram D q K = _
    rw [hCode]
    unfold embedCoreBlock
    rw [preLen]
    simp only [pre, expanderCoreAt, List.append_assoc] <;> rfl
  let raw := {s with machine := {s.machine with pc := 0}}
  have hShift : {raw with machine := shiftPC pre.length raw.machine} = s := by
    change s.machine.pc = A.replay + expanderPrepareReplayCode.length at hPC
    simp only [raw, shiftPC, Nat.add_zero, preLen, ← hPC]
  let pad : OnlineProgram := List.replicate pre.length (.core .halt)
  let body := expanderCoreAt pre.length expanderOutputLogCode ++ [.yield]
  let short := pad ++ body
  have padLen : pad.length = pre.length := List.length_replicate
  have hShort : embedCoreBlock pad expanderOutputLogCode [.yield] = short := by
    simp only [embedCoreBlock, short, body, expanderCoreAt, padLen, List.append_assoc]
  have hFull : P = pre ++ body ++ rest := by
    rw [hMount]
    simp only [embedCoreBlock, body, expanderCoreAt, List.cons_append, List.nil_append, List.append_assoc]
  obtain ⟨ticks, cost, rawRun⟩ := expanderReplayPublish_ready pad [] n m T bits capacity pc eps G S
    tape raw childBefore log rfl hLive hDone hTrace hNat hReal hOutput hStride hEnd hLog hStart hCap
    hDecode hBits hRegion
  dsimp only at rawRun
  rw [hShort, padLen, hShift] at rawRun
  obtain ⟨outPC, outLive, state, output, copied, outside, regs, view⟩ := rawRun
  have count := congrArg (fun u : InteractionState => u.history.2.2.length) state
  have route := expander_routed_no_draw slots short n m T eps G S s tapes ticks count
  let advance (R : OnlineProgram) u x := onlineStep R n m 0 T eps G true S (fun _ => x) u
  let routed (R : OnlineProgram) := optionalSchedulerDraw (schedulerDrawStates R) (advance R)
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  have shortDone : (((routed short)^[ticks]) (s, tapes)).1.done = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route]
    exact (congrArg InteractionState.done state).trans hDone
  have shortLive : (((routed short)^[ticks]) (s, tapes)).1.machine.halted = false := by
    rw [show (routed short)^[ticks] (s, tapes) = _ from route]
    exact outLive
  obtain ⟨same, inside⟩ := expanderRouted_interval pre body rest slots n m T ticks eps G true S
    (s, tapes) shortDone shortLive
  have compare (i : ℕ) (hi : i ≤ ticks) :
      ((routed P)^[i]) (s, tapes) = ((routed short)^[i]) (s, tapes) := by
    rw [hFull]
    exact same i hi
  refine ⟨ticks, cost, ?_⟩
  dsimp only at route ⊢
  rw [show (routed P)^[ticks] (s, tapes) = _ from compare ticks le_rfl, route]
  have hPublication : A.publication = pre.length + 42 := by
    rw [preLen]
    unfold A expanderCoordinatorAddresses
    rfl
  refine ⟨rfl, outPC.trans hPublication.symm, outLive, state, output, copied, outside, regs, view, ?_⟩
  intro i hi
  change (((routed P)^[i]) (s, tapes)).1.machine.pc < A.publication + 1
  rw [compare i hi.le, hPublication]
  have hBody : body.length = 43 := rfl
  simpa only [hBody, Nat.add_assoc] using (inside i hi).2

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Replay a complete child activation from the coordinator entry. The
store log is based at record zero and the outer output region matches
the child's state before this activation. -/
theorem expanderCoordinator_replayCheckpoint (D q K n m T slots pc : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (before childBefore : ArithmeticState) (log : List (Bool × ℕ))
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).replay)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (hSegment : ChildLogSegment before s.machine log)
    (bitBefore : s.machine.nr 2 = before.nr 2)
    (baseBefore : s.machine.nr 56 = before.nr 56)
    (hLogStart : before.nr 40 = ledgerLogAddress (before.nr 2) (before.nr 56) 0)
    (hConfigured : ChildLogConfigured s.machine)
    (hTrace : ChildStoreTrace childBefore log (activeChildState s.machine pc))
    (hNat : ∀ a ≤ 3 * s.machine.nr 61, s.machine.nm a = childBefore.nm a)
    (hReal : ∀ a ≤ 3 * s.machine.nr 61, s.machine.rm a = childBefore.rm a)
    (hOutput : (activeChildState s.machine pc).nm 0 ≤ s.machine.nr 61)
    (hCapacity : 3 * s.machine.nr 61 < 2 ^ (s.machine.nr 2 + 2))
    (hRegion : 3 * s.machine.nr 61 < s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let bits := s.machine.nr 2
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    ∃ ticks ≤ (4 * bits + 16) + (1 + log.length * (26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits)),
      let t := ((routed^[ticks]) (s, tapes)).1
      ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.publication ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      readOutput t.machine = readOutput (activeChildState s.machine pc) ∧
      (∀ a ≤ 3 * s.machine.nr 61, t.machine.nm a = (activeChildState s.machine pc).nm a ∧
        t.machine.rm a = (activeChildState s.machine pc).rm a) ∧
      (∀ a > 3 * s.machine.nr 61, t.machine.nm a = s.machine.nm a ∧ t.machine.rm a = s.machine.rm a) ∧
      (∀ current, activeChildState t.machine current = activeChildState s.machine current) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ j = 41 ∨ j = 54 ∨ 56 ≤ j ∧ j < 64 →
        t.machine.nr j = s.machine.nr j) ∧
      ∀ i < ticks, ((routed^[i]) (s, tapes)).1.machine.pc < A.publication + 1 := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let prepareTicks := 4 * s.machine.nr 2 + 16
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun u => popActivationTape (schedulerActiveSlot slots u))
  let ready := (routed^[prepareTicks] (s, tapes)).1
  obtain ⟨sameTape, readyPC, readyLive, readyState, logBase, cap, decode, logEnd, stride, base,
    slot, bits, nm, rm, registers, view, prepareRange⟩ := expanderCoordinator_prepareRouted D q K n m T slots eps G S s tapes
      hPC hDone hLive
  change ready.machine.nr 2 = s.machine.nr 2 at bits
  change ready.machine.nr 56 = s.machine.nr 56 at base
  change ready.machine.nm = s.machine.nm at nm
  change ready.machine.rm = s.machine.rm at rm
  change ready = {s with machine := ready.machine, work := s.work + prepareTicks} at readyState
  change ∀ i, activeChildState ready.machine i = activeChildState s.machine i at view
  have readySegment : ChildLogSegment before ready.machine log := by
    obtain ⟨first, hFirst, hLast, cells⟩ := hSegment
    exact ⟨first, hFirst, logEnd.trans hLast, by simpa only [nm] using cells⟩
  -- The log checker only uses the protected bit count and arena address.
  have cursor : ready.machine.nr 35 = before.nr 40 := by
    rw [hLogStart, ← bitBefore, ← baseBefore]
    exact logBase
  change ready.machine.nr 41 = s.machine.nr 41 at stride
  have hReadyLog : ChildLogConfigured ready.machine := by
    obtain ⟨start, atStart⟩ := hConfigured.cursor
    refine ⟨?_, ?_, ⟨start, ?_⟩⟩
    · rw [show ready.machine.nr 1 = s.machine.nr 1 from slot]
      exact hConfigured.active
    · rw [stride, bits]
      exact hConfigured.stride
    · rw [show ready.machine.nr 40 = s.machine.nr 40 from logEnd, bits, base]
      exact atStart
  obtain ⟨endAddress, hStart, hCells⟩ :=
    expanderReplayLog_ready before ready.machine log readySegment (bits.trans bitBefore)
      (base.trans baseBefore) cursor hReadyLog
  have hReadyDone := (congrArg InteractionState.done readyState).trans hDone
  have hStride : 0 < ready.machine.nr 41 := by rw [hReadyLog.stride]; positivity
  obtain ⟨replayTicks, replayCost, replay⟩ := expanderCoordinator_replayRouted D q K n m T slots
    (s.machine.nr 2 + 2) (s.machine.nr 61) pc eps G S ready tapes childBefore log
    readyPC readyLive hReadyDone (by rwa [view pc]) (by simpa only [nm]) (by simpa only [rm])
    (by rwa [view pc]) hStride endAddress hCells hStart cap decode hCapacity (by rwa [base])
  refine ⟨replayTicks + prepareTicks, ?_, ?_⟩
  · change replayTicks + prepareTicks ≤ _
    rw [bits] at replayCost
    omega
  · dsimp only
    rw [Function.iterate_add_apply]
    change (routed^[replayTicks] (routed^[prepareTicks] (s, tapes))).2 = _ ∧ _
    have mounted : routed^[prepareTicks] (s, tapes) = (ready, tapes) := Prod.ext rfl sameTape
    rw [mounted]
    obtain ⟨outTape, outPC, outLive, outState, output, copied, outside, outRegs, outView, replayRange⟩ := replay
    refine ⟨outTape, outPC, outLive, ?_, output.trans (congrArg readOutput (view pc)), ?_, ?_, ?_, ?_, ?_⟩
    · let out := (routed^[replayTicks] (ready, tapes)).1
      refine outState.trans ?_
      have shift := congrArg (fun u : InteractionState =>
        {u with machine := out.machine, work := u.work + replayTicks}) readyState
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using shift
    · intro i hi
      simpa only [view pc] using copied i hi
    · intro i hi
      exact ⟨(outside i hi).1.trans (congrFun nm i), (outside i hi).2.trans (congrFun rm i)⟩
    · intro i
      exact (outView i).trans (view i)
    · intro j hj
      exact (outRegs j (by simp; omega)).trans (registers j (by simp; omega))
    · intro i hi
      change (routed^[i] (s, tapes)).1.machine.pc < A.publication + 1
      by_cases before : i < prepareTicks
      · have upper : A.publication = A.replay + expanderPrepareReplayCode.length + 42 := by
          unfold A expanderCoordinatorAddresses
          rfl
        have hRange : (routed^[i] (s, tapes)).1.machine.pc < A.replay + expanderPrepareReplayCode.length :=
          prepareRange i before
        omega
      · let j := i - prepareTicks
        have sums : i = j + prepareTicks := by dsimp only [j]; omega
        have hJ : j < replayTicks := by omega
        rw [sums, Function.iterate_add_apply, mounted]
        exact replayRange j hJ

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Suspending a child's yield changes its program counter, but leaves
its output memory available to the coordinator's store-log replay. -/
theorem expanderPrivateCheckpoint_memory (P : OnlineProgram) (n m b T : ℕ)
    (eta : ℝ) (G : Graph) (dec : Bool) (tape : BucketTape) (v : InteractionState)
    (hDone : v.done = false) (hLive : v.machine.halted = false)
    (hYield : P[v.machine.pc]? = some .yield) :
    (pausedYield P n m b T eta G dec tape v).machine =
      {v.machine with pc := v.machine.pc + 1} := by
  simp [pausedYield, onlineStep, hDone, hLive, hYield, deliver_empty_message]

theorem expanderCheckpointView_replay (P : OnlineProgram) (n m b T : ℕ)
    (eta : ℝ) (G : Graph) (dec : Bool) (tape : BucketTape) (v : InteractionState)
    (s before : ArithmeticState) (log : List (Bool × ℕ))
    (hDone : v.done = false) (hLive : v.machine.halted = false)
    (hYield : P[v.machine.pc]? = some .yield)
    (hView : activeChildState s (v.machine.pc + 1) = (pausedYield P n m b T eta G dec tape v).machine)
    (hTrace : ChildStoreTrace before log v.machine) :
    ChildStoreTrace before log (activeChildState s (v.machine.pc + 1)) ∧
      readOutput (activeChildState s (v.machine.pc + 1)) = readOutput v.machine := by
  rw [hView, expanderPrivateCheckpoint_memory P n m b T eta G dec tape v hDone hLive hYield]
  refine ⟨?_, rfl⟩
  let q := {v.machine with pc := v.machine.pc + 1}
  have hTail : ChildStoreTrace v.machine [] q :=
    .noStore (s := v.machine) (u := q) rfl rfl (.nil q)
  simpa only [List.append_nil] using hTrace.append hTail

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Once dispatch chooses replay, copy the continued child's pending
snapshot to the real public output buffer. Reuse the complete log replay
and the existing equality between a private yield and its paused view. -/
theorem expanderCoordinator_replayContinued (D q K n m T slots cT : ℕ) (eps eta : ℝ)
    (G birth : Graph) (S : Strategy) (child : OnlineProgram) (tape : BucketTape)
    (tapes : Fin (slots + 1) → BucketTape) (s v : InteractionState)
    (mounted childBefore : ArithmeticState) (stores : List (Bool × ℕ))
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).replay)
    (hDone : s.done = false) (hLive : s.machine.halted = false)
    (vDone : v.done = false) (vLive : v.machine.halted = false)
    (vYield : child[v.machine.pc]? = some .yield)
    (hView : activeChildState s.machine (v.machine.pc + 1) =
      (pausedYield child n birth.length 0 cT eta birth true tape v).machine)
    (hLog : ChildLogConfigured s.machine)
    (hBitsBefore : s.machine.nr 2 = mounted.nr 2)
    (hBaseBefore : s.machine.nr 56 = mounted.nr 56)
    (hSegment : ChildLogSegment mounted s.machine stores)
    (hStart : mounted.nr 40 = ledgerLogAddress (mounted.nr 2) (mounted.nr 56) 0)
    (hTrace : ChildStoreTrace childBefore stores v.machine)
    (hLow : ∀ i ≤ 3 * s.machine.nr 61, s.machine.nm i = childBefore.nm i ∧ s.machine.rm i = childBefore.rm i)
    (hCount : (readOutput v.machine).length ≤ s.machine.nr 61)
    (hBits : 3 * s.machine.nr 61 < 2 ^ (s.machine.nr 2 + 2))
    (hBase : 3 * s.machine.nr 61 < s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    ∃ ticks ≤ (4 * s.machine.nr 2 + 16) +
        (1 + stores.length * (26 + (s.machine.nr 2 + 2) * (11 + 4 * (s.machine.nr 2 + 2)) + 4 * s.machine.nr 2)),
      let t := ((routed^[ticks]) (s, tapes)).1
      ((routed^[ticks]) (s, tapes)).2 = tapes ∧ t.machine.pc = A.publication ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + ticks} ∧
      readOutput t.machine = readOutput v.machine ∧
      (∀ i ≤ 3 * s.machine.nr 61, t.machine.nm i = v.machine.nm i ∧ t.machine.rm i = v.machine.rm i) ∧
      (activeChildState t.machine (v.machine.pc + 1) =
        (pausedYield child n birth.length 0 cT eta birth true tape v).machine) ∧
      (∀ i > 3 * s.machine.nr 61, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ j = 41 ∨ j = 54 ∨ 56 ≤ j ∧ j < 64 →
        t.machine.nr j = s.machine.nr j) ∧
      ∀ i < ticks, ((routed^[i]) (s, tapes)).1.machine.pc < A.publication + 1 := by
  obtain ⟨trace, output⟩ := expanderCheckpointView_replay child n birth.length 0 cT eta birth true tape
    v s.machine childBefore stores vDone vLive vYield hView hTrace
  have count : (activeChildState s.machine (v.machine.pc + 1)).nm 0 ≤ s.machine.nr 61 := by
    rw [← output] at hCount
    simpa only [readOutput, List.length_map, List.length_range] using hCount
  obtain ⟨ticks, time, tapesAfter, pc, live, state, exactOutput, low, outside, view, regs, within⟩ :=
    expanderCoordinator_replayCheckpoint D q K n m T slots (v.machine.pc + 1) eps G S s tapes
      mounted childBefore stores hPC hDone hLive hSegment hBitsBefore hBaseBefore hStart hLog trace
      (fun i hi => (hLow i hi).1) (fun i hi => (hLow i hi).2) count hBits hBase
  refine ⟨ticks, time, tapesAfter, pc, live, state, exactOutput.trans output, ?_, (view _).trans hView,
    outside, regs, within⟩
  have memory := expanderPrivateCheckpoint_memory child n birth.length 0 cT eta birth true tape
    v vDone vLive vYield
  simpa only [hView, memory] using low

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLogConfigured_afterChild {before after : ArithmeticState} {log : List (Bool × ℕ)}
    (hBefore : ChildLogConfigured before) (frame : ChildRunFrame before after)
    (segment : ChildLogSegment before after log) : ChildLogConfigured after := by
  have slot := frame.control 1 (by decide)
  have bits := frame.control 2 (by decide)
  have floor := frame.control 56 (by decide)
  have stride := frame.control 41 (by decide)
  obtain ⟨first, _, endpoint, _⟩ := segment
  refine ⟨?_, ?_, ⟨first + log.length, ?_⟩⟩
  · rw [slot]
    exact hBefore.active
  · rw [stride, bits]
    exact hBefore.stride
  · simpa only [bits, floor] using endpoint

theorem expanderReplayCapacity (m capacity : ℕ) (hCap : capacity ≤ m) :
    3 * capacity < 2 ^ (capacityBits (max 2 m) + 2) := by
  have hBits := capacity_lt_two_pow_bits (max 2 m)
  have lt : capacity < 2 ^ capacityBits (max 2 m) := hCap.trans_lt ((le_max_right 2 m).trans_lt hBits)
  rw [pow_add]
  norm_num
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Only the saved continuation and the initial/update flag control the
callback. The clipped sampler keeps serving its exact storage phase. -/
theorem expanderCoordinator_callbackRouted (D q K n m T slots : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).sampledCallback)
    (hLive : s.machine.halted = false) (hDone : s.done = false) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let target := expanderCoordinatorClippedTarget D q K
    let direct := s.machine.nr 54 ≤ target
    let ticks := if direct then 2 else 4
    let destination := if direct ∨ s.machine.nr 63 = 0 then A.replay else A.dispatch
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s, tapes) =
      ({s with
        machine := {s.machine with
          pc := destination
          nr := Function.update s.machine.nr 8 (if direct then target else 0)}
        work := s.work + ticks}, tapes) := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let target := expanderCoordinatorClippedTarget D q K
  let direct := s.machine.nr 54 ≤ target
  let ticks := if direct then 2 else 4
  let destination := if direct ∨ s.machine.nr 63 = 0 then A.replay else A.dispatch
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot slots s)) s.history.2.2.length 0
  let next := onlineStep P n m 0 T eps G true S tape
  obtain ⟨front, rest, hFront, hCode⟩ := expanderCoordinator_callbackLayout D q K
  have fetch (i : ℕ) (hi : i < 4) :
      P[A.sampledCallback + i]? = (expanderCoordinatorCallbackCode D q K)[i]? := by
    have length : (expanderCoordinatorCallbackCode D q K).length = 4 := rfl
    change (expanderCoordinatorProgram D q K)[A.sampledCallback + i]? = _
    change front.length = A.sampledCallback at hFront
    rw [hCode, ← hFront, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
  change s.machine.pc = A.sampledCallback at hPC
  have f0 : P[A.sampledCallback]? = some (.core (.natConst 8 target)) := fetch 0 (by decide)
  have f1 : P[A.sampledCallback + 1]? =
      some (.core (.natBranch 54 8 A.replay (A.sampledCallback + 2))) := fetch 1 (by decide)
  have f2 : P[A.sampledCallback + 2]? = some (.core (.natConst 8 0)) := fetch 2 (by decide)
  have f3 : P[A.sampledCallback + 3]? =
      some (.core (.natBranch 63 8 A.replay A.dispatch)) := fetch 3 (by decide)
  let afterTwo := {s with
    machine := {s.machine with
      pc := if direct then A.replay else A.sampledCallback + 2
      nr := Function.update s.machine.nr 8 target}
    work := s.work + 2}
  have two : next^[2] s = afterTwo := by
    change next (next s) = afterTwo
    simp only [next, onlineStep, hDone, hLive, hPC, f0, f1, Bool.false_eq_true, or_self, if_false,
      onlineCoreCode, arithmeticStep, List.getElem?_map, Option.map_some, Function.update_self,
      Function.update_of_ne (show (54 : ℕ) ≠ 8 by decide), afterTwo, direct, Nat.add_assoc]
  let result := {s with
    machine := {s.machine with pc := destination, nr := Function.update s.machine.nr 8 (if direct then target else 0)}
    work := s.work + ticks}
  have run : next^[ticks] s = result := by
    by_cases hDirect : direct
    · simpa only [ticks, destination, result, hDirect, if_true, true_or, afterTwo] using two
    · change (next^[if direct then 2 else 4]) s = result
      rw [if_neg hDirect, show 4 = 2 + 2 from rfl, Function.iterate_add_apply, two]
      change next (next afterTwo) = result
      simp only [next, onlineStep, hDone, hLive, afterTwo, hDirect, if_false, Bool.false_eq_true,
        or_self, f2, f3, show A.sampledCallback + 2 + 1 = A.sampledCallback + 3 by omega,
        onlineCoreCode, arithmeticStep, List.getElem?_map, Option.map_some, Function.update_self,
        Function.update_idem, Function.update_of_ne (show (63 : ℕ) ≠ 8 by decide), Nat.le_zero,
        result, destination, ticks, false_or, Nat.add_assoc]
  have count : (next^[ticks] s).history.2.2.length = s.history.2.2.length := by
    rw [run]
  have route := expander_routed_no_draw slots P n m T eps G S s tapes ticks count
  dsimp only at route ⊢
  rw [route]
  exact congrArg (fun u => (u, tapes)) run

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Compile the child instructions, replay at most one store record per
instruction, and account for the coordinator's delivery and dispatch.
The dispatcher-table overhead depends only on the fixed program. -/
theorem expanderCheckpointWork (bits localWork stores dispatch : ℕ) (hStores : stores ≤ localWork) :
    (localWork * (4 * bits + 18) + 2) +
      (4 * bits + 16) +
      (1 + stores * (26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits)) +
      (8 * bits + 42) + dispatch ≤
    (100 + dispatch) * (bits + 2) ^ 2 * (localWork + 1) := by
  have loops :
      4 * bits + 18 + (26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits) ≤
        100 * (bits + 2) ^ 2 := by nlinarith
  have fixed : 2 + (4 * bits + 16) + 1 + (8 * bits + 42) ≤ 100 * (bits + 2) ^ 2 := by
    nlinarith
  let per := 26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits
  have hCopy := Nat.mul_le_mul_right per hStores
  have hDispatch : dispatch ≤ dispatch * (bits + 2) ^ 2 * (localWork + 1) := by
    have hPow : 1 ≤ (bits + 2) ^ 2 := Nat.succ_le_of_lt (by positivity)
    have hOne : 1 ≤ localWork + 1 := by omega
    calc
      _ = dispatch * 1 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hPow) hOne
  calc
    _ ≤ localWork * (4 * bits + 18 + per) +
        (2 + (4 * bits + 16) + 1 + (8 * bits + 42)) + dispatch := by
      rw [Nat.mul_add localWork (4 * bits + 18) per]
      dsimp only [per] at hCopy ⊢
      omega
    _ ≤ localWork * (100 * (bits + 2) ^ 2) + 100 * (bits + 2) ^ 2 +
          dispatch * (bits + 2) ^ 2 * (localWork + 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ loops) fixed) hDispatch
    _ = _ := by ring

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A restart happens only after losing at least half the starting edges.
The dense branch has at least as many starting edges as vertex labels. -/
theorem restartInitializationCharge {n before after : ℕ}
    (hDense : n ≤ before) (hHalf : 2 * after ≤ before) :
    n + after ≤ 3 * (before - after) := by omega

/-- The one unit of slack in each local update budget stays amortized:
each restart follows at least one deletion. -/
theorem phaseUpdateSlackBound (updates : List ℕ) (prefixUpdates : ℕ)
    (hUpdates : updates.sum ≤ prefixUpdates) (hPhases : updates.length ≤ prefixUpdates + 1) :
    (updates.map (· + 1)).sum ≤ 2 * prefixUpdates + 1 := by
  have hSum (items : List ℕ) : (items.map (· + 1)).sum = items.sum + items.length := by
    induction items with
    | nil => rfl
    | cons head tail ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hSum]
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderRestartInitialization_with_slack {n before live : ℕ}
    (hBefore : 0 < before) (hDense : n ≤ before) (hHalf : 2 * live ≤ before) :
    n + live + 1 ≤ 4 * (before - live) := by
  have charged := restartInitializationCharge hDense hHalf
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Replacement initialization includes one unit of work even for an
empty input. Each restart charges that term to its own deletion interval. -/
theorem expanderRestartInputs_prefix (n birth : ℕ) (restarts : List ℕ)
    (hPositive : (birth :: restarts).IsChain fun a _ => 0 < a)
    (hDense : (birth :: restarts).IsChain fun a _ => n ≤ a)
    (hHalf : (birth :: restarts).IsChain fun a b => 2 * b ≤ a) :
    let final := (birth :: restarts).getLast (by simp)
    final ≤ birth ∧ (restarts.map fun live => n + live + 1).sum ≤ 4 * (birth - final) := by
  induction restarts generalizing birth with
  | nil => simp
  | cons next rest ih =>
      obtain ⟨positive, positiveRest⟩ := List.isChain_cons_cons.mp hPositive
      obtain ⟨dense, denseRest⟩ := List.isChain_cons_cons.mp hDense
      obtain ⟨half, halfRest⟩ := List.isChain_cons_cons.mp hHalf
      have localBound := expanderRestartInitialization_with_slack positive dense half
      obtain ⟨finalBound, restBound⟩ := ih next positiveRest denseRest halfRest
      simp only [List.getLast_cons_cons, List.map_cons, List.sum_cons]
      constructor <;> omega

/-- An outer output's update charge combines the private update work,
all replacement initializations, and the coordinator's restart work. -/
theorem expanderPublishedPrefix_work (n birth updates : ℕ) (phases restarts : List ℕ)
    (hPositive : (birth :: restarts).IsChain fun a _ => 0 < a)
    (hDense : (birth :: restarts).IsChain fun a _ => n ≤ a)
    (hHalf : (birth :: restarts).IsChain fun a b => 2 * b ≤ a)
    (hDeleted : birth - (birth :: restarts).getLast (by simp) ≤ updates)
    (hPhaseUpdates : phases.sum ≤ updates) (hPhaseCount : phases.length ≤ updates + 1)
    (perUpdate perInit perRestart : ℝ)
    (hUpdate : 0 ≤ perUpdate) (hInit : 0 ≤ perInit) (hRestart : 0 ≤ perRestart)
    (updateWork initWork coordinatorWork : ℝ)
    (hUpdateWork : updateWork ≤ perUpdate * (((phases.map (· + 1)).sum : ℕ) : ℝ))
    (hInitWork : initWork ≤ perInit * ((restarts.map fun live => n + live + 1).sum : ℝ))
    (hCoordinatorWork : coordinatorWork ≤ perRestart * ((birth - (birth :: restarts).getLast (by simp) : ℕ) : ℝ)) :
    updateWork + initWork + coordinatorWork ≤
      (2 * perUpdate + 4 * perInit + perRestart) * ((updates : ℝ) + 1) := by
  let lost := birth - (birth :: restarts).getLast (by simp)
  have restartInputs := (expanderRestartInputs_prefix n birth restarts hPositive hDense hHalf).2
  have localUpdates := phaseUpdateSlackBound phases updates hPhaseUpdates hPhaseCount
  have hLost : (lost : ℝ) ≤ (updates : ℝ) := by exact_mod_cast hDeleted
  have hU : (((phases.map (· + 1)).sum : ℕ) : ℝ) ≤ 2 * (updates : ℝ) + 1 := by exact_mod_cast localUpdates
  have hI : ((restarts.map fun live => n + live + 1).sum : ℝ) ≤ 4 * (lost : ℝ) := by
    exact_mod_cast restartInputs
  have workU := hUpdateWork.trans (mul_le_mul_of_nonneg_left hU hUpdate)
  have workI := hInitWork.trans (mul_le_mul_of_nonneg_left
    (hI.trans (mul_le_mul_of_nonneg_left hLost (by norm_num))) hInit)
  have workR := hCoordinatorWork.trans (mul_le_mul_of_nonneg_left hLost hRestart)
  nlinarith only [workU, workI, workR, hUpdate, hInit, hRestart]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Charge the local continuation instructions together with the
previous virtual yield. This makes the private work increments telescope
even if an individual sampler update is expensive. -/
theorem expanderLoop_continuationCharge
    (bits localWork stores receive compute decide publish dispatch : ℕ)
    (stored : stores ≤ localWork)
    (who : receive ≤ 1 + ((8 * bits + 25) + 8) + dispatch)
    (run : compute ≤ localWork * (4 * bits + 18) + 2)
    (choose : decide ≤ 10)
    (replay : publish ≤ (4 * bits + 16) +
      (1 + stores * (26 + (bits + 2) * (11 + 4 * (bits + 2)) + 4 * bits))) :
    receive + compute + decide + publish + 1 ≤
      (100 + (dispatch + 3)) * (bits + 2) ^ 2 * (localWork + 1) := by
  apply le_trans _ (expanderCheckpointWork bits localWork stores (dispatch + 3) stored)
  omega

theorem ExpanderLifetimeClock.start (scale virtual physical : ℕ) :
    ExpanderLifetimeClock scale virtual physical virtual physical := by
  exact ⟨le_rfl, le_rfl, by simp⟩

theorem ExpanderLifetimeClock.advance
    {scale virtualStart publicStart virtualNow publicNow virtualDelta publicDelta : ℕ}
    (clock : ExpanderLifetimeClock scale virtualStart publicStart virtualNow publicNow)
    (step : publicDelta ≤ scale * virtualDelta) :
    ExpanderLifetimeClock scale virtualStart publicStart (virtualNow + virtualDelta) (publicNow + publicDelta) := by
  refine ⟨clock.virtualOrder.trans (Nat.le_add_right _ _), clock.publicOrder.trans (Nat.le_add_right _ _), ?_⟩
  have publicOrder := clock.publicOrder
  have virtualOrder := clock.virtualOrder
  have pv : publicNow + publicDelta - publicStart = (publicNow - publicStart) + publicDelta := by omega
  have vv : virtualNow + virtualDelta - virtualStart = (virtualNow - virtualStart) + virtualDelta := by omega
  rw [pv, vv, Nat.mul_add]
  exact Nat.add_le_add clock.charge step

/-- At a publication the work since the first snapshot consists of the
continuation work of all phases, replacement initialization, and the
coordinator's work at restarts. Every quantity refers to this prefix. -/
structure ExpanderLoopCharges (n initial updates firstWork work : ℕ)
    (perUpdate perInit perRestart : ℝ) where
  phaseUpdates : List ℕ
  replacementSizes : List ℕ
  updateWork : ℝ
  initWork : ℝ
  restartWork : ℝ
  work_le : (work : ℝ) - firstWork ≤ updateWork + initWork + restartWork
  positiveBirths : (initial :: replacementSizes).IsChain fun a _ => 0 < a
  denseBirths : (initial :: replacementSizes).IsChain fun a _ => n ≤ a
  halvedBirths : (initial :: replacementSizes).IsChain fun a b => 2 * b ≤ a
  expiredDeletions : initial - (initial :: replacementSizes).getLast (by simp) ≤ updates
  countedDeletions : phaseUpdates.sum ≤ updates
  lifetimeCount : phaseUpdates.length ≤ updates + 1
  updateCharge : updateWork ≤ perUpdate * (((phaseUpdates.map (· + 1)).sum : ℕ) : ℝ)
  initCharge : initWork ≤ perInit * ((replacementSizes.map fun live => n + live + 1).sum : ℝ)
  restartCharge : restartWork ≤ perRestart *
    ((initial - (initial :: replacementSizes).getLast (by simp) : ℕ) : ℝ)

theorem ExpanderLoopCharges.bound {n initial updates firstWork work : ℕ}
    {perUpdate perInit perRestart : ℝ}
    (charge : ExpanderLoopCharges n initial updates firstWork work perUpdate perInit perRestart)
    (hUpdate : 0 ≤ perUpdate) (hInit : 0 ≤ perInit) (hRestart : 0 ≤ perRestart) :
    (work : ℝ) - firstWork ≤ (2 * perUpdate + 4 * perInit + perRestart) * ((updates : ℝ) + 1) := by
  exact charge.work_le.trans
    (expanderPublishedPrefix_work n initial updates charge.phaseUpdates charge.replacementSizes
      charge.positiveBirths charge.denseBirths charge.halvedBirths charge.expiredDeletions
      charge.countedDeletions charge.lifetimeCount perUpdate perInit perRestart hUpdate hInit hRestart
      charge.updateWork charge.initWork charge.restartWork charge.updateCharge charge.initCharge
      charge.restartCharge)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

theorem expanderLoop_freshHasOutput {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes) :
    ∃ k, p.seed.outputs.length < ((p.childStep tapes)^[k] p.seed).outputs.length := by
  cases mode : p.sampled
  · have h := expanderExactChildNext x.n p.birth.length p.birth.length x.eta
      ((10000 * x.childStrength : ℕ) : ℝ) p.birth (p.response tapes) (tapes p.slot)
      fresh.valid fresh.unit 0 rfl
    simpa only [interaction, Function.iterate_zero, id_eq, ExpanderLoopPhase.seed, ExpanderLoopPhase.childStep,
      ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using h
  · obtain ⟨success, _⟩ := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph p.birth
      x.strategy p.slot tapes (fresh.observed mode) fresh.valid fresh.unit (clean p.slot)
    have h := expanderConfiguredChildNext success 0 rfl
    have seed : supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
        (supplyRealParameter 2001 0 ({G := p.birth} : InteractionState)) = p.seed := by
      congr 1
      simp [supplyRealParameter]
    simpa only [Function.comp_apply, interaction, Function.iterate_zero, id_eq, seed, ExpanderLoopPhase.response,
      ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using h

theorem expanderLoop_firstCallback (x : ExpanderLoopInput) (p : ExpanderLoopPhase x)
    (s : InteractionState) (tapes : x.Tapes) (hPC : s.machine.pc = p.callback)
    (hDone : s.done = false) (hLive : s.machine.halted = false) (hFlag : s.machine.nr 63 = 0) :
    ∃ ticks ≤ 4, let t := (x.step^[ticks]) (s, tapes)
      t.2 = tapes ∧ t.1.machine.nr 60 = s.machine.nr 60 ∧ ExpanderLoopDecision x s t.1 ticks False := by
  cases mode : p.sampled
  · refine ⟨0, by decide, rfl, rfl, ⟨?_, False.elim, rfl, hLive, rfl, rfl, ?_, ?_, False.elim, ?_⟩⟩
    · intro _
      change s.machine.pc = x.addresses.replay
      simpa only [ExpanderLoopPhase.callback, mode, Bool.false_eq_true, if_false] using hPC
    · intros; rfl
    · intros; rfl
    · intro h _ _
      rw [hFlag] at h
      omega
  · let target := expanderCoordinatorClippedTarget x.D x.q x.strength
    let direct := s.machine.nr 54 ≤ target
    let ticks := if direct then 2 else 4
    let core : ArithmeticState :=
      {s.machine with pc := x.addresses.replay, nr := Function.update s.machine.nr 8 (if direct then target else 0)}
    let out := {s with machine := core, work := s.work + ticks}
    have atCallback : s.machine.pc = x.addresses.sampledCallback := by
      simpa only [ExpanderLoopPhase.callback, mode, if_true] using hPC
    have h := expanderCoordinator_callbackRouted x.D x.q x.strength x.n x.m x.T x.slots
      x.eps x.graph x.strategy s tapes atCallback hLive hDone
    have run : x.step^[ticks] (s, tapes) = (out, tapes) := by
      simpa only [ExpanderLoopInput.step, out, ticks, direct, target, core, hFlag, or_true, if_true] using h
    have nr j (ne : j ≠ 8) : out.machine.nr j = s.machine.nr j := Function.update_of_ne ne _ _
    refine ⟨ticks, by unfold ticks; split <;> decide, ?_⟩
    rw [run]
    refine ⟨rfl, nr 60 (by decide), ⟨fun _ => rfl, False.elim, rfl, hLive, rfl, rfl, fun j h _ _ => nr j h, ?_, False.elim, ?_⟩⟩
    · intro pc
      exact expanderActiveChildState_frame pc (nr 1 (by decide)) (nr 2 (by decide)) (nr 56 (by decide)) rfl
        (fun j hj => ⟨nr j (by omega), rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    · intro h _ _
      rw [hFlag] at h
      omega

/-- Start the new phase and replay its first private snapshot. The
output length follows from the corresponding exact or sampled guarantee. -/
theorem expanderLoop_freshPublish {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes)
    (hSize : ∀ j, let v := (p.childStep tapes)^[j] p.seed
      v.done = false → v.machine.halted = false → p.program[v.machine.pc]? = some .yield →
        v.outputs = [] → (readOutput v.machine).length ≤ p.birth.length) :
    ∃ childTicks callbackAt finish, start ≤ callbackAt ∧ callbackAt ≤ finish ∧
      let v := (p.childStep tapes)^[childTicks] p.seed
      let t := (x.run tapes finish).1
      t.machine.pc = x.addresses.publication ∧ t.machine.halted = false ∧ t.done = false ∧
      t.G = p.birth ∧ t.outputs = (x.run tapes start).1.outputs ∧
      readOutput t.machine = readOutput v.machine ∧ v.done = false ∧ v.machine.halted = false ∧
      p.program[v.machine.pc]? = some .yield ∧ v.outputs = [] ∧
      (x.run tapes callbackAt).1.machine.pc = p.callback ∧
      activeChildState t.machine (v.machine.pc + 1) =
        (pausedYield p.program x.n p.birth.length 0 p.birth.length x.eta p.birth true (tapes p.slot) v).machine ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ 56 ≤ j ∧ j ≤ 62 →
        t.machine.nr j = (x.run tapes start).1.machine.nr j) ∧
      t.machine.nr 54 = schedulerChildEntry p.entry p.program (v.machine.pc + 1) ∧
      ChildInputArrays t.machine x.n p.birth.length x.eta p.birth ([], []) ∧
      (∀ i ≤ 3 * p.birth.length, t.machine.nm i = v.machine.nm i ∧ t.machine.rm i = v.machine.rm i) ∧
      schedulerActiveSlot x.slots (x.run tapes callbackAt).1 = p.slot ∧
      (p.trace tapes finish).2 p.slot = v.history.2.2.length ∧
      (p.trace tapes finish).1.2 p.slot = 0 ∧
      (x.run tapes finish).2 p.slot = (fun i => tapes p.slot (v.history.2.2.length + i)) ∧
      (∀ i, 3 * p.birth.length < i → i < (x.run tapes start).1.machine.nr 56 →
        t.machine.nm i = (x.run tapes start).1.machine.nm i ∧
        t.machine.rm i = (x.run tapes start).1.machine.rm i) ∧
      (∀ slot : Fin (x.slots+1), p.slot.val < slot.val →
        contextBankView (x.run tapes start).1.machine.nm ((x.run tapes start).1.machine.nr 56)
          ((x.run tapes start).1.machine.nr 2) slot.val = (fun _ => 0) →
        contextBankView (x.run tapes start).1.machine.rm ((x.run tapes start).1.machine.nr 56)
          ((x.run tapes start).1.machine.nr 2) slot.val = (fun _ => 0) →
        contextBankView t.machine.nm (t.machine.nr 56) (t.machine.nr 2) slot.val = (fun _ => 0) ∧
        contextBankView t.machine.rm (t.machine.nr 56) (t.machine.nr 2) slot.val = (fun _ => 0)) ∧
      (∀ slot : Fin (x.slots+1), slot ≠ p.slot → (x.run tapes finish).2 slot = (x.run tapes start).2 slot) ∧
      (∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∈ schedulerDrawStates x.program →
        schedulerActiveSlot x.slots (x.run tapes i).1 = p.slot) ∧
      t.work = (x.run tapes start).1.work + (finish - start) ∧
      v.work = childTicks ∧
      finish - start + 1 ≤ 103 * (x.bits + 2) ^ 2 * (childTicks + 1) := by
  let startState := x.run tapes start
  obtain ⟨pre, post, address, layout⟩ := p.layout
  have entry : startState.1.machine.pc = schedulerChildEntry pre.length p.program p.seed.machine.pc := by
    simpa only [ExpanderLoopPhase.seed, supplyRealParameter, schedulerChildEntry, List.take_zero, List.map_nil,
      List.sum_nil, Nat.add_zero, address] using fresh.pc
  obtain ⟨k, privateTicks, privateBound, stores, run⟩ :=
    expanderBoundedActivation x.slots pre post p.program p.callback x.n x.m x.T x.n p.birth.length p.birth.length
      x.eps x.eta x.graph p.birth x.strategy (p.response tapes) startState.1 p.seed startState.2 (tapes p.slot)
      entry fresh.view.symm fresh.arrays fresh.slotFit fresh.log fresh.opened
      (by rw [fresh.slot, fresh.unread]; simp [ExpanderLoopPhase.seed, supplyRealParameter]) (expanderLoop_freshHasOutput fresh clean)
  let callbackAt := start + privateTicks
  let callback := x.run tapes callbackAt
  let v := (p.childStep tapes)^[k] p.seed
  dsimp only at run
  rw [← layout] at run
  have arrived : (x.step^[privateTicks]) startState = callback := (x.run_add tapes start privateTicks).symm
  unfold ExpanderLoopInput.step at arrived
  rw [arrived] at run
  obtain ⟨atCallback, resumeRegister, privateWork, outputs, graph, view, frame, segment, trace, storesBound,
    vDone, vLive, vYield, empty, _, childWork, openCallback, liveCallback, tapeAfter, _, draws, owned⟩ := run
  have flag : callback.1.machine.nr 63 = 0 := (frame.control 63 (by decide)).trans fresh.flag
  obtain ⟨callbackTicks, dispatchBound, dispatchTape, dispatchCount, selection⟩ :=
    expanderLoop_firstCallback x p callback.1 callback.2 atCallback openCallback liveCallback flag
  let replayAt := callbackAt + callbackTicks
  let s := x.run tapes replayAt
  have moved : (x.step^[callbackTicks]) callback = s := (x.run_add tapes callbackAt callbackTicks).symm
  rw [moved] at selection
  rw [moved] at dispatchTape dispatchCount
  have ctl (j : ℕ) (h : j = 2 ∨ j = 56 ∨ j = 61) :
      s.1.machine.nr j = startState.1.machine.nr j :=
    (selection.registers j (by omega) (by omega) (by omega)).trans (frame.control j (by omega))
  have cap : s.1.machine.nr 61 = p.birth.length := (ctl 61 (by decide)).trans fresh.localCapacity
  have log : ChildLogSegment startState.1.machine s.1.machine stores := by
    obtain ⟨i, first, last, cells⟩ := segment
    refine ⟨i, first, (selection.registers 40 (by decide) (by decide) (by decide)).trans last, ?_⟩
    intro j
    rw [selection.nat]
    exact cells j
  have config : ChildLogConfigured s.1.machine := by
    have h := expanderLogConfigured_afterChild fresh.log frame segment
    refine ⟨?_, ?_, ?_⟩
    · rw [selection.registers 1 (by decide) (by decide) (by decide)]
      exact h.active
    · rw [selection.registers 41 (by decide) (by decide) (by decide),
        selection.registers 2 (by decide) (by decide) (by decide)]
      exact h.stride
    · rw [selection.registers 40 (by decide) (by decide) (by decide),
        selection.registers 2 (by decide) (by decide) (by decide),
        selection.registers 56 (by decide) (by decide) (by decide)]
      exact h.cursor
  have low (i : ℕ) (hi : i ≤ 3 * s.1.machine.nr 61) :
      s.1.machine.nm i = p.seed.machine.nm i ∧ s.1.machine.rm i = p.seed.machine.rm i := by
    rw [cap] at hi
    exact ⟨(congrFun selection.nat i).trans ((frame.natCell i (hi.trans_lt fresh.room)).trans
      (fresh.zeros i hi).1), (congrFun selection.real i).trans
      ((frame.realCell i (hi.trans_lt fresh.room)).trans (fresh.zeros i hi).2)⟩
  obtain ⟨replayTicks, replayBound, replayTape, atPub, pubLive, state, output, copied,
    saved, outside, replayRegs, _⟩ :=
    expanderCoordinator_replayContinued x.D x.q x.strength x.n x.m x.T x.slots p.birth.length
      x.eps x.eta x.graph p.birth x.strategy p.program (tapes p.slot) s.2 s.1 v startState.1.machine
      p.seed.machine stores (selection.replay (fun h => h))
      ((congrArg InteractionState.done selection.state).trans openCallback) selection.live vDone vLive vYield
      ((selection.view _).trans view) config (ctl 2 (by decide)) (ctl 56 (by decide))
      log fresh.zeroLog trace low (by rw [cap]; exact hSize k vDone vLive vYield empty)
      (by rw [cap, ctl 2 (by decide), fresh.bits]; exact expanderReplayCapacity x.m p.birth.length fresh.capacity)
      (by rw [cap, ctl 56 (by decide)]; exact fresh.room)
  let finish := replayAt + replayTicks
  refine ⟨k, callbackAt, finish, by dsimp [callbackAt]; omega, by dsimp [finish, replayAt]; omega, ?_⟩
  have reached : (x.step^[replayTicks]) s = x.run tapes finish := (x.run_add tapes replayAt replayTicks).symm
  unfold ExpanderLoopInput.step at reached
  rw [reached] at replayTape atPub pubLive state output copied saved outside replayRegs
  have regs (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ 56 ≤ j ∧ j ≤ 62) :
      (x.run tapes finish).1.machine.nr j = startState.1.machine.nr j :=
    (replayRegs j (by omega)).trans
      ((show s.1.machine.nr j = callback.1.machine.nr j from by
        by_cases same : j = 60
        · subst j; exact dispatchCount
        · exact selection.registers j (by omega) (by omega) same).trans (frame.control j (by omega)))
  have opened := (congrArg InteractionState.done state).trans
    ((congrArg InteractionState.done selection.state).trans openCallback)
  have outerOutputs := (congrArg InteractionState.outputs state).trans
    ((congrArg InteractionState.outputs selection.state).trans outputs)
  have slotAtCallback : schedulerActiveSlot x.slots callback.1 = p.slot := by
    unfold schedulerActiveSlot
    rw [frame.control 1 (by decide), fresh.slotReg, dif_pos p.slot.isLt]
  have noMoreDraws : (x.run tapes finish).1.history.2.2 = callback.1.history.2.2 :=
    by
      have a := congrArg (fun z : InteractionState => z.history.2.2) state
      have b := congrArg (fun z : InteractionState => z.history.2.2) selection.state
      exact a.trans b
  have nextDraw := p.read_owned tapes start callbackAt (by dsimp [callbackAt]; omega) (by
    intro i lo hi isDraw
    have eq : i = start + (i - start) := by omega
    rw [eq, x.run_add tapes] at isDraw ⊢
    exact (owned (i - start) (by dsimp [callbackAt] at hi; omega) isDraw).trans fresh.slot)
  have drawEq : (p.trace tapes finish).2 = (p.trace tapes callbackAt).2 := by
    have hLe : callbackAt ≤ finish := by dsimp [finish, replayAt]; omega
    have h := p.read_preserved tapes callbackAt (finish - callbackAt) (by
      rw [Nat.add_sub_of_le hLe, noMoreDraws])
    rwa [Nat.add_sub_of_le hLe] at h
  have noPublic : (p.trace tapes finish).1.2 p.slot = 0 := by
    have hLe : start ≤ finish := by dsimp [finish, replayAt, callbackAt]; omega
    have h := p.callback_count_preserved tapes start (finish - start) (by
      intro i hi
      exact x.noPublicBefore tapes start finish outerOutputs opened pubLive _ (by omega) (by omega))
    rwa [Nat.add_sub_of_le hLe, fresh.emptyPublications] at h
  have hk : privateTicks ≤ k * (4 * x.bits + 18) + 2 := by rwa [fresh.bits] at privateBound
  have hr := replayBound
  rw [ctl 2 (by decide), fresh.bits] at hr
  have workV : v.work = k := by
    change v.work = p.seed.work + k at childWork
    simpa [ExpanderLoopPhase.seed, supplyRealParameter] using childWork
  refine ⟨atPub, pubLive, (congrArg InteractionState.done state).trans
    ((congrArg InteractionState.done selection.state).trans openCallback), ?_, outerOutputs, output,
    vDone, vLive, vYield, empty, atCallback, saved, regs, ?_, ?_, ?_, slotAtCallback, ?_,
    noPublic, ?_, ?_, ?_, ?_, ?_, ?_, workV, ?_⟩
  · have a := congrArg InteractionState.G state
    have b := congrArg InteractionState.G selection.state
    exact a.trans (b.trans (graph.trans fresh.graph))
  · rw [address] at resumeRegister
    exact (replayRegs 54 (by decide)).trans
      ((selection.registers 54 (by decide) (by decide) (by decide)).trans
        resumeRegister)
  · let before := startState.1.machine
    let after := (x.run tapes finish).1.machine
    have preserve {α : Type} {old new : ℕ → α} {j : ℕ} {values : List α}
        (lo : 17 ≤ j) (hi : j ≤ 20) (arr : ChildArray old (before.nr j) (before.nr (j+4)) values)
        (memory : ∀ i, 3 * p.birth.length < i → i < before.nr 56 → new i = old i) :
        ChildArray new (after.nr j) (after.nr (j+4)) values := by
      rw [show after.nr j = before.nr j from regs j (by omega),
        show after.nr (j+4) = before.nr (j+4) from regs (j+4) (by omega)]
      refine ⟨arr.length_eq, fun i h => ?_⟩
      have space := fresh.arrays.reserved j lo hi
      have place := fresh.inputOutside j lo hi
      change before.nr j + before.nr (j+4) ≤ before.nr 56 at space
      change 3*p.birth.length < before.nr j at place
      have len := arr.length_eq
      exact (memory _ (by omega) (by omega)).trans (arr.cells i h)
    have nat i lo hi := (outside i (by rwa [cap])).1.trans
      ((congrFun selection.nat i).trans (frame.natCell i hi))
    have real i lo hi := (outside i (by rwa [cap])).2.trans
      ((congrFun selection.real i).trans (frame.realCell i hi))
    refine ⟨preserve (by decide) (by decide) fresh.arrays.initN nat,
      preserve (by decide) (by decide) fresh.arrays.initR real,
      preserve (by decide) (by decide) fresh.arrays.updateN nat,
      preserve (by decide) (by decide) fresh.arrays.updateR real, ?_⟩
    intro j lo hi
    rw [regs j (by omega), regs (j+4) (by omega), regs 56 (by omega)]
    exact fresh.arrays.reserved j lo hi
  · intro i hi
    exact copied i (by rwa [cap])
  · rw [drawEq]
    change (p.trace tapes callbackAt).2 p.slot = v.history.2.2.length
    change (p.trace tapes callbackAt).2 p.slot + startState.1.history.2.2.length =
      (p.trace tapes start).2 p.slot + callback.1.history.2.2.length at nextDraw
    rw [fresh.emptyReads, Nat.zero_add] at nextDraw
    change callback.1.history.2.2.length + 0 = startState.1.history.2.2.length + v.history.2.2.length at draws
    omega
  · rw [replayTape, dispatchTape, tapeAfter, fresh.slot, Function.update_self]
    rfl
  · intro i lo hi
    have region := outside i (by rwa [cap])
    exact ⟨region.1.trans ((congrFun selection.nat i).trans (frame.natCell i hi)),
      region.2.trans ((congrFun selection.real i).trans (frame.realCell i hi))⟩
  · intro slot high firstNat firstReal
    have fits : slot.val < 2^startState.1.machine.nr 2 := by
      rw [fresh.bits]
      exact (Nat.le_of_lt_succ slot.isLt).trans_lt (capacity_lt_two_pow_bits x.slots)
    have different : slot.val ≠ startState.1.machine.nr 1 := by rw [fresh.slotReg]; omega
    obtain ⟨n, r⟩ := expanderFreshBanks_of_childFrame slot.val frame
      fits different (by omega) firstNat firstReal
    have base : startState.1.machine.nr 56 = callback.1.machine.nr 56 := (frame.control 56 (by decide)).symm
    have bits : startState.1.machine.nr 2 = callback.1.machine.nr 2 := (frame.control 2 (by decide)).symm
    rw [regs 56 (by decide), regs 2 (by decide)]
    constructor <;> funext i
    · unfold contextBankView
      have highCell : 3*p.birth.length <
          contextAddress (startState.1.machine.nr 2) slot.val (startState.1.machine.nr 56+i) := by
        unfold contextAddress
        have pos : 0 < 2^startState.1.machine.nr 2 := by positivity
        exact fresh.room.trans_le ((Nat.le_add_right _ _).trans
          ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))
      rw [(outside _ (by rwa [cap])).1, selection.nat]
      exact congrFun (by rwa [base, bits] : contextBankView callback.1.machine.nm (startState.1.machine.nr 56)
        (startState.1.machine.nr 2) slot.val = fun _ => 0) i
    · unfold contextBankView
      have highCell : 3*p.birth.length <
          contextAddress (startState.1.machine.nr 2) slot.val (startState.1.machine.nr 56+i) := by
        unfold contextAddress
        have pos : 0 < 2^startState.1.machine.nr 2 := by positivity
        exact fresh.room.trans_le ((Nat.le_add_right _ _).trans
          ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))
      rw [(outside _ (by rwa [cap])).2, selection.real]
      exact congrFun (by rwa [base, bits] : contextBankView callback.1.machine.rm (startState.1.machine.nr 56)
        (startState.1.machine.nr 2) slot.val = fun _ => 0) i
  · intro slot ne
    rw [replayTape, dispatchTape, tapeAfter, fresh.slot, Function.update_of_ne ne]
  · intro i lo hi draw
    by_cases interior : i < callbackAt
    · have eq : i = start + (i-start) := by omega
      rw [eq, x.run_add tapes] at draw ⊢
      exact (owned _ (by dsimp [callbackAt] at interior; omega) draw).trans fresh.slot
    · have le : callbackAt ≤ i := Nat.le_of_not_gt interior
      exact (expanderLoop_noDrawAt (congrArg List.length noMoreDraws) i le hi draw).elim
  · have a := congrArg InteractionState.work state
    have b := congrArg InteractionState.work selection.state
    change (x.run tapes finish).1.work = s.1.work + replayTicks at a
    change s.1.work = callback.1.work + callbackTicks at b
    change callback.1.work = startState.1.work + privateTicks at privateWork
    rw [a, b, privateWork]
    change startState.1.work + privateTicks + callbackTicks + replayTicks =
      startState.1.work + (start + privateTicks + callbackTicks + replayTicks - start)
    omega
  · dsimp only [finish, replayAt, callbackAt]
    have charge := expanderLoop_continuationCharge x.bits k stores.length 0 privateTicks callbackTicks
      replayTicks 0 storesBound (by omega) hk (by omega) hr
    norm_num at charge
    omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A successful child certifies each output of any earlier prefix. This
allows the parent to use a checkpoint before that child's final output. -/
theorem successful_child_prefix {P : OnlineProgram} {B : ResourceBounds}
    {n globalM T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (hs : Successful P B n globalM 0 T η G true S accuracy ω) :
    ∃ (first : Snapshot), (first.work : ℝ) ≤ initBudget B n globalM η ∧
      ∀ (i j : ℕ) (o : Snapshot),
        (interaction P n globalM 0 T η G true S ω i).outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧
        accuracy o.G o.H ∧
        (o.H.length : ℝ) ≤ sizeBudget B n globalM η ∧
        (o.work : ℝ) - first.work ≤ updateBudget B globalM j η := by
  obtain ⟨k, done, first, _, _, hFirst, hFrames⟩ := hs
  refine ⟨first, hFirst, ?_⟩
  intro i j o ho
  rcases le_total i k with hi | hi
  swap
  · rw [interaction_after_inactive P n globalM 0 T η G true S ω hi (Or.inl done)] at ho
    exact hFrames j o ho
  have hPrefix := interaction_outputs_prefix P n globalM 0 T η G true S ω hi
  have hIndex : j < (interaction P n globalM 0 T η G true S ω i).outputs.length :=
    (List.getElem?_eq_some_iff.mp ho).1
  apply hFrames j o
  rw [List.prefix_iff_getElem?.mp hPrefix j hIndex, ← List.getElem?_eq_getElem hIndex]
  exact ho

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderReweighted_length_le {n : ℕ} {G H : Graph} (hSub : ReweightedSubgraph n G H) :
    H.length ≤ G.length := by
  have included : (H.map Edge.id).toFinset ⊆ (G.map Edge.id).toFinset := by
    intro id belongs
    obtain ⟨e, inH, he⟩ := List.mem_map.mp (List.mem_toFinset.mp belongs)
    obtain ⟨_, _, _, _, original, inG, same, _⟩ := hSub.2 e inH
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨original, inG, by first | exact same.trans he | exact same.symm.trans he⟩)
  have count := (Finset.card_le_card included).trans (List.toFinset_card_le (l := G.map Edge.id))
  simpa only [List.toFinset_card_of_nodup hSub.1, List.length_map] using count

/-- Transfer a configurable child's private yield back to its audited
standalone run. This reuses the established prefix accuracy, support,
and resource bounds for that exact snapshot. -/
theorem expanderConfiguredCheckpoint_bounds {B : ResourceBounds} {K n m T : ℕ}
    {eta : ℝ} {G : Graph} {S : Strategy} {tape : BucketTape} {Q : Graph → Graph → Prop}
    (hSuccess : Successful (sampledRefreshProgram K) B n m 0 T eta G true S Q tape)
    (k : ℕ) :
    let initial := supplyRealParameter 2000 (10000 * K : ℕ)
      (supplyRealParameter 2001 0 ({G := G} : InteractionState))
    let P := configurableAdditiveProgram 2000 2001
    let step := onlineStep P n m 0 T eta G true S tape
    let s := (step^[k]) initial
    s.done = false → s.machine.halted = false → P[s.machine.pc]? = some .yield →
    ∃ first : Snapshot, (first.work : ℝ) ≤ initBudget B n m eta ∧
      ReweightedSubgraph n s.G (readOutput s.machine) ∧ Q s.G (readOutput s.machine) ∧
      ((readOutput s.machine).length : ℝ) ≤ sizeBudget B n m eta ∧
      ((s.work + 1 : ℕ) : ℝ) - first.work ≤ updateBudget B m s.outputs.length eta := by
  let plain := sampledRefreshProgram K
  let P := configurableAdditiveProgram 2000 2001
  let ready : InteractionState := {G := G}
  let supply := supplyRealParameter 2000 (10000 * K : ℕ) ∘ supplyRealParameter 2001 0
  let step := onlineStep P n m 0 T eta G true S tape
  let run := interaction plain n m 0 T eta G true S tape
  let s := (step^[k]) (supply ready)
  dsimp only
  intro hDone hLive hYield
  let snapshot : Snapshot := ⟨s.G, readOutput s.machine, s.work + 1⟩
  have emits := onlineStep_yield_outputs P n m 0 T eta G true S tape s hDone hLive hYield
  change (step s).outputs = s.outputs ++ [snapshot] at emits
  have equal : step s = supply (run (k + 1)) := by
    have runEq := configurableAdditive_run K n m 0 T eta G true S tape ready (k + 1)
    change (step^[k + 1]) (supply ready) = supply (run (k + 1)) at runEq
    rw [Function.iterate_succ_apply'] at runEq
    exact runEq
  have actual : (run (k + 1)).outputs = s.outputs ++ [snapshot] := by
    rw [equal] at emits
    exact emits
  have found : (run (k + 1)).outputs[s.outputs.length]? = some snapshot := by
    rw [actual, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨first, hInit, hPrefix⟩ := successful_child_prefix hSuccess
  obtain ⟨hSub, hQ, hSize, hWork⟩ := hPrefix (k + 1) s.outputs.length snapshot found
  exact ⟨first, hInit, hSub, hQ, hSize, hWork⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxHeartbeats 600000

set_option maxRecDepth 4096

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_freshOutputCapacity {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes)
    (j : ℕ) :
    let v := (p.childStep tapes)^[j] p.seed
    v.done = false → v.machine.halted = false → p.program[v.machine.pc]? = some .yield →
      v.outputs = [] → (readOutput v.machine).length ≤ p.birth.length := by
  let v := (p.childStep tapes)^[j] p.seed
  change v.done = false → v.machine.halted = false → p.program[v.machine.pc]? = some .yield →
    v.outputs = [] → (readOutput v.machine).length ≤ p.birth.length
  intro opened live fetched empty
  have graph : v.G = p.birth :=
    expanderGraph_of_sameOutputCount p.program x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.seed j (by change v.outputs.length = p.seed.outputs.length; rw [empty]; rfl)
  cases mode : p.sampled
  · let raw := interaction exactStorageOnlineProgram x.n p.birth.length 0 p.birth.length
      x.eta p.birth true (p.response tapes) (tapes p.slot) j
    have state := p.exactRun tapes mode j
    have rawDone : raw.done = false := (congrArg InteractionState.done state).symm.trans opened
    have rawLive : raw.machine.halted = false :=
      (congrArg (fun s : InteractionState => s.machine.halted) state).symm.trans live
    have rawYield : exactStorageOnlineProgram[raw.machine.pc]? = some .yield :=
      (congrArg (fun s : InteractionState => exactStorageOnlineProgram[s.machine.pc]?) state).symm.trans
        (by simpa only [ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using fetched)
    have exactOut := (expanderExactCheckpoint x.n p.birth.length p.birth.length x.eta p.birth
      (p.response tapes) (tapes p.slot) fresh.valid fresh.unit j rawDone rawLive rawYield).2.1
    have equal : (readOutput v.machine).length = v.G.length := by
      change (readOutput ((p.childStep tapes)^[j] p.seed).machine).length = ((p.childStep tapes)^[j] p.seed).G.length
      rw [state]
      exact exactOut.length_eq
    rw [equal, graph]
  · obtain ⟨success, _⟩ := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph p.birth
      x.strategy p.slot tapes (fresh.observed mode) fresh.valid fresh.unit (clean p.slot)
    have bound := expanderConfiguredCheckpoint_bounds success j
    have seed : supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
        (supplyRealParameter 2001 0 ({G := p.birth} : InteractionState)) = p.seed := by
      congr 1
      simp [supplyRealParameter]
    have evidence := bound (by simpa only [v, seed, ExpanderLoopPhase.response, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program,
      mode, if_true] using opened)
      (by simpa only [v, seed, ExpanderLoopPhase.response, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using live)
      (by simpa only [v, seed, ExpanderLoopPhase.response, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using fetched)
    obtain ⟨_, _, supported, _, _, _⟩ := evidence
    have size : (readOutput v.machine).length ≤ v.G.length := by
      simpa only [v, seed, ExpanderLoopPhase.response, ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true] using
        expanderReweighted_length_le supported
    rwa [graph] at size

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The common transition from a new child's entry to its first public
snapshot. The caller supplies the prefix inherited from the previous
birth and the resource certificate for this publication. -/
theorem expanderLoop_freshReady {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes)
    (prior : p.prior = ([], [])) (inputs : ExpanderInputs x.n x.phi x.rho p.birth)
    (balance : p.birth.length + (x.run tapes start).1.outputs.length = x.graph.length)
    (snapshot : ∀ k finish,
      let q : ExpanderLoopPhase x := {p with childTick := k}
      (x.run tapes finish).1.G = p.birth →
      (x.run tapes finish).1.outputs = (x.run tapes start).1.outputs →
      readOutput (x.run tapes finish).1.machine = readOutput (q.child tapes).machine →
      (q.child tapes).done = false → (q.child tapes).machine.halted = false →
      q.program[(q.child tapes).machine.pc]? = some .yield → (q.child tapes).outputs = [] →
      (x.run tapes finish).1.work = (x.run tapes start).1.work + (finish - start) →
      (q.child tapes).work = k →
      finish - start + 1 ≤ 103 * (x.bits + 2) ^ 2 * (k + 1) →
      ∃ firstWork : ℕ,
        (firstWork : ℝ) ≤ initBudget x.budget x.n x.m x.eps ∧
        ((x.run tapes finish).1.outputs.head?.map Snapshot.work = some firstWork ∨
         (x.run tapes finish).1.outputs = [] ∧ firstWork = (x.run tapes finish).1.work + 1) ∧
        (∀ j o, (x.run tapes finish).1.outputs[j]? = some o →
          expanderPublishedFrame x.budget x.n x.m j firstWork x.eps x.phi x.rho x.eta o) ∧
        expanderPublishedFrame x.budget x.n x.m (x.run tapes finish).1.outputs.length firstWork
          x.eps x.phi x.rho x.eta
          ⟨(x.run tapes finish).1.G, readOutput (x.run tapes finish).1.machine, (x.run tapes finish).1.work + 1⟩) :
    ∃ finish firstWork next, start ≤ finish ∧ (x.run tapes finish).1.G = p.birth ∧
      ExpanderLoopReady x tapes finish firstWork next ∧ ExpanderFreshPassageData tapes start finish p next := by
  obtain ⟨k, callback, finish, reached, afterCallback, pub, live, openState, graph, outputs, output,
    done, childLive, childYield, firstChild, callbackPC, virtual, regs, saved, arrays, cells,
    callbackSlot, drawCount, callbackCount, tape, memory, banks, otherTape, reads, work, virtualWork, passageCost⟩ :=
    expanderLoop_freshPublish fresh clean (expanderLoop_freshOutputCapacity fresh clean)
  let q : ExpanderLoopPhase x := {p with childTick := k, callbackTick := callback}
  obtain ⟨firstWork, init, first, previous, current⟩ :=
    snapshot k finish graph outputs output done childLive childYield firstChild work virtualWork passageCost
  have emptyChild : (q.child tapes).outputs = [] := firstChild
  have emptySize : (q.child tapes).outputs.length = p.seed.outputs.length := by
    rw [emptyChild]
    rfl
  have fetch : q.program[(q.child tapes).machine.pc]? = some .yield := childYield
  have childGraph : (q.child tapes).G = p.birth :=
    expanderGraph_of_sameOutputCount p.program x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.seed k emptySize
  have transcript : RecordedUpdatePrefix (q.child tapes).outputs.length (q.child tapes).history.1 := by
    exact expanderChildTranscript_between p.program x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.seed k
      emptySize (by change RecordedUpdatePrefix 0 []; constructor)
  have pubSlot : schedulerActiveSlot x.slots (x.run tapes finish).1 = p.slot := by
    unfold schedulerActiveSlot
    rw [regs 1 (by decide), fresh.slotReg, dif_pos p.slot.isLt]
  have ordinal := p.callback_count_one tapes finish pub pubSlot
  have childOrdinal := expanderPausedOrdinal q.program x.n q.birth.length q.birth.length x.eta
    q.birth (tapes q.slot) (q.child tapes) done childLive childYield transcript
  refine ⟨finish, firstWork, q, reached.trans afterCallback, graph, ?_,
    ⟨rfl, rfl, rfl, rfl, reached.trans afterCallback, graph, firstChild, virtualWork, outputs, work,
      passageCost, regs, memory, banks, otherTape, reads⟩⟩
  refine
    { pc := pub
      live := live
      openState := openState
      valid := graph.symm ▸ fresh.valid
      updates := by rwa [graph, outputs]
      first := first
      init := init
      previous := previous
      current := current
      birthValid := fresh.valid
      birthUnit := fresh.unit
      birthInputs := inputs
      birthCapacity := fresh.capacity
      birthObserved := fresh.observed
      childOpen := done
      childLive := childLive
      childYield := childYield
      childGraph := childGraph.trans graph.symm
      childDeletions := by simp only [emptyChild, childGraph, List.length_nil, Nat.zero_add]; rfl
      transcript := transcript
      readPrefix := q.childVisible tapes done childLive childYield
      callbackBefore := afterCallback
      callbackAddress := callbackPC
      callbackSlot := callbackSlot
      callbackCount := ?_
      readCount := drawCount
      unread := tape
      slot := (regs 1 (by decide)).trans fresh.slotReg
      activeSlot := fresh.slotPositive
      bits := (regs 2 (by decide)).trans fresh.bits
      labels := (regs 62 (by decide)).trans fresh.labels
      capacity := (regs 61 (by decide)).trans fresh.localCapacity
      input := prior.symm ▸ arrays
      inputOutside := fun j lo hi => by rw [regs j (by omega)]; exact fresh.inputOutside j lo hi
      inputSep := by rw [regs 17 (by decide), regs 21 (by decide), regs 19 (by decide)]; exact fresh.inputSep
      outputSep := by rw [regs 19 (by decide)]; exact fresh.inputOutside 19 (by decide) (by decide)
      room := by rw [regs 19 (by decide), regs 56 (by decide)]; exact fresh.outputRoom
      saved := saved
      savedMember := ?_
      virtual := virtual
      outputCells := cells }
  · change (p.trace tapes (finish + 1)).1.2 p.slot = childYieldCount (q.paused tapes).history
    rw [ordinal, callbackCount]
    rw [emptyChild, List.length_nil, Nat.zero_add] at childOrdinal
    exact childOrdinal.symm
  · rw [saved]
    change schedulerChildEntry p.entry p.program ((q.child tapes).machine.pc + 1) ∈ _
    cases mode : p.sampled
    · simpa only [ExpanderLoopPhase.entry, ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using
        expanderExact_savedTarget x.D x.q x.strength (q.child tapes).machine.pc
          (by simpa only [q, ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using fetch)
    · simpa only [ExpanderLoopPhase.entry, ExpanderLoopPhase.program, mode, if_true] using
        expanderSampled_savedTarget x.D x.q x.strength (q.child tapes).machine.pc
          (by simpa only [q, ExpanderLoopPhase.program, mode, if_true] using fetch)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- Only public checkpoints need an accuracy certificate. A retained
sampled checkpoint uses the additive bound at the current birth scale. -/
theorem expanderLoop_snapshot {x : ExpanderLoopInput} {birth : Graph} {o : Snapshot}
    (valid : ValidGraph x.n o.G) (inputs : ExpanderInputs x.n x.phi x.rho o.G)
    (born : ValidGraph x.n birth) (birthInputs : ExpanderInputs x.n x.phi x.rho birth)
    (sublist : o.G.Sublist birth)
    (quality : o.H.Perm o.G ∨
      (birth.length ≤ 2 * o.G.length ∧ 0 ≤ initialMaxDegree x.n birth ∧
        opNorm (laplacian x.n o.H - laplacian x.n o.G) ≤ x.eta * initialMaxDegree x.n birth)) :
    ExpanderPhaseFrame x.n x.phi x.rho x.eta o := by
  refine ⟨valid, ?_⟩
  rcases quality with exactOut | ⟨retained, degree, additive⟩
  · exact Or.inl exactOut
  · exact Or.inr ⟨birth, born, birthInputs, inputs, sublist, retained, degree, additive⟩

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

open Lean Elab Command

lemma le_foldl_max_loop (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

lemma initialMaxDegree_nonneg (n : ℕ) (G : Graph) :
    0 ≤ initialMaxDegree n G := by
  unfold initialMaxDegree
  exact le_foldl_max_loop _ 0

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem exact_output_reweighted {n : ℕ} {G H : Graph}
    (hG : ValidGraph n G) (h : H.Perm G) : ReweightedSubgraph n G H := by
  refine ⟨(h.map Edge.id).nodup_iff.mpr hG.1, ?_⟩
  intro e he
  have hm := h.mem_iff.mp he
  obtain ⟨hu,hv,hne,hw⟩ := hG.2 e hm
  exact ⟨hu,hv,hne,hw.le,e,hm,rfl,Or.inl ⟨rfl,rfl⟩⟩

end AdaptiveRefresh.Main

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- The established child proofs supply all facts about the private
snapshot. The outer loop pays for linking the child into physical RAM. -/
structure ExpanderLoopPrivateFacts {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) : Prop where
  support : ReweightedSubgraph x.n (p.child tapes).G (readOutput (p.child tapes).machine)
  size : ((readOutput (p.child tapes).machine).length : ℝ) ≤
    if p.sampled then sizeBudget x.childBudget x.n p.birth.length x.eta else (p.child tapes).G.length
  quality : (readOutput (p.child tapes).machine).Perm (p.child tapes).G ∨
    opNorm (laplacian x.n (readOutput (p.child tapes).machine) - laplacian x.n (p.child tapes).G) ≤
      x.eta * initialMaxDegree x.n p.birth
  privateWork : ∃ first : ℕ,
    (first : ℝ) ≤ max ((11 + 22 * p.birth.length : ℕ) : ℝ)
      (initBudget x.childBudget x.n p.birth.length x.eta) ∧
    (((p.child tapes).work + 1 : ℕ) : ℝ) - first ≤
      max ((27 * (p.child tapes).outputs.length : ℕ) : ℝ)
        (updateBudget x.childBudget p.birth.length (p.child tapes).outputs.length x.eta)

theorem expanderLoop_privateFacts {x : ExpanderLoopInput} {p : ExpanderLoopPhase x}
    {tapes : x.Tapes} (clean : x.clean tapes)
    (observed : p.sampled = true →
      expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy p.slot tapes =
        (true, initialNatInput x.n p.birth.length p.birth))
    (valid : ValidGraph x.n p.birth) (unit : UnweightedInput p.birth)
    (liveValid : ValidGraph x.n (p.child tapes).G)
    (openState : (p.child tapes).done = false) (live : (p.child tapes).machine.halted = false)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield) :
    ExpanderLoopPrivateFacts p tapes := by
  cases mode : p.sampled
  · let raw := interaction exactStorageOnlineProgram x.n p.birth.length 0 p.birth.length x.eta p.birth
      true (p.response tapes) (tapes p.slot) p.childTick
    have run : p.child tapes = supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ) raw :=
      p.exactRun tapes mode p.childTick
    have openRaw : raw.done = false := (congrArg InteractionState.done run).symm.trans openState
    have liveRaw : raw.machine.halted = false := (congrArg (fun s : InteractionState => s.machine.halted) run).symm.trans live
    have yieldRaw : exactStorageOnlineProgram[raw.machine.pc]? = some .yield := by
      rw [run] at yielded
      simpa only [ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false, supplyRealParameter] using yielded
    obtain ⟨_, exactOut, cost⟩ := expanderExactCheckpoint x.n p.birth.length p.birth.length x.eta p.birth
      (p.response tapes) (tapes p.slot) valid unit p.childTick openRaw liveRaw yieldRaw
    have perm : (readOutput (p.child tapes).machine).Perm (p.child tapes).G := by
      rw [run]
      exact exactOut
    have hw : (p.child tapes).work + 1 = 11 + 22 * p.birth.length + 27 * (p.child tapes).outputs.length := by
      rw [run]
      exact cost
    refine ⟨exact_output_reweighted liveValid perm, ?_, Or.inl perm,
      ⟨11 + 22 * p.birth.length, le_max_left _ _, ?_⟩⟩
    · simp only [mode, Bool.false_eq_true, if_false, perm.length_eq, le_rfl]
    · apply le_trans _ (le_max_left _ _)
      rw [hw, Nat.cast_add]
      linarith
  · have cert := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph p.birth
      x.strategy p.slot tapes (observed mode) valid unit (clean p.slot)
    have success : Successful (sampledRefreshProgram x.childStrength) x.childBudget x.n p.birth.length 0
        p.birth.length x.eta p.birth true (p.response tapes)
        (fun live output => opNorm (laplacian x.n output - laplacian x.n live) ≤
          x.eta * initialMaxDegree x.n p.birth) (tapes p.slot) := by
      simpa only [ExpanderLoopInput.childBudget, ExpanderLoopPhase.response] using cert.1
    have seed : supplyRealParameter 2000 ((10000 * x.childStrength : ℕ) : ℝ)
        (supplyRealParameter 2001 0 ({G := p.birth} : InteractionState)) = p.seed := by
      congr 1
      simp [supplyRealParameter]
    have step : onlineStep (configurableAdditiveProgram 2000 2001) x.n p.birth.length 0 p.birth.length
        x.eta p.birth true (p.response tapes) (tapes p.slot) = p.childStep tapes := by
      simp only [ExpanderLoopPhase.childStep, ExpanderLoopPhase.program, mode, if_true]
    obtain ⟨first, init, support, quality, size, charge⟩ :=
      expanderConfiguredCheckpoint_bounds success p.childTick
        (by simpa only [seed, step, ExpanderLoopPhase.child] using openState)
        (by simpa only [seed, step, ExpanderLoopPhase.child] using live)
        (by simpa only [seed, step, ExpanderLoopPhase.child, ExpanderLoopPhase.program, mode, if_true] using yielded)
    rw [seed, step] at support quality size charge
    exact ⟨support, by simpa only [mode, if_true, ExpanderLoopPhase.child] using size, Or.inr quality,
      ⟨first.work, init.trans (le_max_right _ _), charge.trans (le_max_right _ _)⟩⟩

theorem expanderLoop_firstFrame {x : ExpanderLoopInput} {tapes : x.Tapes} {start : ℕ}
    {p : ExpanderLoopPhase x} (fresh : ExpanderLoopFresh x tapes start p) (clean : x.clean tapes)
    (inputs : ExpanderInputs x.n x.phi x.rho p.birth)
    {k : ℕ} (q : ExpanderLoopPhase x) (same : q = {p with childTick := k})
    (opened : (q.child tapes).done = false) (live : (q.child tapes).machine.halted = false)
    (yielded : q.program[(q.child tapes).machine.pc]? = some .yield)
    (first : (q.child tapes).outputs = []) :
    let o : Snapshot := ⟨p.birth, readOutput (q.child tapes).machine, (q.child tapes).work + 1⟩
    ExpanderPhaseFrame x.n x.phi x.rho x.eta o ∧
      ReweightedSubgraph x.n o.G o.H ∧ ((o.H.length : ℝ) ≤
        if p.sampled then sizeBudget x.childBudget x.n p.birth.length x.eta else p.birth.length) ∧
      ∃ v : ℕ,
        (v : ℝ) ≤ max ((11 + 22 * p.birth.length : ℕ) : ℝ) (initBudget x.childBudget x.n p.birth.length x.eta) ∧
        (o.work : ℝ) - v ≤ max 0 (updateBudget x.childBudget p.birth.length 0 x.eta) := by
  subst q
  let phase : ExpanderLoopPhase x := {p with childTick := k}
  change (phase.child tapes).outputs = [] at first
  have count : (phase.child tapes).outputs.length = p.seed.outputs.length := by rw [first]; rfl
  have graph : (phase.child tapes).G = p.birth :=
    expanderGraph_of_sameOutputCount p.program x.n p.birth.length p.birth.length x.eta
      p.birth (p.response tapes) (tapes p.slot) p.seed k count
  have resource := expanderLoop_privateFacts (p := phase) clean fresh.observed fresh.valid fresh.unit
    (graph.symm ▸ fresh.valid) opened live yielded
  obtain ⟨support, size, quality, work⟩ := resource
  rw [graph] at support size quality
  rw [first, List.length_nil, Nat.mul_zero, Nat.cast_zero] at work
  refine ⟨expanderLoop_snapshot (birth := p.birth) fresh.valid inputs fresh.valid inputs
    (List.Sublist.refl p.birth) ?_, support, size, work⟩
  rcases quality with exactOut | additive
  · exact Or.inl exactOut
  · exact Or.inr ⟨by change p.birth.length ≤ 2*p.birth.length; omega,
      initialMaxDegree_nonneg x.n p.birth, additive⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- Restart administration keeps the public prefix fixed. The new birth
starts with the same graph and with an untouched slot. -/
structure ExpanderReplacementEntry (x : ExpanderLoopInput) (tapes : x.Tapes)
    (afterReply : ℕ) (birth : Graph) (start : ℕ) (p : ExpanderLoopPhase x) : Prop where
  time : afterReply ≤ start
  graph : p.birth = birth
  message : p.prior = ([], [])
  choice : p.sampled = decide (x.n < birth.length)
  outputs : (x.run tapes start).1.outputs = (x.run tapes afterReply).1.outputs
  fresh : ExpanderLoopFresh x tapes start p

theorem expanderLoop_replacementReady {x : ExpanderLoopInput} {tapes : x.Tapes}
    {start tick firstWork id : ℕ} {p : ExpanderLoopPhase x}
    (d : ExpanderLoopDeletion x tapes tick firstWork id)
    (entry : ExpanderReplacementEntry x tapes (tick + 1) (x.run tapes (tick + 1)).1.G start p)
    (clean : x.clean tapes) (old : (x.run tapes tick).1.G.length + (x.run tapes tick).1.outputs.length = x.graph.length)
    (init : (firstWork : ℝ) ≤ initBudget x.budget x.n x.m x.eps)
    (size : ∀ k, let q : ExpanderLoopPhase x := {p with childTick := k}
      ((readOutput (q.child tapes).machine).length : ℝ) ≤
        (if p.sampled then sizeBudget x.childBudget x.n p.birth.length x.eta else p.birth.length) →
      ((readOutput (q.child tapes).machine).length : ℝ) ≤ sizeBudget x.budget x.n x.m x.eps)
    (accounted : ∀ k finish, (x.run tapes finish).1.outputs = (x.run tapes start).1.outputs →
      (x.run tapes finish).1.work = (x.run tapes start).1.work + (finish - start) →
      ({p with childTick := k}.child tapes).work = k →
      ((k+1 : ℕ) : ℝ) ≤
        max ((11 + 22 * p.birth.length : ℕ) : ℝ) (initBudget x.childBudget x.n p.birth.length x.eta) +
          max 0 (updateBudget x.childBudget p.birth.length 0 x.eta) →
      finish - start + 1 ≤ 103 * (x.bits + 2) ^ 2 * (k + 1) →
      (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) - firstWork ≤
        updateBudget x.budget x.m (x.run tapes finish).1.outputs.length x.eps) :
    ∃ finish next, start ≤ finish ∧ (x.run tapes finish).1.G = (x.run tapes (tick + 1)).1.G ∧
      ExpanderLoopReady x tapes finish firstWork next ∧ ExpanderFreshPassageData tapes start finish p next := by
  have inputs : ExpanderInputs x.n x.phi x.rho p.birth := entry.graph.symm ▸ d.inputs
  have balance : p.birth.length + (x.run tapes start).1.outputs.length = x.graph.length := by
    rw [entry.graph, entry.outputs, d.output, List.length_append, List.length_singleton]
    have := d.size
    omega
  obtain ⟨finish, work, next, time, graph, ready, data⟩ :=
    expanderLoop_freshReady entry.fresh clean entry.message inputs balance (by
      intro k finish q g prior out opened live fetched empty time childWork cost
      have outputs := prior.trans entry.outputs
      obtain ⟨frame, support, sizeBound, vFirst, vInit, vUpdate⟩ :=
        expanderLoop_firstFrame entry.fresh clean inputs q rfl opened live fetched empty
      have childBound : ((k+1 : ℕ) : ℝ) ≤
          max ((11 + 22 * p.birth.length : ℕ) : ℝ) (initBudget x.childBudget x.n p.birth.length x.eta) +
            max 0 (updateBudget x.childBudget p.birth.length 0 x.eta) := by
        change (((q.child tapes).work + 1 : ℕ) : ℝ) - vFirst ≤ _ at vUpdate
        rw [childWork] at vUpdate
        linarith
      refine ⟨firstWork, init, Or.inl (outputs.symm ▸ d.first), ?_, ?_⟩
      · intro j o found
        exact d.history j o (outputs ▸ found)
      · refine ⟨g.symm ▸ inputs, ?_, ?_, ?_, accounted k finish prior time childWork childBound cost⟩
        · simpa only [ExpanderPhaseFrame, g, out] using frame
        · simpa only [g, out] using support
        · rw [out]
          exact size k sizeBound)
  have sameOutput := ready.first
  have nonempty : (x.run tapes finish).1.outputs ≠ [] := by
    intro none
    have done := x.outputs_mono tapes ((entry.time).trans time)
    change (x.run tapes (tick + 1)).1.outputs.length ≤ (x.run tapes finish).1.outputs.length at done
    rw [none, d.output, List.length_nil, List.length_append, List.length_singleton] at done
    omega
  have firstEq : work = firstWork := by
    rcases sameOutput with same | ⟨none, _⟩
    · have publishedPrefix : (x.run tapes finish).1.outputs.head?.map Snapshot.work = some firstWork := by
        rw [data.outputs, entry.outputs]
        exact d.first
      exact Option.some.inj (same.symm.trans publishedPrefix)
    · exact (nonempty none).elim
  exact ⟨finish, next, time, graph.trans entry.graph, firstEq ▸ ready, data⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- In the read-only observer, only the slot selected by the current
draw advances. This proves that its counters agree with the untouched
state of a future slot throughout a passage. -/
theorem expanderLoop_otherRead {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (start finish : ℕ) (slot : Fin (x.slots+1)) (time : start ≤ finish)
    (different : ∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∈ schedulerDrawStates x.program →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot) :
    (p.trace tapes finish).2 slot = (p.trace tapes start).2 slot := by
  let read k := expanderBirthState x.program x.n x.m x.T x.eps x.graph x.strategy tapes k
  have project k : (read k).2 = (p.trace tapes k).2 :=
    (congrArg Prod.snd (expanderDeliveryTrace_projects x.addresses.publication x.program
      x.n x.m x.T x.eps x.graph x.strategy tapes k)).symm
  let step := routedReadStep (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u) tapes
  have advance i : (step^[i]) (read start) = read (start + i) := by
    change (step^[i]) ((step^[start]) ({G := x.graph}, fun _ => 0)) =
      (step^[start + i]) ({G := x.graph}, fun _ => 0)
    rw [Nat.add_comm start i, Function.iterate_add_apply]
  have states i : (read i).1 = (x.run tapes i).1 :=
    expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have avoiding (i : ℕ) (hi : i < finish-start) :
      ((step^[i]) (read start)).1 ∈ schedulerDrawStates x.program →
      schedulerActiveSlot x.slots ((step^[i]) (read start)).1 ≠ slot := by
    rw [advance, states]
    exact different (start+i) (by omega) (by omega)
  have same := expanderReadRun_preserves_other (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u)
    tapes (read start) slot (finish-start) avoiding
  change ((step^[finish-start]) (read start)).2 slot = (read start).2 slot at same
  rwa [advance, Nat.add_sub_of_le time, project, project] at same

theorem expanderLoop_otherPublications {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (start finish : ℕ) (slot : Fin (x.slots+1)) (time : start ≤ finish)
    (different : ∀ i, start ≤ i → i < finish → (x.run tapes i).1.machine.pc = x.addresses.publication →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot) :
    (p.trace tapes finish).1.2 slot = (p.trace tapes start).1.2 slot := by
  classical
  let hit i := (x.run tapes (start+i)).1.machine.pc = x.addresses.publication ∧
    schedulerActiveSlot x.slots (x.run tapes (start+i)).1 = slot
  have count := expanderDeliveryTrace_count x.addresses.publication x.program x.n x.m x.T x.eps
    x.graph x.strategy tapes slot start (finish-start)
  change (p.trace tapes (start+(finish-start))).1.2 slot = (p.trace tapes start).1.2 slot +
    ((List.range (finish-start)).filter fun i => decide (hit i)).length at count
  have empty : (List.range (finish-start)).filter (fun i => decide (hit i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨small, test⟩ := List.mem_filter.mp hi
    have iBound := List.mem_range.mp small
    have atEntry : hit i := of_decide_eq_true test
    exact different (start+i) (by omega) (by omega) atEntry.1 atEntry.2
  simpa only [Nat.add_sub_of_le time, empty, List.length_nil, Nat.add_zero] using count

/-- Supply the first-birth event with the input arrays at the first
observed entry of the chosen physical slot. -/
theorem expanderLoop_observeBirth {x : ExpanderLoopInput} {tapes : x.Tapes}
    {start : ℕ} {slot : Fin (x.slots+1)} {birth : Graph}
    (pc : (x.run tapes start).1.machine.pc = x.addresses.sampledChild)
    (opened : (x.run tapes start).1.done = false)
    (live : (x.run tapes start).1.machine.halted = false)
    (number : schedulerActiveSlot x.slots (x.run tapes start).1 = slot)
    (fresh : (expanderDeliveryTrace x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes
      start).2 slot = 0)
    (first : ∀ i < start, (x.run tapes i).1.machine.pc = x.addresses.sampledChild →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot)
    (arrays : ChildInputArrays (x.run tapes start).1.machine x.n birth.length x.eta birth ([], [])) :
    expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy slot tapes =
      (true, initialNatInput x.n birth.length birth) := by
  let read k := expanderBirthState x.program x.n x.m x.T x.eps x.graph x.strategy tapes k
  have states k : (read k).1 = (x.run tapes k).1 :=
    expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes k
  apply expanderBirthData_first_arrays x.program x.n x.m x.T x.addresses.sampledChild x.eps
    x.eta x.graph birth x.strategy slot tapes start
  · have counts := congrArg Prod.snd
      (expanderDeliveryTrace_projects x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes start)
    change (expanderDeliveryTrace x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes
      start).2 = (read start).2 at counts
    change expanderBirthHit _ _ (read start)
    unfold expanderBirthHit
    rw [states, ← counts]
    exact ⟨pc, opened, live, number, fresh⟩
  · intro i hi h
    change expanderBirthHit _ _ (read i) at h
    unfold expanderBirthHit at h
    rw [states] at h
    exact first i hi h.1 h.2.2.2.1
  · change ChildInputArrays (read start).1.machine _ _ _ _ _
    rwa [states]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Attach the first-entry observation to a concrete endpoint of the
restart setup. The bank is chosen at rotation and used only at entry. -/
theorem expanderLoop_freshOfInstall {x : ExpanderLoopInput} {tapes : x.Tapes}
    {afterReply committed start ticks : ℕ} {birth : Graph} {slot : Fin (x.slots+1)}
    (time : afterReply ≤ committed) (advance : start = committed+ticks)
    (layout : ExpanderCommittedLayout (x := x) (x.run tapes committed).1 birth)
    (installed : ExpanderInstalledLayout (x := x) (x.run tapes committed).1 (x.run tapes start).1 birth ticks)
    (untouched : ∀ i < start, (x.run tapes i).1.machine.pc = x.addresses.sampledChild →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot)
    (sNum : (x.run tapes committed).1.machine.nr 1 + 1 = slot.val) (positive : 0 < slot.val)
    (graph : (x.run tapes committed).1.G = birth)
    (outputs : (x.run tapes committed).1.outputs = (x.run tapes afterReply).1.outputs)
    (valid : ValidGraph x.n birth) (unit : UnweightedInput birth) (capacity : birth.length ≤ x.m)
    (tape : (x.run tapes start).2 slot = tapes slot)
    (reads : (expanderDeliveryTrace x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes
      start).2 slot = 0)
    (publications : (expanderDeliveryTrace x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes
      start).1.2 slot = 0) :
    ∃ p, ExpanderReplacementEntry x tapes afterReply birth start p := by
  let p : ExpanderLoopPhase x := ⟨birth, slot, decide (x.n < birth.length), 0, start, ([], [])⟩
  have slotReg := installed.slot.trans sNum
  have slotAt : schedulerActiveSlot x.slots (x.run tapes start).1 = p.slot := by
    unfold schedulerActiveSlot
    rw [slotReg, dif_pos slot.isLt]
  have entry := installed.entry
  have bits := (installed.controls 2 (by decide)).trans layout.bits
  have outside (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 20) :
      3*birth.length < (x.run tapes start).1.machine.nr j := by
    rw [installed.controls j (by omega)]
    exact layout.outside j lo hi
  have seen (sampled : p.sampled = true) :
      expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy slot tapes =
        (true, initialNatInput x.n birth.length birth) := by
    have dense : x.n < birth.length := of_decide_eq_true sampled
    have atEntry : (x.run tapes start).1.machine.pc = x.addresses.sampledChild := by
      rwa [if_neg (Nat.not_le_of_gt dense)] at entry
    exact expanderLoop_observeBirth atEntry installed.openState installed.live slotAt reads untouched installed.input
  refine ⟨p, by omega, rfl, rfl, rfl, installed.publishedPrefix.trans outputs, ?_⟩
  refine ⟨?_, installed.openState, installed.live, installed.graph.trans graph, valid, unit, capacity, seen,
    installed.virtual, installed.input, slotAt, ?_, tape, installed.log, installed.zeroLog, installed.flag,
    installed.capacity, bits, ?_, slotReg, positive, (installed.controls 62 (by decide)).trans layout.labels,
    (installed.controls 60 (by decide)).trans layout.count, ?_, ?_, outside, reads, publications, installed.zeros⟩
  · unfold ExpanderLoopPhase.entry
    by_cases dense : x.n < birth.length
    · simpa [p, dense, Nat.not_le_of_gt dense] using entry
    · simpa [p, dense, Nat.le_of_not_gt dense] using entry
  · rw [slotReg, bits]
    exact (Nat.le_of_lt_succ slot.isLt).trans_lt (capacity_lt_two_pow_bits x.slots)
  · rw [installed.controls 56 (by decide)]
    exact layout.metaRegion.trans layout.metaBelowFloor
  · rw [installed.controls 17 (by decide), installed.controls 21 (by decide), installed.controls 19 (by decide)]
    exact layout.sep
  · rw [installed.controls 19 (by decide), installed.controls 56 (by decide)]
    exact layout.room

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderStartupSeed (D q K : ℕ) : OnlineProgram :=
  let A := expanderCoordinatorAddresses D q K
  expanderLocalCapacity.map .core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild A.exactChild A.sampledChild]

@[irreducible] private def expanderStartupProgram (D q K : ℕ) : OnlineProgram :=
  expanderDenseBootstrap (expanderInitialDispatch 10 10) (expanderStartupSeed D q K)
    D q K (expanderCoordinatorAddresses D q K).initialization

theorem expanderCompiled_prefix (front child suffix : OnlineProgram) (callback : ℕ) :
    front <+: compiledSchedulerChild front callback child suffix := by
  unfold compiledSchedulerChild
  exact List.prefix_append _ _ |>.trans (List.prefix_append _ _) |>.trans (List.prefix_append _ _)

theorem expanderStartup_prefix (D q K : ℕ) :
    expanderStartupProgram D q K <+: expanderCoordinatorProgram D q K := by
  unfold expanderStartupProgram expanderStartupSeed
  have shape (pre seed : OnlineProgram) (start : ℕ) :
      expanderDenseBootstrap pre seed D q K start = expanderDenseBootstrap pre [] D q K start ++ seed := by
    simp only [expanderDenseBootstrap, List.append_assoc, List.append_nil]
  rw [shape]
  unfold expanderCoordinatorProgram expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  exact (expanderCompiled_prefix _ _ _ _).trans
    ((expanderCompiled_prefix _ _ _ _).trans (expanderCompiled_prefix _ _ _ _))

theorem expanderStartup_length (D q K : ℕ) :
    (expanderStartupProgram D q K).length = (expanderCoordinatorAddresses D q K).sampledChild := by
  unfold expanderStartupProgram expanderStartupSeed expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_nil, schedulerBootCode_length, Nat.add_assoc, Nat.add_zero, Nat.zero_add,
    List.length_cons]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderSlotIncrement : OnlineInstruction → Prop
  | .core (.natAdd d x y) => d = 1 ∧ x = 1 ∧ y = 8
  | _ => False

/-- Only the explicit rotation may change the active slot after boot. -/
def ExpanderSlotInstruction (op : OnlineInstruction) : Prop :=
  destination op ≠ some (false, 1) ∨ expanderSlotIncrement op

theorem expanderSlotIncrement_eq {op : OnlineInstruction} (h : expanderSlotIncrement op) :
    op = .core (.natAdd 1 1 8) := by
  cases op with
  | core i =>
    cases i <;> simp_all [expanderSlotIncrement]
  | _ => simp [expanderSlotIncrement] at h

theorem expanderContext_noSelector (atPC : ℕ) (bank store : Bool) (a v : ℕ) :
    ∀ op ∈ contextAccessBlock atPC bank store a v, destination op ≠ some (false, 1) := by
  have reloc (base : ℕ) (op : ArithmeticInstruction) :
      writtenRegister (relocateBranch base op) = writtenRegister op := by cases op <;> rfl
  have vne : childReg v ≠ 1 := by unfold childReg; omega
  intro op h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    change writtenRegister (relocateBranch atPC i) ≠ _
    rw [reloc]
    have dest := List.mem_map_of_mem (f := writtenRegister) hi
    intro written
    rw [written] at dest
    cases bank <;> cases store <;>
      simp [childContextMemoryCode, dataPrelude, dataTail, childDataAddressCode,
        registerLoadTail, contextMemoryCode, contextAddressCode, contextAccess,
        List.map_map, Function.comp_def, reloc, relocateBranch, writtenRegister, Ne.symm vne] at dest
  · cases store
    · simp at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simp [appendStoreLogCode] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [destination, writtenRegister]

theorem expanderChildInstr_noSelector (entry : ℕ → ℕ) (callback pc : ℕ) (op : OnlineInstruction) :
    ∀ ins ∈ schedulerChildOp entry callback pc op, destination ins ≠ some (false, 1) := by
  have child (j : ℕ) : childReg j ≠ 1 := by unfold childReg; omega
  have input (bank : Bool) (reg len dst addr : ℕ) :
      ∀ ins ∈ (virtualReadCode bank (entry pc) reg len dst addr).map .core,
        destination ins ≠ some (false, 1) := by
    intro ins h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    cases bank <;> simp [virtualReadCode] at hi <;>
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [destination, writtenRegister, child]
  intro ins h
  cases op with
  | core c =>
    cases c <;> simp only [schedulerChildOp, compileChildOp] at h
    all_goals first
      | exact expanderContext_noSelector _ _ _ _ _ ins h
      | (rcases List.mem_singleton.mp h with rfl; simp [destination, writtenRegister, child])
  | inputNat dst addr => exact input false 17 21 dst addr ins h
  | inputReal dst addr => exact input true 18 22 dst addr ins h
  | updateNat dst addr => exact input false 19 23 dst addr ins h
  | updateReal dst addr => exact input true 20 24 dst addr ins h
  | uniform dst =>
    rcases List.mem_singleton.mp h with rfl
    simp [destination]
  | yield =>
    simp only [schedulerChildOp, childPauseCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [destination, writtenRegister]

theorem expanderChildBody_slot (lower start callback : ℕ) (P : OnlineProgram)
    (placed : lower ≤ start) (after : lower ≤ callback) :
    ∀ op ∈ childBody start callback P, SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op := by
  intro op h
  refine ⟨childBodyTargets lower start callback P placed after op h, Or.inl ?_⟩
  simp only [childBody, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · unfold blocks at h
    obtain ⟨ops, hOps, belongs⟩ := List.mem_flatten.mp h
    obtain ⟨i, _, eq⟩ := List.mem_mapIdx.mp hOps
    rw [← eq] at belongs
    exact expanderChildInstr_noSelector _ _ _ _ _ belongs
  · simp [destination, writtenRegister]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderPlace_slot (A : List ArithmeticInstruction) {lower base : ℕ}
    (placed : lower ≤ base)
    (writes : ∀ op ∈ A, destination (.core op) ≠ some (false, 1)) :
    ∀ op ∈ expanderCoreAt base A, SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op := by
  intro op h
  refine ⟨coreAt_targets placed A op h, Or.inl ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  have eq : writtenRegister (relocateBranch base a) = writtenRegister a := by cases a <;> rfl
  simpa only [destination, eq] using writes a ha

theorem expanderRestore_noSelector (base : ℕ) (regs : List (Bool × ℕ)) :
    ∀ op ∈ (restoreChildRegistersCode base regs).map OnlineInstruction.core,
      destination op ≠ some (false, 1) := by
  induction regs generalizing base with
  | nil => simp [restoreChildRegistersCode]
  | cons p rs ih =>
    obtain ⟨bank, r⟩ := p
    intro op h
    simp only [restoreChildRegistersCode, List.map_append, List.mem_append] at h
    rcases h with block | rest
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp block
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      have eq b (op : ArithmeticInstruction) :
          writtenRegister (relocateBranch b op) = writtenRegister op := by cases op <;> rfl
      change writtenRegister (relocateBranch base a) ≠ _
      rw [eq]
      have dst : childReg r ≠ 1 := by unfold childReg; omega
      intro hw
      have m := List.mem_map_of_mem (f := writtenRegister) ha
      rw [hw] at m
      cases bank <;> simp [registerLoadCode, registerLoadPrelude, registerLoadTail,
        contextMemoryCode, contextAddressCode, contextAccess, List.map_map,
        Function.comp_def, eq, relocateBranch, writtenRegister, Ne.symm dst] at m
    · exact ih _ _ rest

theorem expanderResume_noSelector (base : ℕ) (targets : List ℕ) :
    ∀ op ∈ (resumeDispatchCode base targets).map OnlineInstruction.core,
      destination op ≠ some (false, 1) := by
  induction targets generalizing base with
  | nil => simp [resumeDispatchCode, destination, writtenRegister]
  | cons target rest ih =>
    intro op h
    simp only [resumeDispatchCode, List.map_append, List.mem_append] at h
    rcases h with here | rest
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with rfl | rfl | rfl <;> simp [destination, writtenRegister]
    · exact ih _ _ rest

theorem expanderPublish_slot (lower base resume : ℕ)
    (placed : lower ≤ base) (after : lower ≤ resume) :
    ∀ op ∈ expanderPhasePublish base resume,
      SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op := by
  intro op h
  simp only [expanderPhasePublish, List.mem_append, List.mem_singleton] at h
  rcases h with (((rfl | rd) | deletion) | reset) | rfl
  · exact ⟨trivial, Or.inl (by decide)⟩
  · simp [expanderReadDeletion] at rd
    rcases rd with rfl | rfl <;> exact ⟨trivial, Or.inl (by decide)⟩
  · have cert : ∀ a ∈ childDeletionCode, SchedulerTargetsAtLeast lower (.core a) ∧
          ExpanderSlotInstruction (.core a) := by
      simp [childDeletionCode, SchedulerTargetsAtLeast, ExpanderSlotInstruction, expanderSlotIncrement, destination, writtenRegister]
    obtain ⟨i, mi, rfl⟩ := List.mem_map.mp deletion
    exact cert _ mi
  · exact expanderPlace_slot expanderDeliveryResetCode (by omega) (by decide) _ reset
  · exact ⟨after, Or.inl (by simp [destination, writtenRegister])⟩

theorem expanderRestart_slot (lower base exactEntry sampledEntry : ℕ)
    (regs : List (Bool × ℕ)) (placed : lower ≤ base)
    (exactIn : lower ≤ exactEntry) (sampledIn : lower ≤ sampledEntry) :
    ∀ op ∈ expanderRestartContinuation base exactEntry sampledEntry regs,
      SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op := by
  let rows := expanderCoreAt base expanderRestartCopyCode
  let header := expanderCoreAt (base + rows.length) expanderRestartHeaderCode
  let setup := rows ++ header ++ expanderClearLimit.map OnlineInstruction.core
  let clear := expanderCoreAt (base + setup.length) expanderClearOutputCode
  let rotate := setup ++ clear ++ expanderRotatePhase.map OnlineInstruction.core
  let restore := restoreChildRegistersCode (base + rotate.length) regs
  simp only [expanderRestartContinuation]
  change ∀ op ∈ rotate ++ restore.map .core ++
    expanderCoreAt (base + rotate.length + restore.length) storeLogArenaCode ++
    expanderRestoreCoefficient.map .core ++ expanderSeedPhaseCode.map .core ++
      [expanderSelectChild exactEntry sampledEntry], _
  simp only [rotate, setup, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact expanderPlace_slot _ placed (by decide)
  · exact expanderPlace_slot _ (by omega) (by decide)
  · simp [expanderClearLimit, SchedulerTargetsAtLeast, ExpanderSlotInstruction, destination, writtenRegister]
  · exact expanderPlace_slot _ (by omega) (by decide)
  · simp [expanderRotatePhase, SchedulerTargetsAtLeast, ExpanderSlotInstruction, expanderSlotIncrement, destination, writtenRegister]
  · intro op h
    exact ⟨restoreRegisters_targets _ _ _ (by omega) op h, Or.inl (expanderRestore_noSelector _ _ op h)⟩
  · exact expanderPlace_slot _ (by omega) (by decide)
  · simp [expanderRestoreCoefficient, SchedulerTargetsAtLeast, ExpanderSlotInstruction, destination, writtenRegister]
  · simp [expanderSeedPhaseCode, SchedulerTargetsAtLeast, ExpanderSlotInstruction, destination, writtenRegister]
  · refine ⟨?_, fun _ => trivial⟩
    exact ⟨show lower ≤ exactEntry ∧ lower ≤ sampledEntry from ⟨exactIn, sampledIn⟩,
      Or.inl (by simp [expanderSelectChild, destination, writtenRegister])⟩

/-- The post-boot suffix stays in the linked children and coordinator,
and only the rotation instruction writes the slot register. -/
theorem expanderCoordinator_slotSuffix (D q K : ℕ) :
    ∃ front tail : OnlineProgram, front.length = (expanderCoordinatorAddresses D q K).sampledChild ∧
      expanderCoordinatorProgram D q K = front ++ tail ∧
      ∀ op ∈ tail, SchedulerTargetsAtLeast front.length op ∧ ExpanderSlotInstruction op := by
  unfold expanderCoordinatorProgram expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  let sampled := configurableAdditiveProgram 2000 2001
  let exactChild := exactStorageOnlineProgram
  let scan := expanderRestartScanChild
  let init := (expanderDenseBootstrap (expanderInitialDispatch 10 10) [] D q K 0).length
  let lo := init + (expanderLocalCapacity.length + expanderSeedPhaseCode.length + 1)
  let ex := schedulerChildEntry lo sampled sampled.length + 1
  let sc := schedulerChildEntry ex exactChild exactChild.length + 1
  let cb := schedulerChildEntry sc scan scan.length + 1
  let disp := cb + 4
  let replay := disp + expanderCoordinatorDispatchCode.length + 3
  let output := replay + expanderPrepareReplayCode.length
  let pub := output + expanderOutputLogCode.length
  let resume := pub + (expanderPhasePublish 0 0).length
  let targets := expanderResumeTargets lo sampled ++ expanderResumeTargets ex exactChild
  let restart := resume + (resumeDispatchCode resume targets).length
  let clipped := schedulerChildEntry lo sampled ((exactEntryPrefix 0).length + exactStorageYieldAddress + 1)
  let front := expanderDenseBootstrap (expanderInitialDispatch 10 10) [] D q K init ++
    (expanderLocalCapacity.map .core ++ expanderSeedPhaseCode.map .core ++ [expanderSelectChild ex lo])
  let callback : OnlineProgram := [.core (.natConst 8 clipped), .core (.natBranch 54 8 replay (cb+2))] ++
    expanderPhaseCallback replay disp
  let dispatch := expanderCoreAt disp expanderCoordinatorDispatchCode ++
    [.core (.jump replay), .core (.jump sc), .core (.jump sc)]
  let publish := expanderCoreAt replay expanderPrepareReplayCode ++
    expanderCoreAt output expanderOutputLogCode ++ expanderPhasePublish pub resume
  let resumeBlock := (resumeDispatchCode resume targets).map OnlineInstruction.core
  let tail := childBody lo cb sampled ++ childBody ex replay exactChild ++ childBody sc restart scan ++
    callback ++ dispatch ++ publish ++ resumeBlock ++
    expanderRestartContinuation restart ex lo (switchRegistersWithStrength (exactChild ++ scan) sampled)
  have frontLen : front.length = lo := by
    simp [front, lo, init, expanderDenseBootstrap, embedCoreBlock, schedulerBootCode_length,
      List.length_append, Nat.add_assoc]
  have exGE : lo ≤ ex := by unfold ex schedulerChildEntry; omega
  have scGE : ex ≤ sc := by unfold sc schedulerChildEntry; omega
  have cbGE : sc ≤ cb := by unfold cb schedulerChildEntry; omega
  have replayGE : cb ≤ replay := by dsimp [replay, disp]; omega
  have resumeGE : replay ≤ resume := by dsimp [resume, pub, output]; omega
  have restartGE : resume ≤ restart := Nat.le_add_right _ _
  have lex : lo ≤ sc := exGE.trans scGE
  have lcb : lo ≤ cb := lex.trans cbGE
  have lr : lo ≤ replay := lcb.trans replayGE
  have lresume : lo ≤ resume := lr.trans resumeGE
  refine ⟨front, tail, frontLen, ?_, ?_⟩
  · change compiledSchedulerChild
      (compiledSchedulerChild (compiledSchedulerChild front cb sampled []) replay exactChild [])
      restart scan (callback ++ dispatch ++ publish ++ resumeBlock ++ _) = front ++ tail
    have first : (compiledSchedulerChild front cb sampled []).length = ex := by
      simp only [expanderCompiledChild_length, frontLen, List.length_nil, Nat.add_zero, ex]
    have second : (compiledSchedulerChild (compiledSchedulerChild front cb sampled []) replay exactChild []).length = sc := by
      simp only [expanderCompiledChild_length, first, List.length_nil, Nat.add_zero, sc]
    have link (leading child suffix : OnlineProgram) (callback : ℕ) :
        compiledSchedulerChild leading callback child suffix =
          leading ++ childBody leading.length callback child ++ suffix := by
      simp only [compiledSchedulerChild, childBody, List.append_assoc]
    rw [link, second]
    rw [link, first, List.append_nil]
    rw [link, frontLen, List.append_nil]
    simp only [tail, List.append_assoc]
    rfl
  rw [frontLen]
  simp only [tail, List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact expanderChildBody_slot _ _ _ _ le_rfl lcb
  · exact expanderChildBody_slot _ _ _ _ exGE lr
  · exact expanderChildBody_slot _ _ _ _ lex (lresume.trans restartGE)
  · simp [callback, expanderPhaseCallback, SchedulerTargetsAtLeast, ExpanderSlotInstruction,
      destination, writtenRegister, lr, show lo ≤ cb+2 by omega, show lo ≤ disp by dsimp [disp]; omega]
  · simp only [dispatch, List.forall_mem_append]
    refine ⟨expanderPlace_slot _ (by dsimp [disp]; omega) (by decide), ?_⟩
    simp [SchedulerTargetsAtLeast, ExpanderSlotInstruction, expanderSlotIncrement, destination, writtenRegister, lr, lex]
  · simp only [publish, List.forall_mem_append]
    exact ⟨⟨expanderPlace_slot _ lr (by decide), expanderPlace_slot _ (lr.trans (Nat.le_add_right _ _))
      (by decide)⟩, expanderPublish_slot _ _ _ (by dsimp [pub, output]; omega) lresume⟩
  · have targetLo : ∀ t ∈ targets, lo ≤ t := by
      intro t ht
      simp only [targets, expanderResumeTargets, List.mem_append] at ht
      rcases ht with h | h
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        simp [schedulerChildEntry]
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact exGE.trans (Nat.le_add_right _ _)
    intro op h
    exact ⟨schedulerResume_targets _ _ _ lresume targetLo op h, Or.inl (expanderResume_noSelector _ _ op h)⟩
  · exact expanderRestart_slot _ _ _ _ _ (lresume.trans restartGE) exGE le_rfl

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderSelector_online (P : OnlineProgram) (n m T lower : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : lower ≤ s.machine.pc)
    (safe : ∀ op, P[s.machine.pc]? = some op → SchedulerTargetsAtLeast lower op ∧ ExpanderSlotInstruction op) :
    let t := onlineStep P n m 0 T eps G true S tape s
    lower ≤ t.machine.pc ∧ s.machine.nr 1 ≤ t.machine.nr 1 := by
  by_cases stop : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, stop, hPC]
  have opened := Bool.eq_false_iff.mpr (not_or.mp stop).1
  have live := Bool.eq_false_iff.mpr (not_or.mp stop).2
  cases fetch : P[s.machine.pc]? with
  | none => simpa [onlineStep, stop, fetch] using hPC
  | some op =>
    obtain ⟨targets, writes⟩ := safe op fetch
    cases op with
    | core c =>
      have f : (onlineCoreCode P)[s.machine.pc]? = some c := by simp [onlineCoreCode, fetch]
      rw [onlineStep_core_fetch P n m 0 T eps G true S tape s c opened live fetch]
      change lower ≤ (arithmeticStep (onlineCoreCode P) s.machine).pc ∧
        s.machine.nr 1 ≤ (arithmeticStep (onlineCoreCode P) s.machine).nr 1
      rcases writes with preserve | add
      · change writtenRegister c ≠ some (false, 1) at preserve
        cases c <;> simp_all [arithmeticStep, SchedulerTargetsAtLeast, writtenRegister, Function.update_apply] <;>
          (try split) <;> (try simp_all [Function.update_apply]) <;> omega
      · cases OnlineInstruction.core.inj (expanderSlotIncrement_eq add)
        simp [arithmeticStep, f, live, Function.update_apply]
        omega
    | yield =>
      simp only [onlineStep, stop, if_false, fetch]
      split <;> (try split) <;> exact ⟨hPC.trans (Nat.le_succ _), le_rfl⟩
    | inputNat d a =>
      rcases writes with keep | bad
      · have ne : 1 ≠ d := by intro h; subst d; exact keep rfl
        simp [onlineStep, stop, fetch, Function.update_apply, ne, hPC.trans (Nat.le_succ _)]
      · cases expanderSlotIncrement_eq bad
    | updateNat d a =>
      rcases writes with keep | bad
      · have ne : 1 ≠ d := by intro h; subst d; exact keep rfl
        simp [onlineStep, stop, fetch, Function.update_apply, ne, hPC.trans (Nat.le_succ _)]
      · cases expanderSlotIncrement_eq bad
    | _ => simp [onlineStep, stop, fetch, hPC.trans (Nat.le_succ _)]

theorem expanderLoop_slotStep (x : ExpanderLoopInput) (current : InteractionState × x.Tapes)
    (pastBoot : x.addresses.sampledChild ≤ current.1.machine.pc) :
    x.addresses.sampledChild ≤ (x.step current).1.machine.pc ∧
      current.1.machine.nr 1 ≤ (x.step current).1.machine.nr 1 := by
  obtain ⟨front, tail, length, layout, safe⟩ := expanderCoordinator_slotSuffix x.D x.q x.strength
  have cert op (fetch : x.program[current.1.machine.pc]? = some op) :
      SchedulerTargetsAtLeast x.addresses.sampledChild op ∧ ExpanderSlotInstruction op := by
    rw [← length]
    change (expanderCoordinatorProgram x.D x.q x.strength)[current.1.machine.pc]? = some op at fetch
    rw [layout, List.getElem?_append_right (by rwa [length])] at fetch
    exact safe _ (List.mem_of_getElem? fetch)
  unfold ExpanderLoopInput.step optionalSchedulerDraw
  split <;> exact expanderSelector_online _ _ _ _ _ _ _ _ _ current.1 pastBoot cert

theorem expanderLoop_slotForward (x : ExpanderLoopInput) (tapes : x.Tapes) {lo hi : ℕ}
    (time : lo ≤ hi) (pastBoot : x.addresses.sampledChild ≤ (x.run tapes lo).1.machine.pc) :
    x.addresses.sampledChild ≤ (x.run tapes hi).1.machine.pc ∧
      (x.run tapes lo).1.machine.nr 1 ≤ (x.run tapes hi).1.machine.nr 1 := by
  induction hi, time using Nat.le_induction with
  | base => exact ⟨pastBoot, le_rfl⟩
  | succ i _ ind =>
    rw [x.run_add, Function.iterate_one]
    obtain ⟨pc, number⟩ := expanderLoop_slotStep x (x.run tapes i) ind.1
    exact ⟨pc, ind.2.trans number⟩

theorem expanderLoop_slotBetween {x : ExpanderLoopInput} {tapes : x.Tapes} {lo hi : ℕ}
    {slot : Fin (x.slots+1)} (entry : x.addresses.sampledChild ≤ (x.run tapes lo).1.machine.pc)
    (left : (x.run tapes lo).1.machine.nr 1 = slot.val)
    (right : (x.run tapes hi).1.machine.nr 1 = slot.val) :
    ∀ i, lo ≤ i → i ≤ hi → schedulerActiveSlot x.slots (x.run tapes i).1 = slot := by
  intro i ilo ihi
  obtain ⟨pc, a⟩ := expanderLoop_slotForward x tapes ilo entry
  have b := (expanderLoop_slotForward x tapes ihi pc).2
  rw [left] at a
  rw [right] at b
  have equal := Nat.le_antisymm b a
  unfold schedulerActiveSlot
  rw [equal, dif_pos slot.isLt]

theorem expanderLoop_slotAbsent {x : ExpanderLoopInput} {tapes : x.Tapes} {hi : ℕ}
    {j : Fin (x.slots+1)} (later : (x.run tapes hi).1.machine.nr 1 < j.val) :
    ∀ i ≤ hi, x.addresses.sampledChild ≤ (x.run tapes i).1.machine.pc →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ j := by
  intro i h pastBoot equal
  have before := (expanderLoop_slotForward x tapes h pastBoot).2.trans_lt later
  have valid : (x.run tapes i).1.machine.nr 1 < x.slots+1 := before.trans j.isLt
  unfold schedulerActiveSlot at equal
  rw [dif_pos valid] at equal
  exact (Nat.ne_of_lt before) (congrArg Fin.val equal)

theorem expanderLoop_afterBootAtDraw (x : ExpanderLoopInput) (s : InteractionState)
    (draw : s ∈ schedulerDrawStates x.program) :
    x.addresses.sampledChild ≤ s.machine.pc := by
  obtain ⟨r, fetch⟩ := draw.2.2
  by_contra! before
  have front := expanderStartup_prefix x.D x.q x.strength
  obtain ⟨tail, layout⟩ := front
  change (expanderCoordinatorProgram x.D x.q x.strength)[s.machine.pc]? = some (.uniform r) at fetch
  rw [← layout, List.getElem?_append_left (by rwa [expanderStartup_length])] at fetch
  have belongs := List.mem_of_getElem? fetch
  simp [expanderStartupProgram, expanderStartupSeed, expanderDenseBootstrap, embedCoreBlock,
    expanderInitialDispatch, schedulerBootCode, samplingStrengthCode, coreAt, decomposerInputSetup,
    decomposerDimensions, copyDecomposerNatCode, writeUnitWeights, expanderSelectChild] at belongs

theorem expanderLoop_afterBootAtPublic (x : ExpanderLoopInput) :
    x.addresses.sampledChild ≤ x.addresses.publication := by
  unfold ExpanderLoopInput.addresses expanderCoordinatorAddresses expanderCoordinatorAssembly
  simp only [schedulerChildEntry]
  omega

theorem expanderLoop_afterBootAtExact (x : ExpanderLoopInput) :
    x.addresses.sampledChild ≤ x.addresses.exactChild := by
  unfold ExpanderLoopInput.addresses expanderCoordinatorAddresses expanderCoordinatorAssembly
  simp only [schedulerChildEntry]
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Each machine destination is either a coordinator register or the
physical register of a tracked virtual destination. -/
def ExpanderDestFits (regs : List (Bool × ℕ)) : Option (Bool × ℕ) → Prop
  | none => True
  | some (bank, i) => i < 64 ∨ (bank, i - 64) ∈ regs

theorem expanderDest_virtual (regs : List (Bool × ℕ)) (bank : Bool) (j : ℕ)
    (h : (bank, j) ∈ regs) : ExpanderDestFits regs (some (bank, childReg j)) := by
  apply Or.inr
  simpa [childReg] using h

theorem expanderDest_context (regs : List (Bool × ℕ))
    (atPC : ℕ) (bank store : Bool) (a v : ℕ) (track : store = false → (bank, v) ∈ regs) :
    ∀ op ∈ contextAccessBlock atPC bank store a v, ExpanderDestFits regs (destination op) := by
  have reloc (base : ℕ) (op : ArithmeticInstruction) :
      writtenRegister (relocateBranch base op) = writtenRegister op := by cases op <;> rfl
  intro op h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    change ExpanderDestFits regs (writtenRegister (relocateBranch atPC i))
    rw [reloc]
    have good (bank store : Bool) (write : store = false → (bank, v) ∈ regs) :
        ∀ j ∈ childContextMemoryCode bank store a v, ExpanderDestFits regs (writtenRegister j) := by
      cases bank <;> cases store <;>
        simp [childContextMemoryCode, dataPrelude, dataTail, childDataAddressCode, registerLoadTail,
          contextMemoryCode, contextAddressCode, contextAccess, List.forall_mem_append, List.forall_mem_map,
          reloc, relocateBranch, writtenRegister, ExpanderDestFits, childReg, write]
    exact good bank store track i hi
  · cases store
    · simp at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simp [appendStoreLogCode] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [destination, writtenRegister, ExpanderDestFits]

theorem expanderDest_compiledInstruction (regs : List (Bool × ℕ))
    (entry : ℕ → ℕ) (callback pc : ℕ) (op : OnlineInstruction)
    (track : ∀ r, destination op = some r → r ∈ regs) :
    ∀ ins ∈ schedulerChildOp entry callback pc op, ExpanderDestFits regs (destination ins) := by
  have read (bank : Bool) (base len dst addr : ℕ) (target : (bank, dst) ∈ regs) :
      ∀ ins ∈ (virtualReadCode bank (entry pc) base len dst addr).map OnlineInstruction.core,
        ExpanderDestFits regs (destination ins) := by
    intro ins h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    cases bank <;> simp [virtualReadCode] at hi <;> rcases hi with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [destination, writtenRegister]
      first | exact expanderDest_virtual _ _ _ target | simp [ExpanderDestFits]
  intro ins h
  cases op with
  | core c =>
    cases c <;> simp only [schedulerChildOp, compileChildOp] at h
    all_goals first
      | (apply expanderDest_context _ _ _ _ _ _ _ ins h; intro hs; first | exact track _ rfl | cases hs)
      | (rcases List.mem_singleton.mp h with rfl
         simp only [destination, writtenRegister]
         first | exact expanderDest_virtual _ _ _ (track _ rfl) | simp [ExpanderDestFits])
  | inputNat dst addr => exact read false 17 21 dst addr (track _ rfl) ins h
  | inputReal dst addr => exact read true 18 22 dst addr (track _ rfl) ins h
  | updateNat dst addr => exact read false 19 23 dst addr (track _ rfl) ins h
  | updateReal dst addr => exact read true 20 24 dst addr (track _ rfl) ins h
  | uniform dst =>
    rcases List.mem_singleton.mp h with rfl
    exact expanderDest_virtual _ _ _ (track _ rfl)
  | yield =>
    simp only [schedulerChildOp, childPauseCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [destination, writtenRegister, ExpanderDestFits]

theorem expanderDest_childBody (regs : List (Bool × ℕ)) (start callback : ℕ) (P : OnlineProgram)
    (track : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs) :
    ∀ op ∈ childBody start callback P, ExpanderDestFits regs (destination op) := by
  intro op h
  simp only [childBody, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · unfold blocks at h
    obtain ⟨ops, hOps, belongs⟩ := List.mem_flatten.mp h
    obtain ⟨i, hi, eq⟩ := List.mem_mapIdx.mp hOps
    rw [← eq] at belongs
    exact expanderDest_compiledInstruction regs _ _ _ _ (track _ (List.getElem_mem hi)) _ belongs
  · simp [destination, writtenRegister, ExpanderDestFits]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def LowDestination (r : Option (Bool × ℕ)) : Prop :=
  match r with
  | none => True
  | some (_, d) => d < 64

private instance (d : Option (Bool × ℕ)) : Decidable (LowDestination d) := by
  cases d with
  | none => simp only [LowDestination]; infer_instance
  | some p => obtain ⟨bank, j⟩ := p; simp only [LowDestination]; infer_instance

theorem low_dest_fits (regs : List (Bool × ℕ)) {r : Option (Bool × ℕ)} (h : LowDestination r) :
    ExpanderDestFits regs r := by
  cases r with
  | none => trivial
  | some p => obtain ⟨bank, j⟩ := p; exact Or.inl h

theorem expander_core_dest_relocate (base : ℕ) (op : ArithmeticInstruction) :
    writtenRegister (relocateBranch base op) = writtenRegister op := by cases op <;> rfl

theorem placeFits (regs : List (Bool × ℕ)) (base : ℕ) (code : List ArithmeticInstruction)
    (safe : ∀ a ∈ code, LowDestination (writtenRegister a)) :
    ∀ op ∈ expanderCoreAt base code, ExpanderDestFits regs (destination op) := by
  intro op h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  simp only [destination, expander_core_dest_relocate]
  exact low_dest_fits regs (safe a ha)

theorem mapFits (regs : List (Bool × ℕ)) (code : List ArithmeticInstruction)
    (safe : ∀ a ∈ code, LowDestination (writtenRegister a)) :
    ∀ op ∈ code.map OnlineInstruction.core, ExpanderDestFits regs (destination op) := by
  intro op h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact low_dest_fits regs (safe a ha)

theorem restoreFits (regs live : List (Bool × ℕ)) (base : ℕ)
    (includes : ∀ r ∈ live, r ∈ regs) :
    ∀ op ∈ (restoreChildRegistersCode base live).map OnlineInstruction.core,
      ExpanderDestFits regs (destination op) := by
  induction live generalizing base with
  | nil => simp [restoreChildRegistersCode]
  | cons p ps ih =>
    obtain ⟨bank, j⟩ := p
    have known : (bank, j) ∈ regs := includes _ (by simp)
    have rest : ∀ r ∈ ps, r ∈ regs := fun r h => includes _ (List.mem_cons_of_mem _ h)
    intro op h
    simp only [restoreChildRegistersCode, List.map_append, List.mem_append] at h
    rcases h with here | later
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp here
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      simp only [destination, expander_core_dest_relocate]
      have safe : ∀ ins ∈ registerLoadCode bank j, ExpanderDestFits regs (writtenRegister ins) := by
        cases bank <;> simp [registerLoadCode, registerLoadPrelude, registerLoadTail, contextMemoryCode,
          contextAddressCode, contextAccess, relocateBranch, writtenRegister, ExpanderDestFits, childReg, known]
      exact safe _ ha
    · exact ih _ rest _ later

theorem resumeFits (regs : List (Bool × ℕ)) (base : ℕ) (targets : List ℕ) :
    ∀ op ∈ (resumeDispatchCode base targets).map OnlineInstruction.core,
      ExpanderDestFits regs (destination op) := by
  induction targets generalizing base with
  | nil => simp [resumeDispatchCode, destination, writtenRegister, ExpanderDestFits]
  | cons target rest ih =>
    intro op h
    simp only [resumeDispatchCode, List.map_append, List.mem_append] at h
    rcases h with here | later
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with rfl | rfl | rfl <;> simp [destination, writtenRegister, ExpanderDestFits]
    · exact ih _ _ later

theorem publishFits (regs : List (Bool × ℕ)) (base resume : ℕ) :
    ∀ op ∈ expanderPhasePublish base resume, ExpanderDestFits regs (destination op) := by
  intro op h
  simp only [expanderPhasePublish, List.mem_append, List.mem_singleton] at h
  rcases h with (((rfl | rd) | deletion) | reset) | rfl
  · trivial
  · simp [expanderReadDeletion] at rd
    rcases rd with rfl | rfl <;> simp [destination, writtenRegister, ExpanderDestFits]
  · exact mapFits _ _ (by decide) _ deletion
  · exact placeFits _ _ _ (by decide) _ reset
  · trivial

theorem seedFits (regs : List (Bool × ℕ))
    (c : (true, 2000) ∈ regs) (z : (true, 2001) ∈ regs) :
    ∀ op ∈ expanderSeedPhaseCode.map OnlineInstruction.core, ExpanderDestFits regs (destination op) := by
  simp [expanderSeedPhaseCode, destination, writtenRegister, ExpanderDestFits, childReg, c, z]

theorem restartFits (base exactEntry sampledEntry : ℕ) (regs : List (Bool × ℕ))
    (c : (true, 2000) ∈ regs) (z : (true, 2001) ∈ regs) :
    ∀ op ∈ expanderRestartContinuation base exactEntry sampledEntry regs,
      ExpanderDestFits regs (destination op) := by
  simp only [expanderRestartContinuation, List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact placeFits _ _ _ (by decide)
  · exact placeFits _ _ _ (by decide)
  · exact mapFits _ _ (by decide)
  · exact placeFits _ _ _ (by decide)
  · exact mapFits _ _ (by decide)
  · exact restoreFits _ _ _ (fun _ h => h)
  · exact placeFits _ _ _ (by decide)
  · exact mapFits _ _ (by decide)
  · exact seedFits _ c z
  · simp [expanderSelectChild, destination, writtenRegister, ExpanderDestFits]

theorem trackedPhase {P : OnlineProgram}
    (includes : ∀ op ∈ P, op ∈ (exactStorageOnlineProgram ++ expanderRestartScanChild) ++
      configurableAdditiveProgram 2000 2001) :
    ∀ op ∈ P, ∀ r, destination op = some r → r ∈ expanderRestartRegisters := by
  intro op h r dest
  apply switchRegisters_le_withStrength
  simp only [switchRegisters, List.mem_eraseDups, List.mem_filterMap]
  exact ⟨op, includes op h, dest⟩

/-- All post-boot instructions respect the register set used by the
context loader, including the compiler's relocated scan writes. -/
theorem expanderCoordinator_destSuffix (D q K : ℕ) :
    ∃ front tail : OnlineProgram, front.length = (expanderCoordinatorAddresses D q K).sampledChild ∧
      expanderCoordinatorProgram D q K = front ++ tail ∧
      ∀ op ∈ tail, ExpanderDestFits expanderRestartRegisters (destination op) := by
  unfold expanderCoordinatorProgram expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  let sampled := configurableAdditiveProgram 2000 2001
  let exactChild := exactStorageOnlineProgram
  let scan := expanderRestartScanChild
  let init := (expanderDenseBootstrap (expanderInitialDispatch 10 10) [] D q K 0).length
  let lo := init + (expanderLocalCapacity.length + expanderSeedPhaseCode.length + 1)
  let ex := schedulerChildEntry lo sampled sampled.length + 1
  let sc := schedulerChildEntry ex exactChild exactChild.length + 1
  let cb := schedulerChildEntry sc scan scan.length + 1
  let disp := cb + 4
  let replay := disp + expanderCoordinatorDispatchCode.length + 3
  let output := replay + expanderPrepareReplayCode.length
  let pub := output + expanderOutputLogCode.length
  let resume := pub + (expanderPhasePublish 0 0).length
  let targets := expanderResumeTargets lo sampled ++ expanderResumeTargets ex exactChild
  let restart := resume + (resumeDispatchCode resume targets).length
  let clipped := schedulerChildEntry lo sampled ((exactEntryPrefix 0).length + exactStorageYieldAddress + 1)
  let front := expanderDenseBootstrap (expanderInitialDispatch 10 10) [] D q K init ++
    (expanderLocalCapacity.map .core ++ expanderSeedPhaseCode.map .core ++ [expanderSelectChild ex lo])
  let callback : OnlineProgram := [.core (.natConst 8 clipped), .core (.natBranch 54 8 replay (cb+2))] ++
    expanderPhaseCallback replay disp
  let dispatch := expanderCoreAt disp expanderCoordinatorDispatchCode ++
    [.core (.jump replay), .core (.jump sc), .core (.jump sc)]
  let publish := expanderCoreAt replay expanderPrepareReplayCode ++
    expanderCoreAt output expanderOutputLogCode ++ expanderPhasePublish pub resume
  let resumeBlock := (resumeDispatchCode resume targets).map OnlineInstruction.core
  let tail := childBody lo cb sampled ++ childBody ex replay exactChild ++ childBody sc restart scan ++
    callback ++ dispatch ++ publish ++ resumeBlock ++
    expanderRestartContinuation restart ex lo (switchRegistersWithStrength (exactChild ++ scan) sampled)
  have frontLen : front.length = lo := by
    simp [front, lo, init, expanderDenseBootstrap, embedCoreBlock, schedulerBootCode_length,
      List.length_append, Nat.add_assoc]
  refine ⟨front, tail, frontLen, ?_, ?_⟩
  · change compiledSchedulerChild
      (compiledSchedulerChild (compiledSchedulerChild front cb sampled []) replay exactChild [])
      restart scan (callback ++ dispatch ++ publish ++ resumeBlock ++ _) = front ++ tail
    have first : (compiledSchedulerChild front cb sampled []).length = ex := by
      simp only [expanderCompiledChild_length, frontLen, List.length_nil, Nat.add_zero, ex]
    have second : (compiledSchedulerChild (compiledSchedulerChild front cb sampled []) replay exactChild []).length = sc := by
      simp only [expanderCompiledChild_length, first, List.length_nil, Nat.add_zero, sc]
    have link (leading child suffix : OnlineProgram) (callback : ℕ) :
        compiledSchedulerChild leading callback child suffix =
          leading ++ childBody leading.length callback child ++ suffix := by
      simp only [compiledSchedulerChild, childBody, List.append_assoc]
    rw [link, second]
    rw [link, first, List.append_nil]
    rw [link, frontLen, List.append_nil]
    simp only [tail, List.append_assoc]
    rfl
  simp only [tail, List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact expanderDest_childBody _ _ _ _ (trackedPhase (fun op h => List.mem_append_right _ h))
  · exact expanderDest_childBody _ _ _ _ (trackedPhase (fun op h => List.mem_append_left _ (List.mem_append_left _ h)))
  · exact expanderDest_childBody _ _ _ _ (trackedPhase (fun op h => List.mem_append_left _ (List.mem_append_right _ h)))
  · simp [callback, expanderPhaseCallback, destination, writtenRegister, ExpanderDestFits]
  · simp only [dispatch, List.forall_mem_append]
    exact ⟨placeFits _ _ _ (by decide), by simp [destination, writtenRegister, ExpanderDestFits]⟩
  · simp only [publish, List.forall_mem_append]
    exact ⟨⟨placeFits _ _ _ (by decide), placeFits _ _ _ (by decide)⟩, publishFits _ _ _⟩
  · exact resumeFits _ _ _
  · exact restartFits _ _ _ _ (by simp [expanderRestartRegisters, switchRegistersWithStrength])
      (by simp [expanderRestartRegisters, switchRegistersWithStrength])

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderDest_excludes {regs : List (Bool × ℕ)} {op : OnlineInstruction}
    (covered : ExpanderDestFits regs (destination op)) (bank : Bool) (j : ℕ)
    (avoid : (bank, j) ∉ regs) :
    destination op ≠ some (bank, childReg j) := by
  intro eq
  rw [eq] at covered
  rcases covered with low | yes
  · unfold childReg at low; omega
  · exact avoid (by simpa [childReg] using yes)

theorem expanderSupport_online (x : ExpanderLoopInput) (s : InteractionState) (tape : BucketTape)
    (pastBoot : x.addresses.sampledChild ≤ s.machine.pc)
    (old : RegistersSupported expanderRestartRegisters (activeChildState s.machine 0)) :
    RegistersSupported expanderRestartRegisters
      (activeChildState (onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy tape s).machine 0) := by
  by_cases stop : s.done = true ∨ s.machine.halted = true
  · simpa only [onlineStep, stop, if_true] using old
  have opened := Bool.eq_false_iff.mpr (not_or.mp stop).1
  have live := Bool.eq_false_iff.mpr (not_or.mp stop).2
  cases fetch : x.program[s.machine.pc]? with
  | none =>
    simp only [onlineStep, stop, if_false, fetch]
    exact ⟨old.natural, old.real⟩
  | some op =>
    obtain ⟨front, tail, length, layout, safe⟩ := expanderCoordinator_destSuffix x.D x.q x.strength
    have covered : ExpanderDestFits expanderRestartRegisters (destination op) := by
      have fetched := fetch
      change (expanderCoordinatorProgram x.D x.q x.strength)[s.machine.pc]? = some op at fetched
      rw [layout, List.getElem?_append_right (by rwa [length])] at fetched
      exact safe _ (List.mem_of_getElem? fetched)
    have no (b : Bool) (i : ℕ) (hi : (b, i) ∉ expanderRestartRegisters) :
        destination op ≠ some (b, childReg i) := expanderDest_excludes covered b i hi
    cases op with
    | core ins =>
      have f : (onlineCoreCode x.program)[s.machine.pc]? = some ins := by simp [onlineCoreCode, fetch]
      rw [onlineStep_core_fetch _ _ _ _ _ _ _ _ _ _ _ _ opened live fetch]
      constructor
      · intro j avoid
        have z : s.machine.nr (childReg j) = 0 := old.natural j avoid
        have dest : writtenRegister ins ≠ some (false, childReg j) := no false j avoid
        change (arithmeticStep (onlineCoreCode x.program) s.machine).nr (childReg j) = 0
        cases ins <;> simp_all [arithmeticStep, writtenRegister, Function.update_apply] <;>
          (try split) <;> (try simp_all) <;>
          first | assumption | (intro equal; exact (dest equal.symm).elim)
      · intro j avoid
        have z : s.machine.rr (childReg j) = 0 := old.real j avoid
        have dest : writtenRegister ins ≠ some (true, childReg j) := no true j avoid
        change (arithmeticStep (onlineCoreCode x.program) s.machine).rr (childReg j) = 0
        cases ins <;> simp_all [arithmeticStep, writtenRegister, Function.update_apply] <;>
          (try split) <;> (try simp_all) <;>
          first | assumption | (intro equal; exact (dest equal.symm).elim)
    | yield =>
      simp only [onlineStep, stop, if_false, fetch]
      split <;> (try split) <;> exact ⟨old.natural, old.real⟩
    | _ =>
      constructor
      all_goals
        intro j avoid
        have hun := no false j
        have hur := no true j
        have n := old.natural j
        have r := old.real j
        simp_all [onlineStep, destination, activeChildState, virtualState, Function.update_apply] <;>
          intro equal <;> exact (no j avoid equal.symm).elim

theorem expanderLoop_supportedAcross {x : ExpanderLoopInput} {tapes : x.Tapes} (start ticks : ℕ)
    (pastBoot : x.addresses.sampledChild ≤ (x.run tapes start).1.machine.pc)
    (old : RegistersSupported expanderRestartRegisters (activeChildState (x.run tapes start).1.machine 0)) :
    RegistersSupported expanderRestartRegisters
      (activeChildState (x.run tapes (start+ticks)).1.machine 0) := by
  induction ticks with
  | zero => exact old
  | succ k ih =>
      have pc := (expanderLoop_slotForward x tapes (Nat.le_add_right start k) pastBoot).1
      rw [show start+(k+1) = (start+k)+1 by omega, x.run_add, Function.iterate_one]
      generalize point : x.run tapes (start+k) = u at pc ih ⊢
      rcases u with ⟨s, rem⟩
      unfold ExpanderLoopInput.step optionalSchedulerDraw
      split <;> exact expanderSupport_online x s _ pc ih

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Each completed retirement at least halves the birth size. A retired
child necessarily had a nonempty birth, even when its replacement is
the empty graph. The current slot therefore stays inside the allocated
number of banks. -/
theorem expanderLoop_nextSlot {m slot birth live : ℕ} (hBirth : 2 ≤ birth)
    (hHalf : 2 * live < birth) (hRoom : 2 ^ (slot - 1) * birth ≤ max 2 m)
    (hSlot : 0 < slot) :
    slot + 1 ≤ max 2 m ∧
      2 ^ ((slot + 1) - 1) * live ≤ max 2 m := by
  have slotPow : 2 ^ slot ≤ max 2 m := by
    rw [show slot = (slot - 1) + 1 by omega, pow_succ]
    exact (Nat.mul_le_mul_left _ hBirth).trans hRoom
  refine ⟨((show slot < 2 ^ slot from Nat.lt_two_pow_self)).trans_le slotPow, ?_⟩
  rw [show slot + 1 - 1 = (slot - 1) + 1 by omega, pow_succ, Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ hHalf.le).trans hRoom

/-- The committed graph is the graph of the deletion that triggered the
retirement. The survey promises pass through to the replacement. -/
theorem expanderLoop_replacementInput {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (retired : q.retires (x.run tapes q.callbackTick).1) :
    let g := (q.child tapes).G
    ValidGraph x.n g ∧ ExpanderInputs x.n x.phi x.rho g ∧ g.length ≤ x.m ∧
      2 * g.length < q.birth.length ∧ g.length + (x.run tapes (tick + 1)).1.outputs.length = x.graph.length := by
  have half := retired.2.2
  rw [activation.graph, ← activation.childGraph] at half
  have cap := ready.birthCapacity
  rw [← activation.birth] at cap
  have oldBalance := ready.updates
  have size := deletion.size
  refine ⟨activation.childGraph.symm ▸ deletion.valid, activation.childGraph.symm ▸ deletion.inputs,
    by omega, half, ?_⟩
  rw [activation.childGraph, deletion.output, List.length_append, List.length_singleton]
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopLedger.bound
    {n initial updates firstWork work birth age : ℕ} {u i r : ℝ}
    (ledger : ExpanderLoopLedger n initial updates firstWork work birth age u i r)
    (hu : 0 ≤ u) (hi : 0 ≤ i) (hr : 0 ≤ r) :
    (work : ℝ) - firstWork ≤ (2 * u + 4 * i + r) * ((updates : ℝ) + 1) := by
  let charge : ExpanderLoopCharges n initial updates firstWork work u i r :=
    { phaseUpdates := ledger.closedUpdates ++ [age]
      replacementSizes := ledger.replacements
      updateWork := ledger.continuedWork
      initWork := ledger.replacementWork
      restartWork := ledger.coordinatorWork
      work_le := ledger.balance
      positiveBirths := ledger.positive
      denseBirths := ledger.dense
      halvedBirths := ledger.halved
      expiredDeletions := by rw [← ledger.current]; exact ledger.liveBound
      countedDeletions := by simpa only [List.sum_append, List.sum_singleton] using ledger.counted.le
      lifetimeCount := by
        rw [List.length_append, List.length_singleton]
        have := ledger.paid
        have := ledger.counted
        omega
      updateCharge := by simpa [Nat.cast_add, add_assoc] using ledger.continuations
      initCharge := ledger.initializations
      restartCharge := by rw [← ledger.current]; exact ledger.restarts }
  exact charge.bound hu hi hr

/-- At a restart, separately record the retired child's continuations,
the replacement's first output, and the scan and rotation. -/
def ExpanderLoopLedger.replace
    {n initial updates firstWork work birth age nextWork nextBirth : ℕ}
    {u i r newContinuations newInitialization newRestart : ℝ}
    (old : ExpanderLoopLedger n initial updates firstWork work birth age u i r)
    (positive : 0 < birth) (dense : n ≤ birth) (half : 2 * nextBirth ≤ birth)
    (enoughDeletions : initial - nextBirth ≤ updates + 1)
    (physical : (nextWork : ℝ) - firstWork ≤
      newContinuations + (old.replacementWork + newInitialization) + (old.coordinatorWork + newRestart))
    (retired : newContinuations ≤ u * (((old.closedUpdates.map (· + 1)).sum : ℕ) + (age + 1 : ℕ) + 1))
    (startup : newInitialization ≤ i * ((n + nextBirth + 1 : ℕ) : ℝ))
    (coordinator : newRestart ≤ r * ((birth - nextBirth : ℕ) : ℝ))
    (uPos : 0 ≤ u) (birthLe : birth ≤ initial) :
    ExpanderLoopLedger n initial (updates+1) firstWork nextWork nextBirth 0 u i r := by
  have hx : nextBirth ≤ birth := by omega
  have difference : initial - birth + (birth - nextBirth) = initial - nextBirth := by omega
  have chain {R : ℕ → ℕ → Prop} (history : (initial :: old.replacements).IsChain R)
      (step : R birth nextBirth) :
      (initial :: (old.replacements ++ [nextBirth])).IsChain R := by
    change ((initial :: old.replacements) ++ [nextBirth]).IsChain R
    refine List.isChain_append.mpr ⟨history, by simp, ?_⟩
    intro i hi j hj
    rw [List.getLast?_eq_getLast_of_ne_nil (by simp), ← old.current] at hi
    have iEq : birth = i := by simpa using hi
    have jEq : nextBirth = j := by simpa using hj
    exact iEq ▸ jEq ▸ step
  refine
    { closedUpdates := old.closedUpdates ++ [age + 1]
      replacements := old.replacements ++ [nextBirth]
      continuedWork := newContinuations
      replacementWork := old.replacementWork + newInitialization
      coordinatorWork := old.coordinatorWork + newRestart
      balance := physical
      current := by simp
      liveBound := enoughDeletions
      counted := by
        simp only [List.sum_append, List.sum_singleton, Nat.add_zero]
        have h := old.counted
        omega
      birthsCount := by simp only [List.length_append, List.length_singleton, old.birthsCount]
      paid := by
        simp only [List.length_append, List.length_singleton, List.sum_append, List.sum_singleton]
        have h := old.paid
        omega
      positive := chain old.positive positive
      dense := chain old.dense dense
      halved := chain old.halved half
      continuations := ?_
      initializations := ?_
      restarts := ?_ }
  · apply retired.trans
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_singleton,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    gcongr
    linarith
  · simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_singleton, Nat.cast_add, mul_add] using add_le_add old.initializations startup
  · have bound := add_le_add old.restarts coordinator
    rwa [← mul_add, ← Nat.cast_add, difference] at bound

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Close the expired lifetime and start the next one with its own
virtual work origin. This adjusts only accounting, so the same lemma
applies whether the replacement uses exact storage or sampling. -/
theorem expanderLoop_restartLifetime {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork cutoff entry finish : ℕ}
    {old retired next : ExpanderLoopPhase x}
    (life : ExpanderActiveLifetime rates tapes tick firstWork old)
    (expiredClock : ExpanderLifetimeClock rates.scale (life.virtualStart + 1) life.physicalStart
      ((retired.child tapes).work + 1) ((x.run tapes cutoff).1.work + 1))
    (expiredCost : (((retired.child tapes).work + 1 : ℕ) : ℝ) - (life.virtualStart + 1 : ℕ) ≤
      max ((27 * (retired.child tapes).outputs.length : ℕ) : ℝ)
        (updateBudget x.childBudget old.birth.length (retired.child tapes).outputs.length x.eta))
    (oldCap : old.birth.length ≤ x.m) (oldBirth : old.birth.length ≤ x.graph.length)
    (age : (retired.child tapes).outputs.length = (old.child tapes).outputs.length + 1)
    (output : (x.run tapes finish).1.outputs.length = (x.run tapes tick).1.outputs.length + 1)
    (nextAge : (next.child tapes).outputs = []) (nextWork : (next.child tapes).work = next.childTick)
    (nextBudget : ExpanderVirtualBudget next tapes next.childTick)
    (pos : 0 < old.birth.length) (dense : x.n ≤ old.birth.length)
    (half : 2 * next.birth.length < old.birth.length)
    (publishedPrefix : x.graph.length - next.birth.length ≤ (x.run tapes tick).1.outputs.length + 1)
    (administration : ((x.run tapes entry).1.work : ℝ) - (x.run tapes cutoff).1.work ≤
      rates.restart * ((old.birth.length - next.birth.length : ℕ) : ℝ))
    (startup : ((x.run tapes finish).1.work : ℝ) - (x.run tapes entry).1.work ≤
      rates.init * ((x.n + next.birth.length + 1 : ℕ) : ℝ)) :
    Nonempty (ExpanderActiveLifetime rates tapes finish firstWork next) := by
  let u := life.closedWork +
    (((x.run tapes cutoff).1.work + 1 : ℕ) : ℝ) - life.physicalStart
  let i := ((x.run tapes finish).1.work : ℝ) - (x.run tapes entry).1.work
  let r := ((x.run tapes entry).1.work : ℝ) - (x.run tapes cutoff).1.work
  have time : (((x.run tapes cutoff).1.work + 1 : ℕ) : ℝ) - life.physicalStart ≤
      (rates.scale : ℝ) * ((((retired.child tapes).work + 1 : ℕ) : ℝ) - (life.virtualStart + 1 : ℕ)) := by
    have casted := (Nat.cast_le (α := ℝ)).mpr expiredClock.charge
    simpa only [Nat.cast_mul, Nat.cast_sub expiredClock.publicOrder,
      Nat.cast_sub expiredClock.virtualOrder] using casted
  have spent := (time.trans (mul_le_mul_of_nonneg_left expiredCost (by positivity))).trans
    (rates.childUpdate old.birth.length oldCap (retired.child tapes).outputs.length)
  have uBound : u ≤ rates.update * (((life.ledger.closedUpdates.map (· + 1)).sum : ℕ) +
      ((old.child tapes).outputs.length + 1 : ℕ) + 1) := by
    rw [age] at spent
    dsimp only [u]
    linarith [life.retired]
  have total : (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) - firstWork ≤
      u + (life.ledger.replacementWork + i) + (life.ledger.coordinatorWork + r) := by
    dsimp only [u, i, r]
    push_cast
    linarith [life.afterFirst]
  have accounting : ∃ ledger : ExpanderLoopLedger x.n x.graph.length
      (x.run tapes finish).1.outputs.length firstWork ((x.run tapes finish).1.work + 1)
      next.birth.length (next.child tapes).outputs.length rates.update rates.init rates.restart,
      u ≤ rates.update * (((ledger.closedUpdates.map (· + 1)).sum : ℕ) : ℝ) ∧
      (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) - firstWork ≤
        u + ledger.replacementWork + ledger.coordinatorWork := by
    rw [output, nextAge, List.length_nil]
    let ledger := life.ledger.replace pos dense half.le publishedPrefix total uBound startup administration
      rates.updatePos oldBirth
    refine ⟨ledger, ?_, total⟩
    simpa only [ledger, ExpanderLoopLedger.replace, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, Nat.cast_add, Nat.cast_one, add_assoc] using uBound
  obtain ⟨ledger, retired, afterFirst⟩ := accounting
  refine ⟨⟨next.childTick, (x.run tapes finish).1.work + 1, u, ?_, nextWork, nextBudget,
    ledger, retired, afterFirst⟩⟩
  rw [nextWork]
  exact ExpanderLifetimeClock.start rates.scale _ _

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxHeartbeats 1400000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem onlineStep_live_work (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.halted = false) :
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).work = s.work+ticks := by
  let f := onlineStep P n m b T ε G dec S ω
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let q := f^[k] s
    rw [Function.iterate_succ_apply'] at running live ⊢
    change (f q).done = false at running
    change (f q).machine.halted = false at live
    have active : ¬ (q.done = true ∨ q.machine.halted = true) := by
      intro stopped
      have stop : f q = q := by simp [f,onlineStep,stopped]
      rw [stop] at running live
      simp [running,live] at stopped
    have runningQ : q.done = false := by cases h : q.done <;> simp_all
    have liveQ : q.machine.halted = false := by cases h : q.machine.halted <;> simp_all
    have increment : (f q).work = q.work+1 := by
      simp only [f,onlineStep,if_neg active]
      cases fetch : P[q.machine.pc]? with
      | none => rfl
      | some op =>
        cases op <;> try rfl
        repeat' first | rfl | split
    change (f q).work = _
    rw [increment,show q.work = s.work+k from ih runningQ liveQ]
    omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Before a child reaches a live yield its work is the elapsed number
of virtual instructions. Finished or halted states are absorbing. -/
theorem expanderLoop_childWork {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (k : ℕ)
    (active : ((p.childStep tapes)^[k] p.seed).done = false)
    (live : ((p.childStep tapes)^[k] p.seed).machine.halted = false) :
    ((p.childStep tapes)^[k] p.seed).work = k := by
  simpa only [ExpanderLoopPhase.childStep, ExpanderLoopPhase.seed, supplyRealParameter, Nat.zero_add] using
    onlineStep_live_work p.program x.n p.birth.length 0 p.birth.length x.eta
      p.birth true (p.response tapes) (tapes p.slot) p.seed k active live

theorem expanderLoop_privateDelta {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (activated : ExpanderLoopActivation x tapes tick id p q mounted stores) :
    (q.child tapes).work = (p.child tapes).work + (q.childTick - p.childTick) := by
  have before := expanderLoop_childWork p tapes p.childTick ready.childOpen ready.childLive
  have after := expanderLoop_childWork q tapes q.childTick activated.childDone activated.childLive
  change (p.child tapes).work = p.childTick at before
  change (q.child tapes).work = q.childTick at after
  rw [before, after]
  have := activated.childProgress
  omega

theorem expanderLoop_sameVirtualBirth {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores) (k : ℕ) :
    ({q with childTick := k}.child tapes) = ({p with childTick := k}.child tapes) := by
  unfold ExpanderLoopPhase.child ExpanderLoopPhase.childStep ExpanderLoopPhase.seed
  unfold ExpanderLoopPhase.response ExpanderLoopPhase.program
  rw [a.birth, a.slot, a.mode]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLoop_virtualBudget {x : ExpanderLoopInput} {p : ExpanderLoopPhase x} {tapes : x.Tapes}
    {firstTicks : ℕ} (clean : x.clean tapes)
    (observed : p.sampled = true →
      expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy p.slot tapes =
        (true, initialNatInput x.n p.birth.length p.birth))
    (valid : ValidGraph x.n p.birth) (unit : UnweightedInput p.birth)
    (letFirst : let p0 := {p with childTick := firstTicks}
      (p0.child tapes).done = false ∧ (p0.child tapes).machine.halted = false ∧
        p0.program[(p0.child tapes).machine.pc]? = some .yield ∧ (p0.child tapes).outputs = []) :
    ExpanderVirtualBudget p tapes firstTicks := by
  let f : ExpanderLoopPhase x := {p with childTick := firstTicks}
  obtain ⟨openFirst, liveFirst, yieldFirst, first⟩ := letFirst
  cases mode : p.sampled
  · have work (k : ℕ) :
        let q : ExpanderLoopPhase x := {p with childTick := k}
        (q.child tapes).done = false → (q.child tapes).machine.halted = false →
        q.program[(q.child tapes).machine.pc]? = some .yield →
        (q.child tapes).work + 1 = 11 + 22 * p.birth.length + 27 * (q.child tapes).outputs.length := by
      intro q opened live yielded
      have run := p.exactRun tapes mode k
      change q.child tapes = _ at run
      rw [run] at opened live yielded ⊢
      exact (expanderExactCheckpoint x.n p.birth.length p.birth.length x.eta p.birth
        (p.response tapes) (tapes p.slot) valid unit k opened live
        (by simpa only [ExpanderLoopPhase.program, q, mode, Bool.false_eq_true, if_false, supplyRealParameter] using yielded)).2.2
    have base := work firstTicks openFirst liveFirst yieldFirst
    change (f.child tapes).work + 1 = _ at base
    rw [show (f.child tapes).outputs = [] from first, List.length_nil, Nat.mul_zero, Nat.add_zero] at base
    refine ⟨?_, ?_⟩
    · change (((f.child tapes).work + 1 : ℕ) : ℝ) ≤ _
      rw [base]
      exact le_max_left _ _
    · intro k q q0 opened live yielded
      change (((q.child tapes).work + 1 : ℕ) : ℝ) - (((f.child tapes).work + 1 : ℕ) : ℝ) ≤ _
      have current := work k opened live yielded
      change (q.child tapes).work + 1 = 11 + 22 * p.birth.length + 27 * (q.child tapes).outputs.length at current
      rw [current, base]
      simpa only [Nat.add_zero, Nat.cast_add, add_sub_cancel_left] using
        (le_max_left ((27 * (q.child tapes).outputs.length : ℕ) : ℝ)
          (updateBudget x.childBudget p.birth.length (q.child tapes).outputs.length x.eta))
  · have cert := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
      x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph p.birth
      x.strategy p.slot tapes (observed mode) valid unit (clean p.slot)
    obtain ⟨stop, finished, initial, rest, finalOutputs, init, frames⟩ := cert.1
    let plain := sampledRefreshProgram x.childStrength
    let run i := interaction plain x.n p.birth.length 0 p.birth.length x.eta p.birth true
      (p.response tapes) (tapes p.slot) i
    have snapshot (k : ℕ) :
        let q : ExpanderLoopPhase x := {p with childTick := k}
        (q.child tapes).done = false → (q.child tapes).machine.halted = false →
        q.program[(q.child tapes).machine.pc]? = some .yield →
        (run (k+1)).outputs[(q.child tapes).outputs.length]? =
          some ⟨(q.child tapes).G, readOutput (q.child tapes).machine, (q.child tapes).work+1⟩ := by
      intro q opened live fetched
      let snap : Snapshot := ⟨(q.child tapes).G, readOutput (q.child tapes).machine, (q.child tapes).work+1⟩
      have emitted := onlineStep_yield_outputs q.program x.n q.birth.length 0 q.birth.length x.eta
        q.birth true (q.response tapes) (tapes q.slot) (q.child tapes) opened live fetched
      change (p.childStep tapes (q.child tapes)).outputs = (q.child tapes).outputs ++ [snap] at emitted
      have following := p.sampledRun tapes mode (k+1)
      change ((p.childStep tapes)^[k+1]) p.seed = _ at following
      rw [Function.iterate_succ_apply'] at following
      change p.childStep tapes (q.child tapes) = _ at following
      rw [following] at emitted
      change (run (k+1)).outputs = (q.child tapes).outputs ++ [snap] at emitted
      rw [emitted, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have transfer (k j : ℕ) (o : Snapshot) (found : (run k).outputs[j]? = some o) :
        (run stop).outputs[j]? = some o := by
      rcases le_total k stop with early | late
      · have h := interaction_outputs_prefix plain x.n p.birth.length 0 p.birth.length x.eta p.birth true
          (p.response tapes) (tapes p.slot) early
        have jValid : j < (run k).outputs.length := (List.getElem?_eq_some_iff.mp found).1
        rw [List.prefix_iff_getElem?.mp h j jValid, ← List.getElem?_eq_getElem jValid]
        exact found
      · have eq : run k = run stop :=
          interaction_after_inactive plain x.n p.birth.length 0 p.birth.length x.eta p.birth true
            (p.response tapes) (tapes p.slot) late (Or.inl finished)
        rwa [eq] at found
    have found := snapshot firstTicks openFirst liveFirst yieldFirst
    change (run (firstTicks+1)).outputs[(f.child tapes).outputs.length]? =
      some ⟨(f.child tapes).G, readOutput (f.child tapes).machine, (f.child tapes).work+1⟩ at found
    rw [show (f.child tapes).outputs = [] from first, List.length_nil] at found
    have initialEq : initial.work = (f.child tapes).work + 1 := by
      have head := transfer (firstTicks+1) 0 _ found
      change (run stop).outputs = initial :: rest at finalOutputs
      rw [finalOutputs] at head
      exact congrArg Snapshot.work (Option.some.inj (show some initial = _ from head))
    refine ⟨?_, ?_⟩
    · change (((f.child tapes).work + 1 : ℕ) : ℝ) ≤ _
      rw [← initialEq]
      exact init.trans (le_max_right _ _)
    · intro k q q0 opened live yielded
      have hit := snapshot k opened live yielded
      obtain ⟨_, _, _, paid⟩ := frames (q.child tapes).outputs.length _
        (transfer (k+1) (q.child tapes).outputs.length _ hit)
      rw [initialEq] at paid
      exact paid.trans (le_max_right _ _)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- The expired privateBound activation is paid just like a continuation
with an empty output replay. Its work belongs to the retiring birth. -/
theorem expanderLoop_expiredClock {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork id mounted dispatchTicks : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)} (ready : ExpanderLoopReady x tapes tick firstWork p)
    (life : ExpanderActiveLifetime rates tapes tick firstWork p)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (dispatch : dispatchTicks ≤ 10) :
    ExpanderLifetimeClock rates.scale (life.virtualStart + 1) life.physicalStart
      ((q.child tapes).work + 1) ((x.run tapes (q.callbackTick + dispatchTicks)).1.work + 1) := by
  let delta := q.childTick - p.childTick
  let localTicks := q.childTick - (p.childTick + 1)
  let router := 2 * (expanderCoordinatorTargets x.D x.q x.strength).length + 3
  let receive := 1 + ((8*x.bits+25)+8) + router
  let compute := localTicks * (4*x.bits+18) + 2
  have work := congrArg InteractionState.work d.state
  change (x.run tapes (q.callbackTick+dispatchTicks)).1.work =
    (x.run tapes q.callbackTick).1.work + dispatchTicks at work
  have child := a.work
  have prior := x.acceptedYieldWork tapes tick ready.pc ready.openState ready.live
  let physical := (x.run tapes (q.callbackTick+dispatchTicks)).1.work - (x.run tapes tick).1.work
  have mono : (x.run tapes tick).1.work ≤ (x.run tapes (q.callbackTick+dispatchTicks)).1.work := by
    omega
  have cost := expanderLoop_continuationCharge x.bits localTicks stores.length receive compute dispatchTicks 0
    router a.storeCount le_rfl le_rfl dispatch (by omega)
  have coefficient : 100 + (router + 3) = 103 + router := by omega
  rw [coefficient] at cost
  have age := a.childProgress
  have deltaEq : delta = localTicks + 1 := by dsimp [delta, localTicks]; omega
  have time : physical ≤ rates.scale * delta := by
    have bound : physical ≤ receive + compute + dispatchTicks + 0 + 1 := by
      dsimp [physical, receive, router, compute, localTicks]
      have := a.cost
      omega
    rw [deltaEq]
    exact (bound.trans cost).trans (Nat.mul_le_mul_right _ rates.childScale)
  have clock := life.clock.advance time
  have virtual := expanderLoop_privateDelta ready a
  rw [show (p.child tapes).work + 1 + delta = (q.child tapes).work + 1 by dsimp [delta]; omega,
    show (x.run tapes tick).1.work + 1 + physical =
      (x.run tapes (q.callbackTick+dispatchTicks)).1.work + 1 by dsimp [physical]; omega] at clock
  exact clock

theorem expanderLoop_restartAccounting {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork id mounted dispatchTicks entry : ℕ}
    {p q new : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (state : ExpanderLoopMachineCheckpoint tapes tick p)
    (life : ExpanderActiveLifetime rates tapes tick firstWork p)
    (deleted : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (dispatch : dispatchTicks ≤ 10) (retired : q.retires (x.run tapes q.callbackTick).1)
    (installed : ExpanderReplacementEntry x tapes (tick+1) (x.run tapes (tick+1)).1.G entry new)
    (admin : ((x.run tapes entry).1.work : ℝ) - (x.run tapes (q.callbackTick+dispatchTicks)).1.work ≤
      rates.restart * ((p.birth.length - new.birth.length : ℕ) : ℝ))
    (clean : x.clean tapes)
    (control : ∀ finish next, entry ≤ finish → ExpanderLoopReady x tapes finish firstWork next →
      ExpanderFreshPassageData tapes entry finish new next → ExpanderLoopMachineCheckpoint tapes finish next) :
    ∃ finish next, entry ≤ finish ∧ (x.run tapes finish).1.G = (x.run tapes (tick+1)).1.G ∧
      ExpanderLoopReady x tapes finish firstWork next ∧ ExpanderRunInvariant rates tapes finish firstWork next := by
  let cutoff := q.callbackTick+dispatchTicks
  have clock := expanderLoop_expiredClock ready life a d dispatch
  have oldCost := life.budget.continued q.childTick
    (by simpa only [expanderLoop_sameVirtualBirth a] using a.childDone)
    (by simpa only [expanderLoop_sameVirtualBirth a] using a.childLive)
    (by simpa only [ExpanderLoopPhase.program, a.mode, expanderLoop_sameVirtualBirth a] using a.childYield)
  have expiredCost : (((q.child tapes).work + 1 : ℕ) : ℝ) - (life.virtualStart+1 : ℕ) ≤
      max ((27 * (q.child tapes).outputs.length : ℕ) : ℝ)
        (updateBudget x.childBudget p.birth.length (q.child tapes).outputs.length x.eta) := by
    rw [life.clockZero] at oldCost
    simpa only [expanderLoop_sameVirtualBirth a] using oldCost
  have half : 2 * new.birth.length < p.birth.length := by
    have gone := retired.2.2
    rwa [a.graph, a.birth, ← installed.graph] at gone
  have dense : x.n < p.birth.length := by
    have mode := a.mode.symm ▸ retired.1
    rw [state.selected, decide_eq_true_eq] at mode
    exact mode
  have coverage : x.graph.length - new.birth.length ≤ (x.run tapes tick).1.outputs.length + 1 := by
    rw [installed.graph]
    have balance := ready.updates
    have size := deleted.size
    omega
  have age : (q.child tapes).outputs.length = (p.child tapes).outputs.length + 1 := a.childOutput
  have paidStartup (k finish : ℕ)
      (work : (x.run tapes finish).1.work = (x.run tapes entry).1.work + (finish-entry))
      (privateBound : ((k+1 : ℕ) : ℝ) ≤
        max ((11+22*new.birth.length : ℕ) : ℝ) (initBudget x.childBudget x.n new.birth.length x.eta) +
          max 0 (updateBudget x.childBudget new.birth.length 0 x.eta))
      (cost : finish-entry+1 ≤ 103*(x.bits+2)^2*(k+1)) :
      ((x.run tapes finish).1.work : ℝ) - (x.run tapes entry).1.work ≤
        rates.init * ((x.n+new.birth.length+1 : ℕ) : ℝ) := by
    have time : ((finish-entry+1 : ℕ) : ℝ) ≤ (103*((x.bits : ℝ)+2)^2)*((k+1 : ℕ) : ℝ) := by
      exact_mod_cast cost
    have pay := (time.trans (mul_le_mul_of_nonneg_left privateBound (by positivity))).trans
      (rates.childInit new.birth.length installed.fresh.capacity)
    have less : ((finish - entry : ℕ) : ℝ) ≤ ((finish - entry + 1 : ℕ) : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr (Nat.le_succ _)
    simpa only [work, Nat.cast_add, add_sub_cancel_left] using less.trans pay
  have prefixLen (finish : ℕ) (h : (x.run tapes finish).1.outputs = (x.run tapes entry).1.outputs) :
      (x.run tapes finish).1.outputs.length = (x.run tapes tick).1.outputs.length + 1 := by
    rw [h, installed.outputs, deleted.output, List.length_append, List.length_singleton]
  have costAt (finish : ℕ) (publishedPrefix : (x.run tapes finish).1.outputs = (x.run tapes entry).1.outputs)
      (pay : ((x.run tapes finish).1.work : ℝ) - (x.run tapes entry).1.work ≤
        rates.init * ((x.n+new.birth.length+1 : ℕ) : ℝ)) :
      (((x.run tapes finish).1.work + 1 : ℕ) : ℝ) - firstWork ≤
        updateBudget x.budget x.m (x.run tapes finish).1.outputs.length x.eps := by
    let u := life.closedWork + (((x.run tapes cutoff).1.work + 1 : ℕ) : ℝ) - life.physicalStart
    let i := ((x.run tapes finish).1.work : ℝ) - (x.run tapes entry).1.work
    let r := ((x.run tapes entry).1.work : ℝ) - (x.run tapes cutoff).1.work
    have castClock : (((x.run tapes cutoff).1.work + 1 : ℕ) : ℝ) - life.physicalStart ≤
        (rates.scale : ℝ) * ((((q.child tapes).work + 1 : ℕ) : ℝ) - (life.virtualStart + 1 : ℕ)) := by
      have casted := (Nat.cast_le (α := ℝ)).mpr clock.charge
      simpa only [Nat.cast_mul, Nat.cast_sub clock.publicOrder, Nat.cast_sub clock.virtualOrder] using casted
    have paid := (castClock.trans (mul_le_mul_of_nonneg_left expiredCost (by positivity))).trans
      (rates.childUpdate p.birth.length ready.birthCapacity (q.child tapes).outputs.length)
    have uBound : u ≤ rates.update * (((life.ledger.closedUpdates.map (·+1)).sum : ℕ) +
        ((p.child tapes).outputs.length+1 : ℕ) + 1) := by
      rw [age] at paid
      dsimp only [u]
      linarith [life.retired]
    have total : (((x.run tapes finish).1.work+1 : ℕ) : ℝ)-firstWork ≤
        u + (life.ledger.replacementWork+i) + (life.ledger.coordinatorWork+r) := by
      dsimp only [u, i, r]
      push_cast
      linarith [life.afterFirst]
    let ledger := life.ledger.replace (by omega) dense.le half.le coverage total uBound pay admin
      rates.updatePos state.written.length_le
    rw [prefixLen finish publishedPrefix]
    exact (ledger.bound rates.updatePos rates.initPos rates.restartPos).trans (rates.publishedPrefix _)
  obtain ⟨finish, next, time, graph, nextReady, passage⟩ :=
    expanderLoop_replacementReady deleted installed clean ready.updates ready.init (by
      intro k z h
      apply h.trans
      cases mode : new.sampled
      · have sparse : new.birth.length ≤ x.n := by
          have choice := installed.choice
          rw [mode, ← installed.graph] at choice
          exact Nat.le_of_not_gt (by simpa using choice)
        simp only [Bool.false_eq_true, if_false]
        exact (show (new.birth.length : ℝ) ≤ x.n by exact_mod_cast sparse).trans rates.exactSize
      · simp only
        exact rates.sampledSize _ installed.fresh.capacity)
      (fun k finish before work _ cap cost => costAt finish before (paidStartup k finish work cap cost))
  have nextControl := control finish next time nextReady passage
  have nextBudget := expanderLoop_virtualBudget (p := next) clean nextReady.birthObserved
    nextReady.birthValid nextReady.birthUnit
    (show (next.child tapes).done = false ∧ (next.child tapes).machine.halted = false ∧
      next.program[(next.child tapes).machine.pc]? = some .yield ∧ (next.child tapes).outputs = [] from
      ⟨nextReady.childOpen, nextReady.childLive, nextReady.childYield, passage.childOutputs⟩)
  have resources := expanderLoop_privateFacts clean nextReady.birthObserved nextReady.birthValid nextReady.birthUnit
    (nextReady.childGraph.symm ▸ nextReady.valid) nextReady.childOpen nextReady.childLive nextReady.childYield
  obtain ⟨v, vInit, vUpdate⟩ := resources.privateWork
  have privateBound : ((next.childTick+1 : ℕ) : ℝ) ≤
      max ((11+22*new.birth.length : ℕ) : ℝ) (initBudget x.childBudget x.n new.birth.length x.eta) +
        max 0 (updateBudget x.childBudget new.birth.length 0 x.eta) := by
    rw [passage.childWork, passage.childOutputs, List.length_nil, Nat.mul_zero, Nat.cast_zero, passage.birth] at vUpdate
    rw [passage.birth] at vInit
    linarith
  have startup := paidStartup next.childTick finish passage.work privateBound passage.cost
  have installedLife := expanderLoop_restartLifetime life clock expiredCost ready.birthCapacity state.written.length_le
    age (prefixLen finish passage.outputs) passage.childOutputs passage.childWork nextBudget
    (by omega) dense.le (passage.birth.symm ▸ half) (by rwa [passage.birth])
    (by rwa [passage.birth]) (by rwa [passage.birth])
  exact ⟨finish, next, time, graph, nextReady, nextControl, installedLife⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderRestartScanChild_yield : expanderRestartScanChild[43]? = some .yield := rfl

/-- There is at most one active yield before the first new output. The
compiled private scan can therefore be identified with the verified raw
scan even when their proofs supply different tick witnesses. -/
theorem expanderPrivateYield_unique (P : OnlineProgram) (n m b T : ℕ)
    (eps : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (tape : ℕ → ℝ) (s : InteractionState)
    (i j : ℕ)
    (hI : let t := (onlineStep P n m b T eps G dec S tape)^[i] s
      t.done = false ∧ t.machine.halted = false ∧ P[t.machine.pc]? = some .yield ∧ t.outputs = s.outputs)
    (hJ : let t := (onlineStep P n m b T eps G dec S tape)^[j] s
      t.done = false ∧ t.machine.halted = false ∧ P[t.machine.pc]? = some .yield ∧ t.outputs = s.outputs) : i = j := by
  let step := onlineStep P n m b T eps G dec S tape
  have hPrefix (u : InteractionState) (k : ℕ) : u.outputs <+: (step^[k] u).outputs := by
    induction k with
    | zero => exact List.prefix_rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (onlineStep_outputs_prefix P n m b T eps G dec S tape _)
  have hEarlier (k l : ℕ)
      (hk : k < l)
      (h : let t := step^[k] s
        t.done = false ∧ t.machine.halted = false ∧ P[t.machine.pc]? = some .yield ∧ t.outputs = s.outputs)
      (hOut : (step^[l] s).outputs = s.outputs) : False := by
    let atYield := step^[k] s
    obtain ⟨hDone, hActive, hFetch, hPrevious⟩ := h
    have hVisible := onlineStep_yield_outputs P n m b T eps G dec S tape atYield hDone hActive hFetch
    have hPositive : s.outputs.length < (step^[k + 1] s).outputs.length := by
      rw [Function.iterate_succ_apply', show step^[k] s = atYield from rfl]
      rw [hVisible, show atYield.outputs = s.outputs from hPrevious]
      simp
    have hLe : (step^[k + 1] s).outputs.length ≤ (step^[l] s).outputs.length := by
      have hDecompose : l = (l - (k + 1)) + (k + 1) := by omega
      have hState : step^[l] s = step^[l - (k + 1)] (step^[k + 1] s) := by
        nth_rw 1 [hDecompose]
        exact Function.iterate_add_apply step _ _ _
      rw [hState]
      exact (hPrefix _ _).length_le
    rw [hOut] at hLe
    omega
  rcases lt_trichotomy i j with hLt | hEq | hGt
  · exact False.elim (hEarlier i j hLt hI hJ.2.2.2)
  · exact hEq
  · exact False.elim (hEarlier j i hGt hJ hI.2.2.2)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Mount a scan certificate obtained at a sampled yield. The code
simulator only needs the observed scan result and its tick bound. -/
theorem expanderScanCertificate_mount (n m : ℕ) (eta : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hDone : s.done = false) (ticks : ℕ)
    (hCert :
      let start := {s.machine with pc := 0}
      let alloc := (arithmeticStep expanderScanAllocateCode)^[14] start
      let t := (arithmeticStep expanderRestartScanCode)^[ticks] start
      t.pc = 43 ∧ t.halted = false ∧
        t.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧
        t.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
        ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G) :
    let start := {s with machine := {s.machine with pc := 0}}
    let alloc := (arithmeticStep expanderScanAllocateCode)^[14] start.machine
    let t := (onlineStep expanderRestartScanChild n m 0 0 eta G true S tape)^[ticks] start
    t.machine.pc = 43 ∧ t.machine.halted = false ∧ t.done = false ∧ t.outputs = start.outputs ∧
      t.machine.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧
      t.machine.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
      ExpanderScanBuffer t.machine.nm t.machine.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G ∧
      t.history.2.2 = start.history.2.2 := by
  let start := {s with machine := {s.machine with pc := 0}}
  let t := (arithmeticStep expanderRestartScanCode)^[ticks] start.machine
  obtain ⟨hPC, hLive, hN, hR, hRows⟩ := hCert
  have mount := embedCoreBlock_liveRun [] expanderRestartScanCode [.yield]
    n m 0 0 eta G true S tape start ticks hDone hLive
  have shiftZero (u : ArithmeticState) : shiftPC 0 u = u := by simp [shiftPC]
  dsimp only
  rw [show (onlineStep expanderRestartScanChild n m 0 0 eta G true S tape)^[ticks] start =
      {start with machine := t, work := start.work + ticks} by
    simpa only [expanderRestartScanChild, List.length_nil, shiftZero, t] using mount]
  exact ⟨hPC, hLive, hDone, rfl, hN, hR, hRows, rfl⟩

/-- A certified private scan leaves exactly the retained graph's input
rows available at the linked coordinator's restart callback. -/
theorem expanderRoutedScan_of_certificate (slots : ℕ)
    (leading trailing : OnlineProgram) (coord outerN outerM outerT n m : ℕ)
    (eps eta : ℝ) (G birth : Graph) (S childS : Strategy)
    (s outer : InteractionState) (tapes : Fin (slots + 1) → BucketTape) (tape : BucketTape)
    (hPC : outer.machine.pc = schedulerChildEntry leading.length expanderRestartScanChild 0)
    (hMachine : {s.machine with pc := 0} = activeChildState outer.machine 0)
    (hInput : ChildInputArrays outer.machine n m eta birth s.message)
    (hFits : outer.machine.nr 1 < 2 ^ outer.machine.nr 2)
    (hLog : ChildLogConfigured outer.machine) (hRunning : outer.done = false) (hDone : s.done = false)
    (hTape : tapes (schedulerActiveSlot slots outer) = fun i => tape (s.history.2.2.length + i))
    (hScan : let start := {s.machine with pc := 0}
      let alloc := (arithmeticStep expanderScanAllocateCode)^[14] start
      ∃ ticks ≤ 29 * birth.length + 15,
        let t := (arithmeticStep expanderRestartScanCode)^[ticks] start
        t.pc = 43 ∧ t.halted = false ∧
          t.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧ t.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
          ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G) :
    let P := compiledSchedulerChild leading coord expanderRestartScanChild trailing
    let advance u x := onlineStep P outerN outerM 0 outerT eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let alloc := (arithmeticStep expanderScanAllocateCode)^[14] {s.machine with pc := 0}
    ∃ ticks ≤ (29 * birth.length + 15) * (4 * outer.machine.nr 2 + 18) + 2,
      let t := ((routed^[ticks]) (outer, tapes)).1
      let view := activeChildState t.machine 44
      t.machine.pc = coord ∧ t.work = outer.work + ticks ∧ t.outputs = outer.outputs ∧
      t.G = outer.G ∧ t.message = outer.message ∧ t.done = false ∧ t.machine.halted = false ∧
      ChildRunFrame outer.machine t.machine ∧
      view.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧ view.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
      ExpanderScanBuffer view.nm view.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G ∧
      t.history.1 = outer.history.1 ∧ t.history.2.1 = outer.history.2.1 ∧
      t.history.2.2.length = outer.history.2.2.length := by
  let start := {s with machine := {s.machine with pc := 0}}
  let step := onlineStep expanderRestartScanChild n m 0 0 eta birth true childS tape
  obtain ⟨j, hJ, cert⟩ := hScan
  obtain ⟨hAt, hLive, hOpen, hOut, hN, hR, hRows, noRead⟩ :=
    expanderScanCertificate_mount n m eta birth childS tape s hDone j cert
  let v := step^[j] start
  change v.machine.pc = 43 at hAt
  change v.machine.halted = false at hLive
  change v.done = false at hOpen
  change v.outputs = start.outputs at hOut
  have hFetch : expanderRestartScanChild[v.machine.pc]? = some .yield :=
    (congrArg (fun pc => expanderRestartScanChild[pc]?) hAt).trans expanderRestartScanChild_yield
  have hMore : ∃ k, start.outputs.length < (step^[k] start).outputs.length := by
    refine ⟨j + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    change start.outputs.length < (step v).outputs.length
    rw [show (step v).outputs = v.outputs ++ [⟨v.G, readOutput v.machine, v.work + 1⟩] from
      onlineStep_yield_outputs expanderRestartScanChild n m 0 0 eta birth true childS tape
        v hOpen hLive hFetch, hOut]
    simp
  obtain ⟨k, ticks, hTicks, stores, run⟩ := expander_routed_activation slots leading trailing
    expanderRestartScanChild coord outerN outerM outerT n m 0 eps eta G birth true true
    S childS outer start tapes tape hPC hMachine hInput hFits hLog hRunning hTape hMore
  dsimp only at run
  obtain ⟨hCoord, _, hWork, hOutputs, hG, hMessage, hHistoryN, hHistoryR, _, hView, hFrame, _, _, _,
    kOpen, kLive, kFetch, kOut, _, hOuterDone, hOuterLive, _, historyCounts, _⟩ := run
  have hEq : k = j := expanderPrivateYield_unique expanderRestartScanChild n m 0 0 eta birth true
    childS tape start k j ⟨kOpen, kLive, kFetch, kOut⟩ ⟨hOpen, hLive, hFetch, hOut⟩
  subst k
  have hPaused : (pausedYield expanderRestartScanChild n m 0 0 eta birth true tape v).machine =
      {v.machine with pc := 44} := by
    simp [pausedYield, onlineStep, hOpen, hLive, hAt, expanderRestartScanChild_yield]
  change activeChildState _ (v.machine.pc + 1) =
    (pausedYield expanderRestartScanChild n m 0 0 eta birth true tape v).machine at hView
  rw [hAt, hPaused] at hView
  refine ⟨ticks, hTicks.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hJ) _),
    hCoord, hWork, hOutputs, hG, hMessage, hOuterDone, hOuterLive, hFrame, ?_, ?_, ?_,
    hHistoryN, hHistoryR, ?_⟩
  · rw [hView]
    exact hN
  · rw [hView]
    exact hR
  · rw [hView]
    exact hRows
  · change _ + start.history.2.2.length = _ + v.history.2.2.length at historyCounts
    rw [show v.history.2.2 = start.history.2.2 from noRead] at historyCounts
    exact Nat.add_right_cancel historyCounts

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- A sampled phase's scan runs in the retiring slot and reaches the
linked restart entry with exactly the live edges in its export rows. -/
theorem expanderCoordinator_scanRouted (D q K n m T slots cap : ℕ)
    (eps eta : ℝ) (G birth : Graph) (S childS : Strategy)
    (s outer : InteractionState) (tapes : Fin (slots + 1) → BucketTape) (tape : BucketTape)
    (hPC : outer.machine.pc = (expanderCoordinatorAddresses D q K).restartScan)
    (hMachine : {s.machine with pc := 0} = activeChildState outer.machine 0)
    (hInput : ChildInputArrays outer.machine n cap eta birth s.message)
    (hFits : outer.machine.nr 1 < 2 ^ outer.machine.nr 2)
    (hLog : ChildLogConfigured outer.machine) (hRunning : outer.done = false) (hDone : s.done = false)
    (hTape : tapes (schedulerActiveSlot slots outer) = fun i => tape (s.history.2.2.length + i))
    (hScan : let start := {s.machine with pc := 0}
      let alloc := (arithmeticStep expanderScanAllocateCode)^[14] start
      ∃ ticks ≤ 29 * birth.length + 15,
        let t := (arithmeticStep expanderRestartScanCode)^[ticks] start
        t.pc = 43 ∧ t.halted = false ∧
          t.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧ t.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
          ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let alloc := (arithmeticStep expanderScanAllocateCode)^[14] {s.machine with pc := 0}
    ∃ ticks ≤ (29 * birth.length + 15) * (4 * outer.machine.nr 2 + 18) + 2,
      let t := ((routed^[ticks]) (outer, tapes)).1
      let view := activeChildState t.machine 44
      t.machine.pc = A.restart ∧ t.work = outer.work + ticks ∧ t.outputs = outer.outputs ∧
      t.G = outer.G ∧ t.message = outer.message ∧ t.done = false ∧ t.machine.halted = false ∧
      ChildRunFrame outer.machine t.machine ∧
      view.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧ view.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
      ExpanderScanBuffer view.nm view.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G ∧
      t.history.1 = outer.history.1 ∧ t.history.2.1 = outer.history.2.1 ∧
      t.history.2.2.length = outer.history.2.2.length := by
  let A := expanderCoordinatorAddresses D q K
  obtain ⟨pre, post, length, code⟩ := expanderCoordinator_scanLayout D q K
  have entry : outer.machine.pc = schedulerChildEntry pre.length expanderRestartScanChild 0 := by
    rw [hPC, schedulerChildEntry, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, length]
  have run := expanderRoutedScan_of_certificate slots pre post A.restart n m T n cap eps eta G birth
    S childS s outer tapes tape entry hMachine hInput hFits hLog hRunning hDone hTape hScan
  dsimp only at run ⊢
  rw [← code] at run
  exact run

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- After an expired phase, export the full live graph, including the
edges absent from its sparse output, then commit its new input arrays. -/
theorem expanderLoop_export (x : ExpanderLoopInput) (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (start : ℕ) (source : InteractionState)
    (hPC : (x.run tapes start).1.machine.pc = x.addresses.restartScan)
    (hDone : (x.run tapes start).1.done = false) (hLocalDone : source.done = false)
    (hView : {source.machine with pc := 0} = activeChildState (x.run tapes start).1.machine 0)
    (hInput : ChildInputArrays (x.run tapes start).1.machine x.n p.birth.length x.eta p.birth source.message)
    (hCapacity : (x.run tapes start).1.machine.nr 1 < 2 ^ (x.run tapes start).1.machine.nr 2)
    (hLog : ChildLogConfigured (x.run tapes start).1.machine)
    (hTape : (x.run tapes start).2 (schedulerActiveSlot x.slots (x.run tapes start).1) =
      fun i => tapes p.slot (source.history.2.2.length + i))
    (hGraph : source.G = (x.run tapes start).1.G)
    (hCount : (x.run tapes start).1.machine.nr 60 = source.G.length)
    (hLabels : (x.run tapes start).1.machine.nr 62 = x.n)
    (hShort : source.G.length ≤ p.birth.length)
    (hUnit : UnweightedInput source.G) (hBirthUnit : UnweightedInput p.birth)
    (hScan : let seed := {source.machine with pc := 0}
      let alloc := (arithmeticStep expanderScanAllocateCode)^[14] seed
      ∃ ticks ≤ 29 * p.birth.length + 15,
        let s := (arithmeticStep expanderRestartScanCode)^[ticks] seed
        s.pc = 43 ∧ s.halted = false ∧
          s.nr 25 = alloc.nr 17 + 3 + 3 * source.G.length ∧
          s.nr 26 = alloc.nr 18 + 1 + source.G.length ∧
          ExpanderScanBuffer s.nm s.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) source.G) :
    ∃ scanTicks commitTicks,
      scanTicks ≤ (29 * p.birth.length + 15) * (4 * (x.run tapes start).1.machine.nr 2 + 18) + 2 ∧
      commitTicks = 21 * source.G.length + 8 * (x.run tapes start).1.machine.nr 2 + 48 ∧
      let committed := (x.run tapes (start + scanTicks + commitTicks)).1
      committed.machine.pc = x.addresses.restart + 60 ∧
      committed.done = false ∧ committed.machine.halted = false ∧
      committed.G = source.G ∧ committed.outputs = (x.run tapes start).1.outputs ∧
      committed.work = (x.run tapes start).1.work + scanTicks + commitTicks ∧
      ChildInputArrays committed.machine x.n source.G.length x.eta source.G ([], []) ∧
      (∀ j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ),
        committed.machine.nr j = (x.run tapes start).1.machine.nr j) ∧
      (∀ i ≥ (x.run tapes start).1.machine.nr 56, committed.machine.nm i = (x.run tapes (start + scanTicks)).1.machine.nm i) ∧
      committed.machine.rm = (x.run tapes (start + scanTicks)).1.machine.rm ∧
      ChildRunFrame (x.run tapes start).1.machine (x.run tapes (start + scanTicks)).1.machine ∧
      committed.history.2.2.length = (x.run tapes start).1.history.2.2.length := by
  let initial := x.run tapes start
  obtain ⟨scanTicks, scanBound, atCommit, scanWork, scanOutputs, scanGraph, _, scanDone, scanLive,
    frame, cursor, _, rows, _, _, scanReads⟩ :=
    expanderCoordinator_scanRouted x.D x.q x.strength x.n x.m x.T x.slots p.birth.length x.eps x.eta
      x.graph p.birth x.strategy (p.response tapes) source initial.1 initial.2 (tapes p.slot)
      hPC hView hInput hCapacity hLog hDone hLocalDone hTape hScan
  let scannedAt := start + scanTicks
  let scanned := x.run tapes scannedAt
  let alloc := (arithmeticStep expanderScanAllocateCode)^[14] {source.machine with pc := 0}
  have scanState : (x.step^[scanTicks]) initial = scanned := (x.run_add tapes start scanTicks).symm
  unfold ExpanderLoopInput.step at scanState
  rw [scanState] at atCommit scanWork scanOutputs scanGraph scanDone scanLive frame cursor rows scanReads
  have count : scanned.1.machine.nr 60 = source.G.length :=
    (frame.control 60 (by decide)).trans hCount
  have labels : scanned.1.machine.nr 62 = x.n := (frame.control 62 (by decide)).trans hLabels
  let commitTicks := 21 * source.G.length + 8 * scanned.1.machine.nr 2 + 48
  obtain ⟨_, committedPC, committedLive, state, inputs, regs, nat, real⟩ :=
    expanderCoordinator_restartCommitRouted x.D x.q x.strength x.n x.m x.T x.slots p.birth.length
      44 (alloc.nr 17 + 3) (alloc.nr 18 + 1) x.eps x.eta x.graph p.birth source.G x.strategy
      scanned.1 scanned.2 source.message atCommit scanDone scanLive count labels
      (hInput.preserve frame) hShort hBirthUnit hUnit (by simpa only [Nat.add_assoc] using cursor) rows
  have commitState : (x.step^[commitTicks]) scanned = x.run tapes (scannedAt + commitTicks) :=
    (x.run_add tapes scannedAt commitTicks).symm
  unfold ExpanderLoopInput.step at commitState
  rw [commitState] at committedPC committedLive state inputs regs nat real
  refine ⟨scanTicks, commitTicks, scanBound, ?_, committedPC,
    (congrArg InteractionState.done state).trans scanDone, committedLive, ?_, ?_, ?_, inputs, ?_, ?_,
    real, frame, ?_⟩
  · change 21 * source.G.length + 8 * scanned.1.machine.nr 2 + 48 = _
    rw [frame.control 2 (by decide)]
  · have same := congrArg InteractionState.G state
    exact same.trans (scanGraph.trans hGraph.symm)
  · have same := congrArg InteractionState.outputs state
    exact same.trans scanOutputs
  · have same := congrArg InteractionState.work state
    change (x.run tapes (scannedAt + commitTicks)).1.work = scanned.1.work + commitTicks at same
    rw [same, scanWork]
  · intro j hj
    exact (regs j hj).trans (frame.control j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega))
  · intro i hi
    exact nat i (by rwa [frame.control 56 (by decide)])
  · exact (congrArg (fun z : InteractionState => z.history.2.2.length) state).trans scanReads

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Supplying the coefficient changes only two real assignments.
In particular, it leaves every yield fetch unchanged. -/
theorem expanderConfiguredYield_to_raw (K pc : ℕ)
    (yielded : (configurableAdditiveProgram 2000 2001)[pc]? = some .yield) :
    (sampledRefreshProgram K)[pc]? = some .yield := by
  have room126 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).1).1
  have room316 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).2).1
  by_cases first : pc = 126
  · subst pc
    simp only [configurableAdditiveProgram, List.getElem?_set_ne (by decide : 316 ≠ 126),
      List.getElem?_set_self room126] at yielded
    cases yielded
  by_cases second : pc = 316
  · subst pc
    unfold configurableAdditiveProgram at yielded
    rw [List.getElem?_set_self (by simpa only [List.length_set] using room316)] at yielded
    cases yielded
  rw [← sampledStrength_replace K]
  simpa only [configurableAdditiveProgram, List.getElem?_set_ne (Ne.symm first),
    List.getElem?_set_ne (Ne.symm second)] using yielded

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- Supplying the sampler coefficient does not change the edge-export
scan. The scan reads the graph, its flags, and its own control registers. -/
def expanderScanParameters (s : ArithmeticState) (c : ℝ) : ArithmeticState :=
  {s with rr := Function.update (Function.update s.rr 2001 0) 2000 c}

def scanLow (i : ℕ) : Prop := i < 2000

def expanderScanSafe : ArithmeticInstruction → Prop
  | .realLoad i _ | .realStore _ i | .realConst i _ => scanLow i
  | .realBranch i j _ _ => scanLow i ∧ scanLow j
  | .realAdd i j k | .realSub i j k | .realMul i j k | .realDiv i j k =>
      scanLow i ∧ scanLow j ∧ scanLow k
  | _ => True

private instance (op : ArithmeticInstruction) : Decidable (expanderScanSafe op) := by
  cases op <;> simp only [expanderScanSafe, scanLow] <;> infer_instance

theorem expanderScanParameters_step (P : List ArithmeticInstruction)
    (safe : ∀ op ∈ P, expanderScanSafe op) (s : ArithmeticState) (c : ℝ) :
    arithmeticStep P (expanderScanParameters s c) = expanderScanParameters (arithmeticStep P s) c := by
  cases halted : s.halted
  · cases fetch : P[s.pc]? with
    | none => simp [arithmeticStep, expanderScanParameters, halted, fetch]
    | some op =>
      have h := safe op (List.mem_of_getElem? fetch)
      have lo (i : ℕ) (hi : scanLow i) : i ≠ 2000 ∧ i ≠ 2001 := by unfold scanLow at hi; omega
      have read (i : ℕ) (hi : scanLow i) : (expanderScanParameters s c).rr i = s.rr i := by
        obtain ⟨a, b⟩ := lo i hi
        simp [expanderScanParameters, Function.update_of_ne a, Function.update_of_ne b]
      have commute (i : ℕ) (hi : scanLow i) (v : ℝ) :
          Function.update (expanderScanParameters s c).rr i v =
            Function.update (Function.update (Function.update s.rr i v) 2001 0) 2000 c := by
        obtain ⟨a, b⟩ := lo i hi
        simp only [expanderScanParameters]
        funext j
        by_cases atI : j = i
        · subst j; simp [Function.update_apply, a, b]
        · simp [Function.update_apply, atI]
      cases op <;> simp only [expanderScanSafe] at h
      all_goals
        try have first := h.1
        try have second := h.2
        try have second := h.2.1
        try have third := h.2.2
        simp_all [arithmeticStep, expanderScanParameters] <;> (try split) <;> rfl
  · simp [arithmeticStep, expanderScanParameters, halted]

theorem expanderScanParameters_iterate (P : List ArithmeticInstruction)
    (safe : ∀ op ∈ P, expanderScanSafe op) (s : ArithmeticState) (c : ℝ) (ticks : ℕ) :
    (arithmeticStep P)^[ticks] (expanderScanParameters s c) =
      expanderScanParameters ((arithmeticStep P)^[ticks] s) c := by
  induction ticks with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, expanderScanParameters_step P safe]

/-- Read the scan certificate belonging to this precise private yield
from the accepted good-tape event. -/
theorem expanderLoop_scanCertificate {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted : ℕ} {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (activated : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (clean : x.clean tapes) (sampled : q.sampled = true) (dense : x.n < q.birth.length)
    (unclipped : budgetSamplingRate x.childStrength q.birth.length x.eta
      (initialMaxDegree x.n q.birth) ≠ 1) :
    let child := q.child tapes
    let seed := {child.machine with pc := 0}
    let alloc := (arithmeticStep expanderScanAllocateCode)^[14] seed
    child.machine.pc = 1270 ∧
    ∃ ticks ≤ 29 * q.birth.length + 15,
      let t := (arithmeticStep expanderRestartScanCode)^[ticks] seed
      t.pc = 43 ∧ t.halted = false ∧
        t.nr 25 = alloc.nr 17 + 3 + 3 * child.G.length ∧
        t.nr 26 = alloc.nr 18 + 1 + child.G.length ∧
        ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) child.G := by
  let rawRun i := interaction (sampledRefreshProgram x.childStrength) x.n q.birth.length 0 q.birth.length
    x.eta q.birth true (q.response tapes) (tapes q.slot) i
  let raw := rawRun q.childTick
  let c : ℝ := (10000 * x.childStrength : ℕ)
  have transport : q.child tapes = supplyRealParameter 2000 c (supplyRealParameter 2001 0 raw) :=
    q.sampledRun tapes sampled q.childTick
  have seen : expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy q.slot tapes =
      (true, initialNatInput x.n q.birth.length q.birth) := by
    rw [activated.slot, activated.birth]
    exact ready.birthObserved (activated.mode.symm.trans sampled)
  obtain ⟨_, certificate⟩ := expanderPhaseRestartFailure_good x.program x.n x.m x.T x.addresses.sampledChild
    x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph q.birth
    x.strategy q.slot tapes seen (activated.birth.symm ▸ ready.birthValid)
    (activated.birth.symm ▸ ready.birthUnit) (clean q.slot)
  obtain ⟨stop, finished, scans⟩ := certificate ⟨dense, unclipped⟩
  have opened : raw.done = false := (congrArg InteractionState.done transport).symm.trans activated.childDone
  have alive : raw.machine.halted = false :=
    (congrArg (fun s : InteractionState => s.machine.halted) transport).symm.trans activated.childLive
  have early : q.childTick < stop := by
    by_contra! later
    have fixed : rawRun q.childTick = rawRun stop :=
      interaction_after_inactive (sampledRefreshProgram x.childStrength) x.n q.birth.length 0 q.birth.length
        x.eta q.birth true (q.response tapes) (tapes q.slot) later (Or.inl finished)
    change (rawRun q.childTick).done = false at opened
    change (rawRun stop).done = true at finished
    rw [fixed, finished] at opened
    exact Bool.noConfusion opened
  have fetched : (sampledRefreshProgram x.childStrength)[raw.machine.pc]? = some .yield := by
    apply expanderConfiguredYield_to_raw
    simpa only [transport, supplyRealParameter, ExpanderLoopPhase.program, sampled, if_true] using activated.childYield
  obtain ⟨pc, ticks, time, scanPC, scanLive, cursorN, cursorR, buffer⟩ :=
    scans q.childTick early opened alive fetched
  let seed : ArithmeticState := {raw.machine with pc := 0}
  have allocate := expanderScanParameters_iterate expanderScanAllocateCode (by decide) seed c 14
  have scan := expanderScanParameters_iterate expanderRestartScanCode (by decide) seed c ticks
  dsimp only
  rw [transport]
  refine ⟨pc, ticks, time, ?_⟩
  change let t := (arithmeticStep expanderRestartScanCode)^[ticks] (expanderScanParameters seed c)
    let a := (arithmeticStep expanderScanAllocateCode)^[14] (expanderScanParameters seed c)
    t.pc = 43 ∧ t.halted = false ∧
      t.nr 25 = a.nr 17 + 3 + 3 * raw.G.length ∧ t.nr 26 = a.nr 18 + 1 + raw.G.length ∧
      ExpanderScanBuffer t.nm t.rm (a.nr 17 + 3) (a.nr 18 + 1) raw.G
  rw [scan, allocate]
  exact ⟨scanPC, scanLive, cursorN, cursorR, buffer⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

theorem ExpanderLoopDecision.input {x : ExpanderLoopInput} {s t : InteractionState}
    {ticks n m : ℕ} {retire : Prop} {g : Graph} {eta : ℝ} {msg : EncodedUpdate}
    (d : ExpanderLoopDecision x s t ticks retire)
    (a : ChildInputArrays s.machine n m eta g msg) :
    ChildInputArrays t.machine n m eta g msg := by
  have reg j (hj : 17 ≤ j ∧ j ≤ 24 ∨ j = 56) : t.machine.nr j = s.machine.nr j :=
    d.registers j (by omega) (by omega) (by omega)
  have arr {α : Type} {j : ℕ} {old new : ℕ → α} {v : List α}
      (lo : 17 ≤ j) (hi : j ≤ 20) (memory : new = old)
      (input : ChildArray old (s.machine.nr j) (s.machine.nr (j + 4)) v) :
      ChildArray new (t.machine.nr j) (t.machine.nr (j + 4)) v := by
    rw [memory, reg j (by omega), reg (j+4) (by omega)]
    exact input
  refine ⟨arr (by decide) (by decide) d.nat a.initN, arr (by decide) (by decide) d.real a.initR,
    arr (by decide) (by decide) d.nat a.updateN, arr (by decide) (by decide) d.real a.updateR, ?_⟩
  intro j hj hj'
  rw [reg j (by omega), reg (j+4) (by omega), reg 56 (by omega)]
  exact a.reserved j hj hj'

theorem ExpanderLoopDecision.configured {x : ExpanderLoopInput} {s t : InteractionState}
    {ticks : ℕ} {retire : Prop} (d : ExpanderLoopDecision x s t ticks retire)
    (h : ChildLogConfigured s.machine) : ChildLogConfigured t.machine := by
  constructor
  · rw [d.registers 1 (by decide) (by decide) (by decide)]
    exact h.active
  · rw [d.registers 41 (by decide) (by decide) (by decide), d.registers 2 (by decide) (by decide) (by decide)]
    exact h.stride
  · rw [d.registers 40 (by decide) (by decide) (by decide),
      d.registers 2 (by decide) (by decide) (by decide), d.registers 56 (by decide) (by decide) (by decide)]
    exact h.cursor

/-- Run the certified export at the actual dispatch endpoint. Its source
is the paused private child, including parallel-edge identities. -/
theorem expanderLoop_retiredExport {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks : ℕ} {p q : ExpanderLoopPhase x}
    {stores : List (Bool × ℕ)} (ready : ExpanderLoopReady x tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (activation : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (decision : ExpanderLoopDecision x (x.run tapes q.callbackTick).1
      (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (dispatchTape : (x.run tapes (q.callbackTick + dispatchTicks)).2 = (x.run tapes q.callbackTick).2)
    (retired : q.retires (x.run tapes q.callbackTick).1)
    (clean : x.clean tapes) (dense : x.n < q.birth.length)
    (unclipped : budgetSamplingRate x.childStrength q.birth.length x.eta
      (initialMaxDegree x.n q.birth) ≠ 1) :
    ∃ scanTicks commitTicks,
      let start := q.callbackTick + dispatchTicks
      let source := q.child tapes
      let s := (x.run tapes start).1
      let t := (x.run tapes (start + scanTicks + commitTicks)).1
      scanTicks ≤ (29 * q.birth.length + 15) * (4 * s.machine.nr 2 + 18) + 2 ∧
      commitTicks = 21 * source.G.length + 8 * s.machine.nr 2 + 48 ∧
      t.machine.pc = x.addresses.restart + 60 ∧ t.done = false ∧ t.machine.halted = false ∧
      t.G = (x.run tapes (tick + 1)).1.G ∧ t.outputs = (x.run tapes (tick + 1)).1.outputs ∧
      t.work = s.work + scanTicks + commitTicks ∧
      ChildInputArrays t.machine x.n source.G.length x.eta source.G ([], []) ∧
      (∀ j ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ), t.machine.nr j = s.machine.nr j) ∧
      (∀ i ≥ s.machine.nr 56, t.machine.nm i = (x.run tapes (start + scanTicks)).1.machine.nm i) ∧
      t.machine.rm = (x.run tapes (start + scanTicks)).1.machine.rm ∧
      ChildRunFrame s.machine (x.run tapes (start + scanTicks)).1.machine ∧
      t.history.2.2.length = s.history.2.2.length := by
  let start := q.callbackTick + dispatchTicks
  let s := (x.run tapes start).1
  let before := (x.run tapes q.callbackTick).1
  let v := q.child tapes
  let source := q.child tapes
  obtain ⟨_, scan⟩ := expanderLoop_scanCertificate ready activation clean retired.1 dense unclipped
  have graph : source.G = s.G :=
    activation.childGraph.trans ((congrArg InteractionState.G decision.state).trans activation.graph).symm
  have regs j (h : j = 1 ∨ j = 2 ∨ j = 62) : s.machine.nr j = (x.run tapes tick).1.machine.nr j :=
    (decision.registers j (by omega) (by omega) (by omega)).trans
      ((activation.runFrame.control j (by omega)).trans (activation.registers j (by simp; omega)))
  have slotReg : s.machine.nr 1 = q.slot.val :=
    (regs 1 (by decide)).trans (ready.slot.trans (congrArg Fin.val activation.slot).symm)
  have slot : schedulerActiveSlot x.slots s = q.slot := by
    unfold schedulerActiveSlot
    rw [slotReg, dif_pos q.slot.isLt]
  have fit : s.machine.nr 1 < 2 ^ s.machine.nr 2 := by
    rw [slotReg, regs 2 (by decide), ready.bits]
    exact (Nat.le_of_lt_succ q.slot.isLt).trans_lt (capacity_lt_two_pow_bits x.slots)
  have remaining : (x.run tapes start).2 (schedulerActiveSlot x.slots s) =
      fun i => tapes q.slot (source.history.2.2.length + i) := by
    rw [slot, dispatchTape, activation.remaining, ← activation.slot, Function.update_self]
  have localView : {source.machine with pc := 0} = activeChildState s.machine 0 := by
    have checkpoint := (decision.view (v.machine.pc + 1)).trans activation.view
    rw [show (q.paused tapes).machine = {v.machine with pc := v.machine.pc+1} from
      expanderPrivateCheckpoint_memory q.program x.n q.birth.length 0 q.birth.length
        x.eta q.birth true (tapes q.slot) v activation.childDone activation.childLive activation.childYield] at checkpoint
    exact (congrArg (fun u : ArithmeticState => {u with pc := 0}) checkpoint).symm
  have input : ChildInputArrays s.machine x.n q.birth.length x.eta q.birth source.message := by
    change ChildInputArrays s.machine x.n q.birth.length x.eta q.birth (q.child tapes).message
    rw [activation.localMessage]
    exact decision.input activation.childInput
  have config := decision.configured
    (expanderLogConfigured_afterChild activation.configured activation.runFrame activation.log)
  obtain ⟨sTicks, cTicks, scanTime, commitTime, pc, openState, live, tGraph, tOutputs, time, inputs,
    registers, nat, real, frame, history⟩ :=
    expanderLoop_export x q tapes start source (decision.scan retired)
      ((congrArg InteractionState.done decision.state).trans activation.openState)
      activation.childDone
      localView input fit config remaining graph
      ((decision.retirementCount retired).trans (congrArg List.length (activation.graph.trans activation.childGraph.symm)))
      ((regs 62 (by decide)).trans ready.labels)
      (by
        have h := retired.2.2
        rw [activation.graph, ← activation.childGraph] at h
        change 2 * source.G.length < q.birth.length at h
        omega)
      (by rw [show source.G = _ from activation.childGraph]; exact deletion.inputs.1)
      (activation.birth.symm ▸ ready.birthUnit)
      scan
  exact ⟨sTicks, cTicks, scanTime, commitTime, pc, openState, live,
    tGraph.trans activation.childGraph,
    tOutputs.trans ((congrArg InteractionState.outputs decision.state).trans activation.outputs),
    time, inputs, registers, nat, real, frame, history⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

theorem expanderSeeded_support (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m T : ℕ) (eta : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape)
    (seed : InteractionState) (init : RegistersSupported regs seed.machine) (k : ℕ) :
    RegistersSupported regs (((onlineStep P n m 0 T eta G true S tape)^[k]) seed).machine := by
  induction k with
  | zero => exact init
  | succ k ih =>
    let s := ((onlineStep P n m 0 T eta G true S tape)^[k]) seed
    change RegistersSupported regs s.machine at ih
    rw [Function.iterate_succ_apply']
    change RegistersSupported regs (onlineStep P n m 0 T eta G true S tape s).machine
    by_cases stop : s.done = true ∨ s.machine.halted = true
    · simpa [onlineStep, stop] using ih
    have live : s.machine.halted = false := by cases h : s.machine.halted <;> simp_all
    cases fetch : P[s.machine.pc]? with
    | none =>
      simp only [onlineStep, stop, if_false, fetch]
      exact ⟨ih.natural, ih.real⟩
    | some op =>
      have writes := tracked op (List.mem_of_getElem? fetch)
      cases op with
      | core ins =>
        have step := coreSupport (onlineCoreCode P) s.machine ins live (by simp [onlineCoreCode, fetch]) ih writes
        rw [onlineStep_core_fetch P n m 0 T eta G true S tape s ins
          (by cases h : s.done <;> simp_all) live fetch]
        exact step
      | yield =>
        simp only [onlineStep, stop, if_false, fetch]
        split <;> (try split) <;> exact ⟨ih.natural, ih.real⟩
      | _ =>
        constructor
        all_goals
          intro i absent
          simp_all [onlineStep, destination, Function.update_apply, ih.natural, ih.real] <;>
            rintro rfl <;> contradiction

/-- At public yields only the registers of the two existing child
programs and the supplied coefficient can occur in the active view. -/
theorem expanderLoop_supportedView {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick : ℕ} {p : ExpanderLoopPhase x}
    (opened : (p.child tapes).done = false) (running : (p.child tapes).machine.halted = false)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield)
    (view : activeChildState (x.run tapes tick).1.machine ((p.child tapes).machine.pc + 1) =
      (p.paused tapes).machine) :
    RegistersSupported expanderRestartRegisters (activeChildState (x.run tapes tick).1.machine 0) := by
  have coefficient : (true, 2000) ∈ expanderRestartRegisters :=
    switchRegisters_strength_mem _ _
  have pSeed : RegistersSupported expanderRestartRegisters p.seed.machine := by
    constructor
    · intro i _
      rfl
    · intro i absent
      have notCoefficient : i ≠ 2000 := fun hi => absent (hi.symm ▸ coefficient)
      simp [ExpanderLoopPhase.seed, supplyRealParameter, Function.update_apply, notCoefficient]
  have pCode : ∀ op ∈ p.program, ∀ r, destination op = some r → r ∈ expanderRestartRegisters := by
    intro op h r eq
    apply switchRegisters_le_withStrength
    simp only [switchRegisters, List.mem_eraseDups, List.mem_filterMap]
    refine ⟨op, ?_, eq⟩
    cases mode : p.sampled
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
        (by simpa only [ExpanderLoopPhase.program, mode, Bool.false_eq_true, if_false] using h))))
    · exact List.mem_append.mpr (.inr
        (by simpa only [ExpanderLoopPhase.program, mode, if_true] using h))
  have supported := expanderSeeded_support p.program expanderRestartRegisters pCode x.n
    p.birth.length p.birth.length x.eta p.birth (p.response tapes) (tapes p.slot) p.seed pSeed p.childTick
  have paused : (p.paused tapes).machine =
      {(p.child tapes).machine with pc := (p.child tapes).machine.pc + 1} := by
    exact expanderPrivateCheckpoint_memory p.program x.n p.birth.length 0 p.birth.length
      x.eta p.birth true (tapes p.slot) (p.child tapes) opened running yielded
  have state := congrArg (fun s : ArithmeticState => {s with pc := 0}) view
  change activeChildState (x.run tapes tick).1.machine 0 = _ at state
  rw [state, paused]
  exact ⟨supported.natural, supported.real⟩

/-- Transfer untouched-slot observations from a new child entry to its
first publication. The physical buffer replay changes none of them. -/
theorem expanderLoop_unusedAfterFresh {x : ExpanderLoopInput} {tapes : x.Tapes}
    {start finish : ℕ} {p next : ExpanderLoopPhase x}
    (first : ExpanderFreshPassageData tapes start finish p next) (time : start ≤ finish)
    {j : Fin (x.slots+1)} (high : p.slot.val < j.val)
    (old : ExpanderUnusedSlot p tapes start j)
    (neverEntered : ∀ i, start ≤ i → i < finish → (x.run tapes i).1.machine.pc = x.addresses.sampledChild →
      schedulerActiveSlot x.slots (x.run tapes i).1 = p.slot)
    (openState : (x.run tapes finish).1.done = false) (live : (x.run tapes finish).1.machine.halted = false) :
    ExpanderUnusedSlot next tapes finish j := by
  have ne : p.slot ≠ j := fun h => (Nat.ne_of_lt high) (congrArg Fin.val h)
  have pub := expanderLoop_otherPublications p tapes start finish j time (by
    intro i lo hi entry
    exact (x.noPublicBefore tapes start finish first.outputs openState live i lo hi entry).elim)
  have draw := expanderLoop_otherRead p tapes start finish j time (by
    intro i lo hi isDraw
    rw [first.reads i lo hi isDraw]
    exact ne)
  obtain ⟨nat, real⟩ := first.banks j high old.nat old.real
  exact ⟨(fun i hi entry => by
      by_cases before : i < start
      · exact old.noBirth i before entry
      · rw [neverEntered i (Nat.le_of_not_gt before) hi entry]
        exact ne),
    pub.trans old.noPublications, draw.trans old.noDraws, (first.otherTape j ne.symm).trans old.tape, nat, real⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

/-- Only the retired slot runs the export scan. Committing the
replacement input leaves the context banks above register 56 intact. -/
theorem expanderLoop_futureAtCommit {x : ExpanderLoopInput} {tapes : x.Tapes}
    {tick firstWork id mounted dispatchTicks scanned committed : ℕ}
    {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)} {j : Fin (x.slots+1)}
    (ready : ExpanderLoopReady x tapes tick firstWork p) (state : ExpanderLoopMachineCheckpoint tapes tick p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1 (x.run tapes (q.callbackTick+dispatchTicks)).1
      dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (high : q.slot.val < j.val)
    (regs : ∀ i ∈ ([1, 2, 17, 18, 19, 20, 56, 57, 60, 61, 62] : List ℕ),
      (x.run tapes committed).1.machine.nr i = (x.run tapes (q.callbackTick+dispatchTicks)).1.machine.nr i)
    (nat : ∀ i ≥ (x.run tapes (q.callbackTick+dispatchTicks)).1.machine.nr 56,
      (x.run tapes committed).1.machine.nm i = (x.run tapes scanned).1.machine.nm i)
    (real : (x.run tapes committed).1.machine.rm = (x.run tapes scanned).1.machine.rm)
    (scanFrame : ChildRunFrame (x.run tapes (q.callbackTick+dispatchTicks)).1.machine (x.run tapes scanned).1.machine) :
    contextBankView (x.run tapes committed).1.machine.nm ((x.run tapes committed).1.machine.nr 56)
      ((x.run tapes committed).1.machine.nr 2) j.val = (fun _ => 0) ∧
    contextBankView (x.run tapes committed).1.machine.rm ((x.run tapes committed).1.machine.nr 56)
      ((x.run tapes committed).1.machine.nr 2) j.val = (fun _ => 0) := by
  let initial := (x.run tapes tick).1.machine
  let receiver := (x.run tapes mounted).1.machine
  let callback := (x.run tapes q.callbackTick).1.machine
  let dispatched := (x.run tapes (q.callbackTick+dispatchTicks)).1.machine
  let committedState := (x.run tapes committed).1.machine
  have prior := state.unused j (by rwa [a.slot] at high)
  have receiverNat : contextBankView receiver.nm (receiver.nr 56) (receiver.nr 2) j.val = (fun _ => 0) := by
    rw [show receiver.nr 56 = initial.nr 56 from a.registers 56 (by decide),
      show receiver.nr 2 = initial.nr 2 from a.registers 2 (by decide)]
    funext i
    unfold contextBankView
    rw [expanderLoop_receiveHigh ready deletion a _ (by
      unfold contextAddress
      have pos : 0 < 2^initial.nr 2 := by positivity
      exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))]
    exact congrFun prior.nat i
  have receiverReal : contextBankView receiver.rm (receiver.nr 56) (receiver.nr 2) j.val = (fun _ => 0) := by
    rw [show receiver.nr 56 = initial.nr 56 from a.registers 56 (by decide),
      show receiver.nr 2 = initial.nr 2 from a.registers 2 (by decide), show receiver.rm = initial.rm from a.realPrefix]
    exact prior.real
  have atMounted : receiver.nr 1 = q.slot.val :=
    (a.registers 1 (by decide)).trans (ready.slot.trans (congrArg Fin.val a.slot).symm)
  have slotFits : j.val < 2^x.bits := (Nat.le_of_lt_succ j.isLt).trans_lt (capacity_lt_two_pow_bits x.slots)
  have recvBits : receiver.nr 2 = x.bits := (a.registers 2 (by decide)).trans ready.bits
  obtain ⟨n, r⟩ := expanderFreshBanks_of_childFrame j.val a.runFrame
    (by rwa [recvBits]) (by rw [atMounted]; omega) (by omega) receiverNat receiverReal
  have dispatchedNat : contextBankView dispatched.nm (dispatched.nr 56) (dispatched.nr 2) j.val = (fun _ => 0) := by
    dsimp only [dispatched]
    rw [d.nat, d.registers 56 (by decide) (by decide) (by decide),
      d.registers 2 (by decide) (by decide) (by decide)]
    exact n
  have dispatchedReal : contextBankView dispatched.rm (dispatched.nr 56) (dispatched.nr 2) j.val = (fun _ => 0) := by
    dsimp only [dispatched]
    rw [d.real, d.registers 56 (by decide) (by decide) (by decide),
      d.registers 2 (by decide) (by decide) (by decide)]
    exact r
  have dk : dispatched.nr 1 = q.slot.val :=
    (d.registers 1 (by decide) (by decide) (by decide)).trans (expanderLoop_activatedRegister ready a)
  have dispatchBits : dispatched.nr 2 = x.bits :=
    (d.registers 2 (by decide) (by decide) (by decide)).trans
      ((a.runFrame.control 2 (by decide)).trans recvBits)
  obtain ⟨scanNat, scanReal⟩ := expanderFreshBanks_of_childFrame j.val scanFrame
    (by rwa [dispatchBits]) (by rw [dk]; omega) (by omega) dispatchedNat dispatchedReal
  rw [show committedState.nr 56 = dispatched.nr 56 from regs 56 (by decide),
    show committedState.nr 2 = dispatched.nr 2 from regs 2 (by decide)]
  constructor
  · funext i
    unfold contextBankView
    rw [nat _ (by
      unfold contextAddress
      have pos : 0 < 2^dispatched.nr 2 := by positivity
      exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))]
    exact congrFun (by rwa [← scanFrame.control 56 (by decide), ← scanFrame.control 2 (by decide)] :
      contextBankView (x.run tapes scanned).1.machine.nm (dispatched.nr 56) (dispatched.nr 2) j.val = fun _ => 0) i
  · simpa only [real, scanFrame.control 56 (by decide), scanFrame.control 2 (by decide)] using scanReal

/-- Apply the scan, commit and setup proofs to the retiring private
checkpoint, then initialize the replacement and transfer its budget. -/
theorem expanderLoop_restartChecked {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork id mounted dispatchTicks : ℕ}
    {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (clean : x.clean tapes) (eta : 0 < x.eta)
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (runState : ExpanderRunInvariant rates tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1 (x.run tapes (q.callbackTick+dispatchTicks)).1
      dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (tapeAtDispatch : (x.run tapes (q.callbackTick+dispatchTicks)).2 = (x.run tapes q.callbackTick).2)
    (dispatch : dispatchTicks ≤ 10) (retired : q.retires (x.run tapes q.callbackTick).1) :
    ∃ finish next, q.callbackTick+dispatchTicks ≤ finish ∧
      (x.run tapes finish).1.G = (x.run tapes (tick+1)).1.G ∧
      ExpanderLoopReady x tapes finish firstWork next ∧ ExpanderRunInvariant rates tapes finish firstWork next := by
  let cutoff := q.callbackTick+dispatchTicks
  let birth := (q.child tapes).G
  let old := runState.state
  have nonclip : budgetSamplingRate x.childStrength q.birth.length x.eta (initialMaxDegree x.n q.birth) ≠ 1 := by
    intro clipped
    have branch := expanderLoop_clippedAtCallback retired.1 (a.birth.symm ▸ ready.birthValid)
      (a.birth.symm ▸ ready.birthUnit) eta clipped a.childDone a.childLive a.childYield
    exact branch.2 (a.saved ▸ retired.2.1)
  have dense : x.n < q.birth.length := by
    rw [a.birth]
    have mode := a.mode.symm ▸ retired.1
    rwa [old.selected, decide_eq_true_eq] at mode
  obtain ⟨valid, inputPromise, cap, half, balance⟩ :=
    expanderLoop_replacementInput ready deletion a retired
  have oldHalf : 2*birth.length < p.birth.length := by simpa only [a.birth] using half
  have labelPos : 0 < x.n := by
    have nonempty : 0 < p.birth.length := by omega
    exact Nat.zero_lt_of_lt ((ready.birthValid.2 p.birth[0] (List.getElem_mem nonempty)).1)
  have bigBirth : 2 ≤ p.birth.length := by rw [← a.birth]; omega
  obtain ⟨slotNumber, newPotential⟩ :=
    expanderLoop_nextSlot bigBirth oldHalf old.slotAtMost ready.activeSlot
  let slot : Fin (x.slots+1) := ⟨p.slot.val+1, by
    change p.slot.val+1 < max 2 x.m+1
    omega⟩
  obtain ⟨scanTicks, commitTicks, scanTime, commitTime, pc, opened, live, graph, outputs, work,
    arrays, controls, nat, real, scanFrame, history⟩ :=
    expanderLoop_retiredExport ready deletion a d tapeAtDispatch retired clean dense nonclip
  let scanned := cutoff+scanTicks
  let committed := scanned+commitTicks
  have childGraph : birth = (x.run tapes (tick+1)).1.G := a.childGraph
  have installedArrays : ChildInputArrays (x.run tapes committed).1.machine x.n birth.length x.eta birth ([], []) := by
    exact arrays
  have layout := expanderLoop_committedLayout ready old a d retired pc opened live installedArrays controls real scanFrame
  have choose : (x.run tapes committed).1.machine.nr 1 + 1 = slot.val := by
    rw [controls 1 (by decide), d.registers 1 (by decide) (by decide) (by decide),
      expanderLoop_activatedRegister ready a, a.slot]
  have later : q.slot.val < slot.val := by rw [a.slot]; dsimp [slot]; omega
  have banks (j : Fin (x.slots+1)) (high : q.slot.val < j.val) :=
    expanderLoop_futureAtCommit ready old deletion a d high controls nat real scanFrame
  have bankN := (banks slot later).1
  have bankR := (banks slot later).2
  rw [← choose] at bankN bankR
  have rotated := expanderLoop_rotatedBank layout bankN bankR
  have rotSupport :
      RegistersSupported expanderRestartRegisters
        (activeChildState ((x.step^[5*(3*birth.length+1)+13]) (x.run tapes committed)).1.machine 0) := by
    have oldSupport := expanderLoop_supportedView a.childDone a.childLive a.childYield a.view
    have preScan : RegistersSupported expanderRestartRegisters
        (activeChildState (x.run tapes cutoff).1.machine 0) := by
      dsimp only [cutoff]
      rw [d.view]
      exact oldSupport
    have scanPC : (x.run tapes cutoff).1.machine.pc = x.addresses.restartScan := d.scan retired
    have cut : x.addresses.sampledChild ≤ (x.run tapes cutoff).1.machine.pc := by
      rw [scanPC]
      unfold ExpanderLoopInput.addresses expanderCoordinatorAddresses expanderCoordinatorAssembly
      simp only [schedulerChildEntry]
      omega
    have base : x.addresses.sampledChild ≤ (x.run tapes committed).1.machine.pc :=
      (expanderLoop_slotForward x tapes (show cutoff ≤ committed by dsimp only [committed, scanned]; omega) cut).1
    have headerSupport := expanderLoop_supportedAcross cutoff (scanTicks+commitTicks) cut preScan
    have rotatedSupport := expanderLoop_supportedAcross committed (5*(3*birth.length+1)+13) base
      (by simpa only [committed, scanned, Nat.add_assoc] using headerSupport)
    rwa [x.run_add] at rotatedSupport
  let setupTicks := (5*(3*birth.length+1)+13) + expanderRestartRegisters.length*(4*x.bits+11) +
      (2*(4*x.bits+6)+10) + 10
  let start := committed+setupTicks
  obtain ⟨setupTape, installed, setupRange⟩ := expanderLoop_installLayout layout ⟨rotSupport, rotated⟩
  have slotReg : (x.run tapes start).1.machine.nr 1 = slot.val := installed.slot.trans choose
  have earlier : (x.run tapes committed).1.machine.nr 1 < slot.val := by omega
  have beforeAbsence := expanderLoop_slotAbsent (tapes := tapes) (hi := committed) (j := slot) earlier
  have unobserved : ∀ i < start, (x.run tapes i).1.machine.pc = x.addresses.sampledChild →
      schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot := by
    intro i hi h
    by_cases early : i ≤ committed
    · exact beforeAbsence i early (h ▸ le_rfl)
    · have eq : i = committed+(i-committed) := by omega
      rw [eq] at h
      change i < committed + setupTicks at hi
      have short : i - committed < setupTicks := by omega
      exact (setupRange (i - committed) short h).elim
  have dispatchDraws := congrArg (fun s : InteractionState => s.history.2.2.length) d.state
  have quiet : (x.run tapes start).1.history.2.2.length = (x.run tapes q.callbackTick).1.history.2.2.length :=
    (congrArg (fun h : History => h.2.2.length) installed.history).trans (history.trans dispatchDraws)
  have earlierCallback : q.callbackTick ≤ committed := by dsimp [committed, scanned, cutoff]; omega
  have earlierStart : q.callbackTick ≤ start := earlierCallback.trans (Nat.le_add_right _ _)
  have earlierReply : tick+1 ≤ committed := a.earlier.trans (a.activation.trans earlierCallback)
  have unchanged := expanderLoop_noDrawInterval earlierStart quiet
  have ne : slot ≠ p.slot := fun equal => by
    have eq := congrArg Fin.val equal
    dsimp [slot] at eq
    omega
  have freshTape : (x.run tapes start).2 slot = tapes slot := by
    rw [unchanged, a.remaining, Function.update_of_ne ne]
    exact (old.unused slot (by dsimp [slot]; omega)).tape
  have reads (j : Fin (x.slots+1)) (hj : (x.run tapes committed).1.machine.nr 1 < j.val) :
      (q.trace tapes start).2 j = 0 := by
    have absent := expanderLoop_slotAbsent (tapes := tapes) (hi := committed) hj
    have count := expanderLoop_otherRead q tapes 0 start j (Nat.zero_le _) (by
      intro i _ hi draw
      by_cases early : i ≤ committed
      · exact absent i early (expanderLoop_afterBootAtDraw x _ draw)
      · exact (expanderLoop_noDrawAt quiet i (earlierCallback.trans (Nat.lt_of_not_ge early).le) hi draw).elim)
    exact count.trans rfl
  have pubs (j : Fin (x.slots+1)) (hj : (x.run tapes committed).1.machine.nr 1 < j.val) :
      (q.trace tapes start).1.2 j = 0 := by
    have absent := expanderLoop_slotAbsent (tapes := tapes) (hi := committed) hj
    have output := installed.publishedPrefix.trans outputs
    have count := expanderLoop_otherPublications q tapes 0 start j (Nat.zero_le _) (by
      intro i _ hi atPub
      by_cases early : i ≤ committed
      · exact absent i early (atPub ▸ expanderLoop_afterBootAtPublic x)
      · exact (x.noPublicBefore tapes (tick+1) start output installed.openState installed.live i (by omega) hi atPub).elim)
    exact count.trans rfl
  obtain ⟨new, entry⟩ := expanderLoop_freshOfInstall earlierReply rfl layout installed unobserved choose
    (by dsimp [slot]; omega) (graph.trans childGraph.symm) outputs valid inputPromise.1 cap freshTape (reads slot earlier)
    (pubs slot earlier)
  have entry' : ExpanderReplacementEntry x tapes (tick+1) (x.run tapes (tick+1)).1.G start new := childGraph ▸ entry
  have nGraph : new.birth = birth := entry.graph
  have controlAtInstall : ((x.run tapes cutoff).1.machine.nr 2) = x.bits :=
    (d.registers 2 (by decide) (by decide) (by decide)).trans
      ((a.runFrame.control 2 (by decide)).trans ((a.registers 2 (by decide)).trans ready.bits))
  have admin : ((x.run tapes start).1.work : ℝ) - (x.run tapes cutoff).1.work ≤
      rates.restart * ((p.birth.length-new.birth.length : ℕ) : ℝ) := by
    have spent : (x.run tapes start).1.work =
        (x.run tapes cutoff).1.work + (scanTicks + commitTicks + setupTicks) := by
      have atCommit : (x.run tapes committed).1.work =
          (x.run tapes cutoff).1.work + scanTicks + commitTicks := work
      have atStart : (x.run tapes start).1.work = (x.run tapes committed).1.work + setupTicks :=
        installed.work
      simp only [atStart, atCommit, Nat.add_assoc]
    rw [spent, Nat.cast_add, add_sub_cancel_left, nGraph]
    rw [controlAtInstall, a.birth] at scanTime
    rw [controlAtInstall] at commitTime
    change commitTicks = 21 * birth.length + 8 * x.bits + 48 at commitTime
    have steps : scanTicks + commitTicks + setupTicks ≤
        ((29 * p.birth.length + 15) * (4 * x.bits + 18) + 2) +
          (21 * birth.length + 8 * x.bits + 48) +
          (5 * (3 * birth.length + 1) + 13) +
          expanderRestartRegisters.length * (4 * x.bits + 11) +
          (2 * (4 * x.bits + 6) + 10) + 10 := by
      dsimp only [setupTicks]
      omega
    exact ((Nat.cast_le (α := ℝ)).mpr steps).trans (rates.scan p.birth.length birth.length (by omega) oldHalf)
  obtain ⟨life⟩ := runState.resources
  obtain ⟨finish, next, laterFinish, hGraph, ready', inv'⟩ :=
    expanderLoop_restartAccounting ready old life deletion a d dispatch retired entry' admin clean (by
      intro finish next time nextReady passage
      have qNum : (x.run tapes finish).1.machine.nr 1 = slot.val := by
        rw [passage.control 1 (by decide), slotReg]
      have newNum : next.slot = slot := Fin.ext (nextReady.slot.symm.trans qNum)
      have node : next.birth = birth := passage.birth.trans nGraph
      have liveGraph : (x.run tapes finish).1.G = birth := passage.graph.trans nGraph
      have baseN : ((x.run tapes start).1.machine.nr 56) = ((x.run tapes tick).1.machine.nr 56) :=
        (installed.controls 56 (by decide)).trans ((controls 56 (by decide)).trans
          ((d.registers 56 (by decide) (by decide) (by decide)).trans
            ((a.runFrame.control 56 (by decide)).trans (a.registers 56 (by decide)))))
      have baseA : (x.run tapes start).1.machine.nr 57 = (x.run tapes committed).1.machine.nr 57 :=
        installed.controls 57 (by decide)
      have coefficientAddress : (x.run tapes start).1.machine.nr 57 = 3*x.m+1 := by
        rw [baseA, controls 57 (by decide), d.registers 57 (by decide) (by decide) (by decide),
          a.runFrame.control 57 (by decide), a.registers 57 (by decide), old.location]
      have addressLow : (x.run tapes start).1.machine.nr 57 < ((x.run tapes start).1.machine.nr 56) := by
        rw [coefficientAddress, baseN, old.floor]
        omega
      have addressHigh : 3*new.birth.length < (x.run tapes start).1.machine.nr 57 := by
        rw [nGraph, baseA]
        exact layout.metaRegion
      have stillCoeff : (x.run tapes start).1.machine.rm ((x.run tapes start).1.machine.nr 57) =
          ((10000*x.childStrength : ℕ) : ℝ) := by
        rw [baseA]
        exact ((installed.memory _ layout.metaRegion layout.metaBelowFloor).2).trans layout.coefficient
      refine ⟨by rw [passage.sampled, node]; exact entry.choice,
        node.symm ▸ ((childGraph ▸ expanderLoop_deletionSublist deletion).trans (old.retained.trans old.written)),
        ?_, ?_, ?_, (passage.control 57 (by decide)).trans coefficientAddress,
        (passage.control 56 (by decide)).trans (baseN.trans old.floor), ?_, ?_,
        expanderLoop_supportedView nextReady.childOpen nextReady.childLive nextReady.childYield nextReady.virtual⟩
      · intro _ _
        rw [passage.control 60 (by decide), installed.controls 60 (by decide), layout.count, liveGraph]
      · rw [liveGraph, node]
      · rw [newNum, node]
        exact newPotential
      · rw [passage.control 57 (by decide)]
        exact ((passage.memory _ addressHigh addressLow).2).trans stillCoeff
      · intro j high
        have slotLT : slot.val < j.val := by simpa only [newNum] using high
        have oldLT : q.slot.val < j.val := later.trans slotLT
        have atCommitLT : (x.run tapes committed).1.machine.nr 1 < j.val := by omega
        obtain ⟨n, r⟩ := banks j oldLT
        obtain ⟨newNat, newReal⟩ := installed.future j (by rw [slotReg]; exact slotLT) n r
        have ne : j ≠ p.slot := fun eq => by
          have equal := congrArg Fin.val eq
          rw [a.slot] at oldLT
          omega
        have spare : ExpanderUnusedSlot new tapes start j := by
          have absent := expanderLoop_slotAbsent (tapes := tapes) (hi := start) (j := j) (by rw [slotReg]; exact slotLT)
          refine ⟨fun i hi entry => absent i hi.le (entry ▸ le_rfl), pubs j atCommitLT, reads j atCommitLT, ?_, newNat, newReal⟩
          rw [unchanged, a.remaining, Function.update_of_ne ne]
          exact (old.unused j (by rwa [a.slot] at oldLT)).tape
        have newSlot : new.slot = slot := passage.slot.symm.trans newNum
        have afterBoot : x.addresses.sampledChild ≤ (x.run tapes start).1.machine.pc := by
          rw [installed.entry]
          split
          · exact expanderLoop_afterBootAtExact x
          · exact le_rfl
        exact expanderLoop_unusedAfterFresh passage time
          (by rw [newSlot]; exact slotLT) spare
          (fun i lo hi _ => by rw [newSlot]; exact expanderLoop_slotBetween afterBoot slotReg qNum i lo hi.le)
          nextReady.openState nextReady.live)
  have reach : cutoff ≤ start :=
    (Nat.le_add_right cutoff scanTicks).trans
      ((Nat.le_add_right scanned commitTicks).trans (Nat.le_add_right committed setupTicks))
  exact ⟨finish, next, reach.trans laterFinish, hGraph, ready', inv'⟩

end AdaptiveRefresh.Main.Reduction

theorem solution : type_of% @AdaptiveRefresh.Main.Reduction.expanderLoop_restartChecked :=
  @AdaptiveRefresh.Main.Reduction.expanderLoop_restartChecked
