-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.phased_additive_expander_execution
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T00:01:33.755564+00:00
-- url     : https://prove2.me/submissions/647b675b-aae2-4434-ac53-8711673f8554

import Definitions.hex_1b.hex_c6.Def_AdaptiveRefresh_Main_ExpanderCoordinatorInterface
import Theorems.hex_a6.hex_90.Thm_AdaptiveRefresh_Main_amplified_refresh_event
import Theorems.hex_7e.hex_d1.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_execution
import Theorems.hex_ca.hex_54.Thm_AdaptiveRefresh_Main_Reduction_expanderCoordinatorPathwise_checkedLoop
import Theorems.hex_2d.hex_ea.Thm_AdaptiveRefresh_Main_Reduction_expanderSampled_restart_transfer

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Coordinatewise Borel dependence suffices for the countable RAM banks. -/
structure MeasurableRAM {α : Type*} [MeasurableSpace α] (q : α → ArithmeticState) : Prop where
  pc : Measurable fun x => (q x).pc
  halted : Measurable fun x => (q x).halted
  nr : ∀ i, Measurable fun x => (q x).nr i
  rr : ∀ i, Measurable fun x => (q x).rr i
  nm : ∀ i, Measurable fun x => (q x).nm i
  rm : ∀ i, Measurable fun x => (q x).rm i

theorem measurable_ramLookup {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (bank : α → ℕ → β) (address : α → ℕ) (hb : ∀ i, Measurable (fun x => bank x i))
    (ha : Measurable address) : Measurable fun x => bank x (address x) := by
  have hj : Measurable (fun z : ℕ × α => bank z.2 z.1) := measurable_from_prod_countable_right hb
  exact hj.comp (ha.prodMk measurable_id)

theorem measurable_ramStore {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (bank : α → ℕ → β) (address : α → ℕ) (value : α → β) (hb : ∀ i, Measurable (fun x => bank x i))
    (ha : Measurable address) (hv : Measurable value) (i : ℕ) :
    Measurable fun x => Function.update (bank x) (address x) (value x) i := by
  simp only [Function.update_apply]
  exact hv.ite (measurableSet_eq_fun measurable_const ha) (hb i)

theorem measurableRAM_ite {α : Type*} [MeasurableSpace α]
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x})
    (q r : α → ArithmeticState) (hq : MeasurableRAM q) (hr : MeasurableRAM r) :
    MeasurableRAM fun x => if p x then q x else r x := by
  constructor
  · simpa only [apply_ite ArithmeticState.pc] using hq.pc.ite hp hr.pc
  · simpa only [apply_ite ArithmeticState.halted] using hq.halted.ite hp hr.halted
  · intro i
    simpa only [apply_ite (fun s : ArithmeticState => s.nr i)] using (hq.nr i).ite hp (hr.nr i)
  · intro i
    simpa only [apply_ite (fun s : ArithmeticState => s.rr i)] using (hq.rr i).ite hp (hr.rr i)
  · intro i
    simpa only [apply_ite (fun s : ArithmeticState => s.nm i)] using (hq.nm i).ite hp (hr.nm i)
  · intro i
    simpa only [apply_ite (fun s : ArithmeticState => s.rm i)] using (hq.rm i).ite hp (hr.rm i)

theorem measurableRAM_select {α : Type*} [MeasurableSpace α] (f : ℕ → α → ArithmeticState)
    (index : α → ℕ) (hf : ∀ i, MeasurableRAM (f i)) (hi : Measurable index) :
    MeasurableRAM fun x => f (index x) x := by
  constructor
  · exact measurable_ramLookup _ index (fun i => (hf i).pc) hi
  · exact measurable_ramLookup _ index (fun i => (hf i).halted) hi
  · intro j; exact measurable_ramLookup _ index (fun i => (hf i).nr j) hi
  · intro j; exact measurable_ramLookup _ index (fun i => (hf i).rr j) hi
  · intro j; exact measurable_ramLookup _ index (fun i => (hf i).nm j) hi
  · intro j; exact measurable_ramLookup _ index (fun i => (hf i).rm j) hi

theorem measurableRAM_setPC {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
    (hq : MeasurableRAM q) (v : α → ℕ) (hv : Measurable v) :
    MeasurableRAM fun x => {q x with pc := v x} :=
  ⟨hv,hq.halted,hq.nr,hq.rr,hq.nm,hq.rm⟩

theorem measurableRAM_setNat {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
    (hq : MeasurableRAM q) (d : ℕ) (v : α → ℕ) (hv : Measurable v) :
    MeasurableRAM fun x => {q x with nr := Function.update (q x).nr d (v x)} :=
  ⟨hq.pc,hq.halted,measurable_ramStore _ _ _ hq.nr measurable_const hv,hq.rr,hq.nm,hq.rm⟩

theorem measurableRAM_setReal {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
    (hq : MeasurableRAM q) (d : ℕ) (v : α → ℝ) (hv : Measurable v) :
    MeasurableRAM fun x => {q x with rr := Function.update (q x).rr d (v x)} :=
  ⟨hq.pc,hq.halted,hq.nr,measurable_ramStore _ _ _ hq.rr measurable_const hv,hq.nm,hq.rm⟩

theorem measurableRAM_arithmeticStep {α : Type*} [MeasurableSpace α] (p : List ArithmeticInstruction)
    (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    MeasurableRAM fun x => arithmeticStep p (q x) := by
  classical
  let stepAt := fun (k : ℕ) (x : α) => arithmeticStep p {(q x) with pc := k}
  have fixed (k : ℕ) : MeasurableRAM (stepAt k) := by
    have initial := measurableRAM_setPC hq (fun _ => k) measurable_const
    have next := measurableRAM_setPC hq (fun _ => k+1) measurable_const
    unfold stepAt arithmeticStep
    apply measurableRAM_ite (measurableSet_eq_fun hq.halted measurable_const) _ _ initial
    dsimp only
    cases he : p[k]? with
    | none => exact ⟨measurable_const,measurable_const,hq.nr,hq.rr,hq.nm,hq.rm⟩
    | some op =>
      cases op with
      | natConst => exact measurableRAM_setNat next _ _ measurable_const
      | natAdd d a b => exact measurableRAM_setNat next _ _ ((hq.nr a).add (hq.nr b))
      | natSub d a b => exact measurableRAM_setNat next _ _ ((hq.nr a).sub (hq.nr b))
      | realConst => exact measurableRAM_setReal next _ _ measurable_const
      | realAdd d a b => exact measurableRAM_setReal next _ _ ((hq.rr a).add (hq.rr b))
      | realSub d a b => exact measurableRAM_setReal next _ _ ((hq.rr a).sub (hq.rr b))
      | realMul d a b => exact measurableRAM_setReal next _ _ ((hq.rr a).mul (hq.rr b))
      | realDiv d a b => exact measurableRAM_setReal next _ _ ((hq.rr a).div (hq.rr b))
      | natLoad d a => exact measurableRAM_setNat next _ _ (measurable_ramLookup _ _ hq.nm (hq.nr a))
      | realLoad d a => exact measurableRAM_setReal next _ _ (measurable_ramLookup _ _ hq.rm (hq.nr a))
      | natStore a b => exact ⟨measurable_const,hq.halted,hq.nr,hq.rr,
          measurable_ramStore _ _ _ hq.nm (hq.nr a) (hq.nr b),hq.rm⟩
      | realStore a b => exact ⟨measurable_const,hq.halted,hq.nr,hq.rr,hq.nm,
          measurable_ramStore _ _ _ hq.rm (hq.nr a) (hq.rr b)⟩
      | natBranch a b y n => exact measurableRAM_setPC hq _ (measurable_const.ite
          (measurableSet_le (hq.nr a) (hq.nr b)) measurable_const)
      | realBranch a b y n => exact measurableRAM_setPC hq _ (measurable_const.ite
          (measurableSet_le (hq.rr a) (hq.rr b)) measurable_const)
      | jump => exact measurableRAM_setPC hq _ measurable_const
      | halt => exact ⟨measurable_const,measurable_const,hq.nr,hq.rr,hq.nm,hq.rm⟩
  exact measurableRAM_select stepAt _ fixed hq.pc

private instance : BorelSpace (List ℝ) := ⟨rfl⟩

private instance : BorelSpace (List ℕ) := ⟨rfl⟩

theorem continuous_vecList (β : Type*) [TopologicalSpace β] (n : ℕ) :
    Continuous (fun f : Fin n → β => List.ofFn f) := by
  induction n with
  | zero => simpa [List.ofFn_zero] using
      (continuous_const : Continuous (fun _ : Fin 0 → β => ([] : List β)))
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact List.continuous_cons.comp ((continuous_apply (0 : Fin (n+1))).prodMk
      (ih.comp (continuous_pi fun j => continuous_apply j.succ)))

theorem measurable_rangeMap {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [MeasurableSpace (List β)] [BorelSpace (List β)]
    (len : α → ℕ) (v : α → ℕ → β) (hl : Measurable len)
    (hv : ∀ i, Measurable (fun x => v x i)) :
    Measurable fun x => (List.range (len x)).map (v x) := by
  apply measurable_ramLookup (fun x k => (List.range k).map (v x)) len _ hl
  intro k
  have hf : Measurable (fun (x : α) (i : Fin k) => v x i.val) :=
    measurable_pi_iff.mpr fun i => hv i.val
  have he (x : α) : (List.range k).map (v x) = List.ofFn (fun i : Fin k => v x i.val) := by
    apply List.ext_getElem <;> simp
  simpa only [he, Function.comp_def] using (continuous_vecList β k).measurable.comp hf

/-- Read out the measurable real weight vector from a machine with a
variable output length. -/
theorem measurable_readOutputWeights {α : Type*} [MeasurableSpace α]
    (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    Measurable (fun x => (readOutput (q x)).map Edge.weight) := by
  simpa only [readOutput, List.map_map, Function.comp_def] using
    measurable_rangeMap (fun x => (q x).nm 0) (fun x i => (q x).rm i) (hq.nm 0) hq.rm

/-- Encode the three natural fields in the same order as the yield transcript. -/
theorem measurable_readOutputFields {α : Type*} [MeasurableSpace α]
    (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    Measurable (fun x => (readOutput (q x)).flatMap (fun e => [e.id,e.u,e.v])) := by
  let fields := fun (x : α) (i : ℕ) =>
    ((q x).nm (3*i+1), (q x).nm (3*i+2), (q x).nm (3*i+3))
  letI : MeasurableSpace (List (ℕ × ℕ × ℕ)) := borel _
  haveI : BorelSpace (List (ℕ × ℕ × ℕ)) := ⟨rfl⟩
  have hm := measurable_rangeMap (fun x => (q x).nm 0) fields (hq.nm 0)
    (fun i => (hq.nm _).prodMk ((hq.nm _).prodMk (hq.nm _)))
  let flatten := fun (l : List (ℕ × ℕ × ℕ)) => l.flatMap (fun t => [t.1,t.2.1,t.2.2])
  have hc : Continuous flatten := continuous_of_discreteTopology
  simpa [flatten, Function.comp_def, readOutput, fields, List.flatMap_map] using hc.measurable.comp hm

theorem continuous_listRead {β : Type*} [TopologicalSpace β] (fallback : β) (i : ℕ) :
    Continuous (fun l : List β => l[i]?.getD fallback) := by
  induction i with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact tendsto_fst
  | succ i ih =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact Tendsto.comp (ih.continuousAt (x := l)) tendsto_snd

theorem measurable_realListLength : Measurable (List.length : List ℝ → ℕ) :=
  (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable

theorem measurable_realListRead {α : Type*} [MeasurableSpace α]
    (values : α → List ℝ) (address : α → ℕ) (hv : Measurable values) (ha : Measurable address) :
    Measurable fun x => (values x)[address x]?.getD 0 :=
  measurable_ramLookup _ address (fun i => (continuous_listRead 0 i).measurable.comp hv) ha

theorem measurable_listAppend {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [MeasurableSpace (List β)] [BorelSpace (List β)] (fallback : β)
    (xs ys : α → List β) (hxs : Measurable xs) (hys : Measurable ys) :
    Measurable (fun x => xs x ++ ys x) := by
  have hlen : Measurable (List.length : List β → ℕ) :=
    (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable
  have hl := hlen.comp hxs
  have hr := hlen.comp hys
  let read := fun (x : α) (i : ℕ) =>
    if i < (xs x).length then (xs x)[i]?.getD fallback else (ys x)[i-(xs x).length]?.getD fallback
  have hread (i : ℕ) : Measurable fun x => read x i :=
    ((continuous_listRead fallback i).measurable.comp hxs).ite
      (measurableSet_lt measurable_const hl)
      (measurable_ramLookup (fun x j => (ys x)[j]?.getD fallback) _
        (fun j => (continuous_listRead fallback j).measurable.comp hys) (measurable_const.sub hl))
  have hmap := measurable_rangeMap (fun x => (xs x).length+(ys x).length) read (hl.add hr) hread
  have hEq (x : α) : (List.range ((xs x).length+(ys x).length)).map (read x) = xs x ++ ys x := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < (xs x).length+(ys x).length
    · by_cases hleft : i < (xs x).length
      · simp [hi, read, hleft]
      · have hright : i-(xs x).length < (ys x).length := by omega
        rw [List.getElem?_append_right (Nat.le_of_not_gt hleft)]
        simp [hi, read, hleft, hright]
    · have hnone : (xs x ++ ys x)[i]? = none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
      simp [List.getElem?_range, hi, hnone]
  simpa only [hEq] using hmap

theorem measurable_realListAppend {α : Type*} [MeasurableSpace α] (xs ys : α → List ℝ)
    (hxs : Measurable xs) (hys : Measurable ys) : Measurable (fun x => xs x ++ ys x) :=
  measurable_listAppend 0 xs ys hxs hys

theorem measurable_yieldHistory {α : Type*} [MeasurableSpace α] (s : α → InteractionState)
    (hq : MeasurableRAM fun x => (s x).machine)
    (hw : Measurable fun x => (s x).work) (hh : Measurable fun x => (s x).history) :
    Measurable (fun x =>
      let q := s x
      let H := readOutput q.machine
      (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
        q.history.2.1 ++ H.map Edge.weight, q.history.2.2)) := by
  have hlen : Measurable (fun x => (readOutput (s x).machine).length) := by
    simpa only [readOutput, List.length_map, List.length_range] using hq.nm 0
  have hheader : Measurable (fun x => [(s x).work+1,(readOutput (s x).machine).length]) := by
    have h : Measurable (fun p : ℕ × ℕ => [p.1,p.2]) :=
      (continuous_of_discreteTopology : Continuous (fun p : ℕ × ℕ => [p.1,p.2])).measurable
    exact h.comp ((hw.add_const 1).prodMk hlen)
  have hnappend : Measurable (fun p : List ℕ × List ℕ => p.1 ++ p.2) :=
    (continuous_of_discreteTopology : Continuous (fun p : List ℕ × List ℕ => p.1 ++ p.2)).measurable
  have hnat := hnappend.comp ((hnappend.comp ((measurable_fst.comp hh).prodMk hheader)).prodMk
    (measurable_readOutputFields _ hq))
  have hreal := measurable_realListAppend _ _ (measurable_fst.comp (measurable_snd.comp hh))
    (measurable_readOutputWeights _ hq)
  exact hnat.prodMk (hreal.prodMk (measurable_snd.comp (measurable_snd.comp hh)))

def edgeCoordinates (e : Edge) : ℕ × ℕ × ℕ × ℝ := (e.id,e.u,e.v,e.weight)

instance : TopologicalSpace Edge := TopologicalSpace.induced edgeCoordinates inferInstance

noncomputable instance : MeasurableSpace Edge := borel Edge

instance : BorelSpace Edge := ⟨rfl⟩

noncomputable instance : MeasurableSpace Graph := borel Graph

instance : BorelSpace Graph := ⟨rfl⟩

theorem continuous_edgeCoordinates : Continuous edgeCoordinates := continuous_induced_dom

instance : SecondCountableTopology Edge :=
  (show Topology.IsInducing edgeCoordinates from ⟨rfl⟩).secondCountableTopology

theorem measurable_edgeFields : Measurable edgeCoordinates := continuous_edgeCoordinates.measurable

theorem measurable_edgeId : Measurable Edge.id := measurable_fst.comp measurable_edgeFields

theorem measurable_edgeU : Measurable Edge.u :=
  measurable_fst.comp (measurable_snd.comp measurable_edgeFields)

theorem measurable_edgeV : Measurable Edge.v :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_edgeFields))

theorem measurable_edgeWeight : Measurable Edge.weight :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_edgeFields))

theorem measurable_edgeMake : Measurable (fun x : ℕ × ℕ × ℕ × ℝ => (⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ : Edge)) := by
  apply Continuous.measurable
  refine continuous_induced_rng.mpr ?_
  exact (continuous_id : Continuous (fun x : ℕ × ℕ × ℕ × ℝ => x))

theorem measurable_graphLength : Measurable (List.length : Graph → ℕ) :=
  (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable

theorem measurable_graphRead (i : ℕ) : Measurable (fun G : Graph => G[i]?.getD ⟨0,0,0,0⟩) :=
  (continuous_listRead _ i).measurable

/-- A condition imposed on every edge is Borel when the corresponding
condition on an edge record is Borel. -/
theorem measurableSet_allGraphEdges (pred : Edge → Prop) (hp : MeasurableSet {e | pred e}) :
    MeasurableSet {G : Graph | ∀ e ∈ G, pred e} := by
  have heq : {G : Graph | ∀ e ∈ G, pred e} =
      ⋂ i : ℕ, {G : Graph | i < G.length → pred (G[i]?.getD ⟨0,0,0,0⟩)} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h i hi
      simpa [List.getElem?_eq_getElem hi] using h G[i] (List.getElem_mem hi)
    · intro h e he
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
      have hi' : i < G.length := by
        by_contra! hh
        simp [List.getElem?_eq_none hh] at hi
      simpa only [hi,Option.getD_some] using h i hi'
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  have hm : MeasurableSet {G : Graph | i < G.length} :=
    measurableSet_lt measurable_const measurable_graphLength
  have hpre : MeasurableSet {G : Graph | pred (G[i]?.getD ⟨0,0,0,0⟩)} :=
    (measurable_graphRead i) hp
  convert hm.compl.union hpre using 1
  ext G
  simp [imp_iff_not_or]

theorem measurable_graphIds : Measurable (fun G : Graph => G.map Edge.id) := by
  let value := fun (G : Graph) (j : ℕ) => (G[j]?.getD (⟨0,0,0,0⟩ : Edge)).id
  have hmap := measurable_rangeMap List.length value measurable_graphLength
    (fun j => measurable_edgeId.comp (measurable_graphRead j))
  have hEq (G : Graph) : (List.range G.length).map (value G) = G.map Edge.id := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < G.length
    · simp [hj, value, List.getElem?_eq_getElem hj]
    · simp [hj, List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  simpa only [hEq] using hmap

theorem measurableSet_ValidGraph (n : ℕ) : MeasurableSet {G : Graph | ValidGraph n G} := by
  have hId : MeasurableSet {G : Graph | (G.map Edge.id).Nodup} :=
    measurable_graphIds (MeasurableSet.of_discrete : MeasurableSet {ids : List ℕ | ids.Nodup})
  have hEdge : MeasurableSet {e : Edge | e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ 0 < e.weight} := by
    exact (measurableSet_lt measurable_edgeU measurable_const).inter
      ((measurableSet_lt measurable_edgeV measurable_const).inter
        ((measurableSet_eq_fun measurable_edgeU measurable_edgeV).compl.inter
          (measurableSet_lt measurable_const measurable_edgeWeight)))
  exact hId.inter (measurableSet_allGraphEdges _ hEdge)

theorem measurableSet_WeightBound (b n : ℕ) : MeasurableSet {G : Graph | WeightBound b n G} :=
  measurableSet_allGraphEdges _ (measurableSet_le measurable_edgeWeight measurable_const)

theorem measurable_graphSingleton : Measurable (fun e : Edge => ([e] : Graph)) := by
  exact (List.continuous_cons.comp (continuous_id.prodMk continuous_const)).measurable

theorem measurable_graphAppend {α : Type*} [MeasurableSpace α] (xs ys : α → Graph)
    (hxs : Measurable xs) (hys : Measurable ys) : Measurable (fun x => xs x ++ ys x) :=
  measurable_listAppend ⟨0,0,0,0⟩ xs ys hxs hys

theorem measurable_graphFilterPrefix (id k : ℕ) :
    Measurable (fun G : Graph => (G.take k).filter (fun e => e.id ≠ id)) := by
  induction k with
  | zero => simpa using (measurable_const : Measurable (fun _ : Graph => ([] : Graph)))
  | succ k ih =>
    let e := fun G : Graph => G[k]?.getD (⟨0,0,0,0⟩ : Edge)
    let append := fun G : Graph => if (e G).id ≠ id then [e G] else []
    let copy := fun G : Graph => (G.take k).filter (fun f => f.id ≠ id)
    have he : Measurable e := measurable_graphRead k
    have hkeep : MeasurableSet {G : Graph | (e G).id ≠ id} :=
      (measurableSet_eq_fun (measurable_edgeId.comp he) measurable_const).compl
    have ha : Measurable append :=
      (measurable_graphSingleton.comp he).ite hkeep measurable_const
    have hinside : MeasurableSet {G : Graph | k < G.length} :=
      measurableSet_lt measurable_const measurable_graphLength
    have hmeas : Measurable (fun G => if k < G.length then copy G ++ append G else copy G) :=
      (measurable_graphAppend copy append ih ha).ite hinside ih
    have hEq (G : Graph) :
        (G.take (k+1)).filter (fun f => f.id ≠ id) =
          if k < G.length then copy G ++ append G else copy G := by
      by_cases hk : k < G.length
      · rw [if_pos hk, List.take_succ_eq_append_getElem hk, List.filter_append]
        by_cases hf : G[k].id = id <;> simp [copy,append,e,List.getElem?_eq_getElem hk,hf]
      · rw [if_neg hk]
        have hle : G.length ≤ k := Nat.le_of_not_gt hk
        simp [copy, List.take_of_length_le hle, List.take_of_length_le (show G.length ≤ k+1 by omega)]
    simpa only [hEq] using hmeas

theorem measurable_graphFilter : Measurable (fun p : ℕ × Graph => p.2.filter (fun e => e.id ≠ p.1)) := by
  apply measurable_from_prod_countable_right
  intro id
  have hm := measurable_ramLookup (fun (G : Graph) k => (G.take k).filter (fun e => e.id ≠ id))
    List.length (fun k => measurable_graphFilterPrefix id k) measurable_graphLength
  simpa using hm

noncomputable def deliveryOutcome (n m b : ℕ) (dec : Bool) (G : Graph) (msg : EncodedUpdate) :
    Bool × Graph :=
  let r := deliver n m b dec G msg
  (r.isSome,r.getD G)

noncomputable def deliveryByFields (n m b : ℕ) (dec : Bool) (G : Graph)
    (ns : List ℕ) (rs : List ℝ) : Bool × Graph := by
  classical
  exact match ns with
  | [0,id,u,v] =>
    let H := G ++ [⟨id,u,v,rs[0]?.getD 0⟩]
    if rs.length = 1 ∧ ¬dec ∧ ValidGraph n H ∧ H.length ≤ m ∧ WeightBound b n H
    then (true,H) else (false,G)
  | [1,id] =>
    if rs.length = 0 ∧ id ∈ G.map Edge.id
    then (true,G.filter (fun e => e.id ≠ id)) else (false,G)
  | _ => (false,G)

theorem deliveryByFields_eq (n m b : ℕ) (dec : Bool) (G : Graph)
    (ns : List ℕ) (rs : List ℝ) :
    deliveryOutcome n m b dec G (ns,rs) = deliveryByFields n m b dec G ns rs := by
  classical
  unfold deliveryByFields
  split
  · rename_i id u v
    rcases rs with _ | ⟨w, rest⟩
    · simp [deliveryOutcome,deliver]
    · cases rest with
      | nil =>
        simp only [deliveryOutcome,deliver,List.length_cons,List.length_nil,zero_add,eq_self,true_and,
          List.getElem?_cons_zero,Option.getD_some]
        split <;> simp_all
      | cons z rest => simp [deliveryOutcome,deliver]
  · rename_i id
    cases rs with
    | nil =>
      have heq : id ∈ G.map Edge.id ↔ ∃ e ∈ G, e.id = id := by
        simp only [List.mem_map, and_comm]
      by_cases h : ∃ e ∈ G, e.id = id <;> simp [deliveryOutcome,deliver,heq,h]
    | cons w rest => simp [deliveryOutcome,deliver]
  · unfold deliveryOutcome deliver
    split <;> simp_all

theorem measurable_deliveryOutcome (n m b : ℕ) (dec : Bool) :
    Measurable (fun p : Graph × EncodedUpdate => deliveryOutcome n m b dec p.1 p.2) := by
  classical
  let run := fun p : List ℕ × (Graph × List ℝ) => deliveryByFields n m b dec p.2.1 p.1 p.2.2
  have hr : Measurable run := by
    apply measurable_from_prod_countable_right
    intro ns
    unfold run deliveryByFields
    dsimp only
    split
    · rename_i id u v
      let edge : Graph × List ℝ → Edge := fun p => ⟨id,u,v,p.2[0]?.getD 0⟩
      have he : Measurable edge := measurable_edgeMake.comp
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
          (measurable_realListRead Prod.snd (fun _ => 0) measurable_snd measurable_const))))
      let next := fun p : Graph × List ℝ => p.1 ++ [edge p]
      have hnext : Measurable next :=
        measurable_graphAppend _ _ measurable_fst (measurable_graphSingleton.comp he)
      have hsize : MeasurableSet {p : Graph × List ℝ | (next p).length ≤ m} :=
        measurableSet_le (measurable_graphLength.comp hnext) measurable_const
      have hshape : MeasurableSet {p : Graph × List ℝ | p.2.length = 1} :=
        measurableSet_eq_fun (measurable_realListLength.comp measurable_snd) measurable_const
      have hguard := hshape.inter ((MeasurableSet.const (p := ¬dec)).inter
        ((hnext (measurableSet_ValidGraph n)).inter (hsize.inter (hnext (measurableSet_WeightBound b n)))))
      exact (measurable_const.prodMk hnext).ite hguard (measurable_const.prodMk measurable_fst)
    · rename_i id
      have hshape : MeasurableSet {p : Graph × List ℝ | p.2.length = 0} :=
        measurableSet_eq_fun (measurable_realListLength.comp measurable_snd) measurable_const
      have hId : MeasurableSet {p : Graph × List ℝ | id ∈ p.1.map Edge.id} :=
        (measurable_graphIds.comp measurable_fst)
          (MeasurableSet.of_discrete : MeasurableSet {ids : List ℕ | id ∈ ids})
      have hf : Measurable (fun p : Graph × List ℝ => p.1.filter (fun e => e.id ≠ id)) :=
        measurable_graphFilter.comp (measurable_const.prodMk measurable_fst)
      exact (measurable_const.prodMk hf).ite (hshape.inter hId) (measurable_const.prodMk measurable_fst)
    · exact measurable_const.prodMk measurable_fst
  simpa only [Function.comp_def, run, ← deliveryByFields_eq] using
    hr.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- The strategy observes the history and the machine's finite output
count. The recorded snapshots themselves are only needed in the pathwise
correctness proof. -/
structure MeasurableOnlineState {α : Type*} [MeasurableSpace α]
    (s : α → InteractionState) : Prop where
  machine : MeasurableRAM (fun x => (s x).machine)
  graph : Measurable (fun x => (s x).G)
  message : Measurable (fun x => (s x).message)
  history : Measurable (fun x => (s x).history)
  yields : Measurable (fun x => (s x).outputs.length)
  work : Measurable (fun x => (s x).work)
  done : Measurable (fun x => (s x).done)

theorem measurableOnlineState_select {α : Type*} [MeasurableSpace α] (s : ℕ → α → InteractionState)
    (i : α → ℕ) (hs : ∀ k, MeasurableOnlineState (s k)) (hi : Measurable i) :
    MeasurableOnlineState (fun x => s (i x) x) := by
  refine ⟨measurableRAM_select (fun k x => (s k x).machine) i (fun k => (hs k).machine) hi,
    ?_,?_,?_,?_,?_,?_⟩
  · exact measurable_ramLookup (fun x k => (s k x).G) i (fun k => (hs k).graph) hi
  · exact measurable_ramLookup (fun x k => (s k x).message) i (fun k => (hs k).message) hi
  · exact measurable_ramLookup (fun x k => (s k x).history) i (fun k => (hs k).history) hi
  · exact measurable_ramLookup (fun x k => (s k x).outputs.length) i (fun k => (hs k).yields) hi
  · exact measurable_ramLookup (fun x k => (s k x).work) i (fun k => (hs k).work) hi
  · exact measurable_ramLookup (fun x k => (s k x).done) i (fun k => (hs k).done) hi

theorem measurableOnlineState_ite {α : Type*} [MeasurableSpace α]
    (s t : α → InteractionState) (hs : MeasurableOnlineState s) (ht : MeasurableOnlineState t)
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x}) :
    MeasurableOnlineState (fun x => if p x then s x else t x) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have h := measurableRAM_ite hp (fun x => (s x).machine) (fun x => (t x).machine) hs.machine ht.machine
    simpa only [apply_ite InteractionState.machine] using h
  · simpa only [apply_ite InteractionState.G] using hs.graph.ite hp ht.graph
  · simpa only [apply_ite InteractionState.message] using hs.message.ite hp ht.message
  · simpa only [apply_ite InteractionState.history] using hs.history.ite hp ht.history
  · simpa only [apply_ite (fun u : InteractionState => u.outputs.length)] using hs.yields.ite hp ht.yields
  · simpa only [apply_ite InteractionState.work] using hs.work.ite hp ht.work
  · simpa only [apply_ite InteractionState.done] using hs.done.ite hp ht.done

theorem weighted_measurable_yieldBranch {α : Type*} [MeasurableSpace α]
    (n m b T : ℕ) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (s : α → InteractionState) (hs : MeasurableOnlineState s) :
    MeasurableOnlineState (fun x =>
      let q := s x
      let H := readOutput q.machine
      let outs := q.outputs ++ [⟨q.G,H,q.work+1⟩]
      let hist : History :=
        (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
          q.history.2.1 ++ H.map Edge.weight, q.history.2.2)
      let next := {q with
        machine := {q.machine with pc := q.machine.pc+1}
        history := hist
        outputs := outs
        work := q.work+1}
      if T+1 ≤ outs.length then {next with done := true}
      else
        let msg := S x hist
        match deliver n m b dec q.G msg with
        | none => {next with done := true}
        | some G' => {next with
            G := G'
            message := msg
            history := (hist.1 ++ msg.1, hist.2.1 ++ msg.2, hist.2.2)}) := by
  classical
  let outs := fun x => (s x).outputs ++ [⟨(s x).G,readOutput (s x).machine,(s x).work+1⟩]
  let hist : α → History := fun x =>
    let q := s x
    let H := readOutput q.machine
    (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
      q.history.2.1 ++ H.map Edge.weight, q.history.2.2)
  let next := fun x => {s x with
    machine := {(s x).machine with pc := (s x).machine.pc+1}
    history := hist x
    outputs := outs x
    work := (s x).work+1}
  let msg := fun x => S x (hist x)
  let result := fun x => deliveryOutcome n m b dec (s x).G (msg x)
  let rejected := fun x => {next x with done := true}
  let accepted := fun x => {next x with
    G := (result x).2
    message := msg x
    history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)}
  have hHist : Measurable hist := measurable_yieldHistory s hs.machine hs.work hs.history
  have hMsg : Measurable msg := hS.comp (measurable_id.prodMk hHist)
  have hResult : Measurable result := (measurable_deliveryOutcome n m b dec).comp (hs.graph.prodMk hMsg)
  have hNext : MeasurableOnlineState next := by
    have hOut : Measurable (fun x => (outs x).length) := by
      simpa only [outs,List.length_append,List.length_cons,List.length_nil] using hs.yields.add_const 1
    exact ⟨measurableRAM_setPC hs.machine _ (hs.machine.pc.add_const 1),
      hs.graph,hs.message,hHist,hOut,hs.work.add_const 1,hs.done⟩
  have hReject : MeasurableOnlineState rejected :=
    ⟨hNext.machine,hNext.graph,hNext.message,hNext.history,hNext.yields,hNext.work,measurable_const⟩
  have hAccept : MeasurableOnlineState accepted := by
    have hNatAppend : Measurable (fun p : List ℕ × List ℕ => p.1 ++ p.2) :=
      (continuous_of_discreteTopology : Continuous (fun p : List ℕ × List ℕ => p.1 ++ p.2)).measurable
    have hn := hNatAppend.comp ((measurable_fst.comp hHist).prodMk (measurable_fst.comp hMsg))
    have hr := measurable_realListAppend _ _ (measurable_fst.comp (measurable_snd.comp hHist))
      (measurable_snd.comp hMsg)
    have hu := hn.prodMk (hr.prodMk (measurable_snd.comp (measurable_snd.comp hHist)))
    exact ⟨hNext.machine,measurable_snd.comp hResult,hMsg,hu,hNext.yields,hNext.work,hNext.done⟩
  change MeasurableOnlineState (fun x =>
    if T+1 ≤ (outs x).length then rejected x
    else
      match deliver n m b dec (s x).G (msg x) with
      | none => rejected x
      | some H =>
        {next x with
          G := H
          message := msg x
          history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)})
  apply measurableOnlineState_ite rejected _ hReject _
    (measurableSet_le measurable_const hNext.yields)
  have hEq : (fun x => match deliver n m b dec (s x).G (msg x) with
    | none => rejected x
    | some H => {next x with
        G := H
        message := msg x
        history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)}) =
      fun x => if (result x).1 = true then accepted x else rejected x := by
    funext x
    cases he : deliver n m b dec (s x).G (msg x) <;> simp [result,deliveryOutcome,accepted,he]
  rw [hEq]
  exact measurableOnlineState_ite accepted rejected hAccept hReject
    (measurableSet_eq_fun (measurable_fst.comp hResult) measurable_const)

theorem weighted_measurable_onlineStep_family {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i))
    (s : α → InteractionState) (hs : MeasurableOnlineState s) :
    MeasurableOnlineState (fun x => onlineStep P n m b T ε G dec (S x) (ω x) (s x)) := by
  classical
  let atPC := fun (k : ℕ) x => {s x with machine := {(s x).machine with pc := k}}
  let execAt := fun (k : ℕ) x => onlineStep P n m b T ε G dec (S x) (ω x) (atPC k x)
  have fixed (k : ℕ) : MeasurableOnlineState (execAt k) := by
    have hx : MeasurableOnlineState (atPC k) :=
      ⟨measurableRAM_setPC hs.machine _ measurable_const, hs.graph,hs.message,hs.history,
        hs.yields,hs.work,hs.done⟩
    have hn := measurableRAM_setPC hx.machine (fun _ => k+1) measurable_const
    have hw := hs.work.add_const 1
    have idle : MeasurableSet {x : α | (s x).done = true ∨ (s x).machine.halted = true} :=
      (measurableSet_eq_fun hs.done measurable_const).union
        (measurableSet_eq_fun hs.machine.halted measurable_const)
    unfold execAt onlineStep
    apply measurableOnlineState_ite _ _ hx _ idle
    dsimp only [atPC]
    cases he : P[k]? with
    | none =>
      exact ⟨⟨measurable_const,measurable_const,hs.machine.nr,hs.machine.rr,hs.machine.nm,hs.machine.rm⟩,
        hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
    | some op =>
      cases op with
      | core ins =>
        exact ⟨measurableRAM_arithmeticStep _ _ hx.machine,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | inputNat d a =>
        have h : Measurable (fun x => ((initialNatInput n m G)[(s x).machine.nr a]?).getD 0) :=
          (measurable_from_nat : Measurable (fun i => ((initialNatInput n m G)[i]?).getD 0)).comp (hs.machine.nr a)
        exact ⟨measurableRAM_setNat hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | inputReal d a =>
        have h : Measurable (fun x => ((initialRealInput ε G)[(s x).machine.nr a]?).getD (0 : ℝ)) :=
          (measurable_from_nat : Measurable (fun i => ((initialRealInput ε G)[i]?).getD (0 : ℝ))).comp
            (hs.machine.nr a)
        exact ⟨measurableRAM_setReal hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | updateNat d a =>
        have h : Measurable (fun x => (s x).message.1[(s x).machine.nr a]?.getD 0) :=
          measurable_ramLookup (fun x i => (s x).message.1[i]?.getD 0) _
            (fun i => (continuous_listRead 0 i).measurable.comp (measurable_fst.comp hs.message))
            (hs.machine.nr a)
        exact ⟨measurableRAM_setNat hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | updateReal d a =>
        have h := measurable_realListRead _ _ (measurable_snd.comp hs.message) (hs.machine.nr a)
        exact ⟨measurableRAM_setReal hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | uniform d =>
        let draws := fun x => (s x).history.2.2
        let value := fun x => ω x (draws x).length
        have hdraws : Measurable draws := measurable_snd.comp (measurable_snd.comp hs.history)
        have hvalue : Measurable value :=
          measurable_ramLookup ω _ hω (measurable_realListLength.comp hdraws)
        have hsingle : Measurable (fun x : ℝ => ([x] : List ℝ)) :=
          (List.continuous_cons.comp (continuous_id.prodMk continuous_const)).measurable
        have ht := measurable_realListAppend draws (fun x => [value x]) hdraws (hsingle.comp hvalue)
        have hhist := (measurable_fst.comp hs.history).prodMk
          ((measurable_fst.comp (measurable_snd.comp hs.history)).prodMk ht)
        exact ⟨measurableRAM_setReal hn _ _ hvalue,hs.graph,hs.message,hhist,hs.yields,hw,hs.done⟩
      | yield => exact weighted_measurable_yieldBranch n m b T dec S hS (atPC k) hx
  exact measurableOnlineState_select execAt (fun x => (s x).machine.pc) fixed hs.machine.pc

theorem measurable_onlineStep {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S)
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i))
    (s : α → InteractionState) (hs : MeasurableOnlineState s) :
    MeasurableOnlineState (fun x => onlineStep P n m b T ε G dec S (ω x) (s x)) :=
  weighted_measurable_onlineStep_family P n m b T ε G dec (fun _ : α => S) (hS.comp measurable_snd) ω hω s hs

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem measurable_outputGraph {α : Type*} [MeasurableSpace α] (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    Measurable (fun x => readOutput (q x)) :=
  measurable_rangeMap (fun x => (q x).nm 0) _ (hq.nm 0) (fun j =>
    measurable_edgeMake.comp ((hq.nm (3*j+1)).prodMk ((hq.nm (3*j+2)).prodMk
      ((hq.nm (3*j+3)).prodMk (hq.rm j)))))

theorem step_frames (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let t := onlineStep P n m b T ε G dec S ω s
    t.outputs = if s.outputs.length < t.outputs.length then
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] else s.outputs := by
  dsimp only
  by_cases dead : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,dead]
  cases ins : P[s.machine.pc]? with
  | none => simp [onlineStep,dead,ins]
  | some op =>
    cases op <;> simp [onlineStep,dead,ins]
    split <;> (try split) <;> simp_all

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The mathematical product model assigns one fresh stream to each
activation slot, in the order instances are first initialized. -/
noncomputable def activationTapeLaw (k : ℕ) : Measure (Fin k → BucketTape) :=
  Measure.pi fun _ => continuousTapeLaw

instance (k : ℕ) : IsProbabilityMeasure (activationTapeLaw k) := by
  unfold activationTapeLaw
  infer_instance

theorem separateActivationTape_preserves {k : ℕ} (j : Fin (k + 1)) :
    MeasurePreserving (separateActivationTape j) (activationTapeLaw (k + 1))
      (continuousTapeLaw.prod (activationTapeLaw k)) := by
  exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => continuousTapeLaw) j

/-- Freeze the other streams and apply the single-instance failure bound
to the induced strategy. Integrating those section bounds recovers the
failure bound for this slot in the whole execution. -/
theorem activationFailure_of_sections {k : ℕ} (j : Fin (k + 1))
    (failure : Set (Fin (k + 1) → BucketTape)) (hMeas : MeasurableSet failure)
    (budget : ℝ≥0∞)
    (hSections : ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure} ≤
        budget) :
    activationTapeLaw (k + 1) failure ≤ budget := by
  let e := separateActivationTape j
  have hp := (separateActivationTape_preserves j).symm e
  rw [← hp.map_eq, Measure.map_apply hp.measurable hMeas,
    Measure.prod_apply_symm (hp.measurable hMeas)]
  have hbound : ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw ((fun tape => (tape, rest)) ⁻¹' (e.symm ⁻¹' failure)) ≤ budget := hSections
  exact (lintegral_mono_ae hbound).trans (by simp)

/-- The joint failure bound does not assume independence of the failure
events. Independence of the streams only enters through the section proof. -/
theorem activationJointFailure_of_sections {k : ℕ}
    (failure : Fin (k + 1) → Set (Fin (k + 1) → BucketTape))
    (hMeas : ∀ j, MeasurableSet (failure j)) (budget : Fin (k + 1) → ℝ≥0∞)
    (hSections : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure j} ≤
        budget j) :
    activationTapeLaw (k + 1) (⋃ j, failure j) ≤ ∑ j, budget j := by
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact activationFailure_of_sections j (failure j) (hMeas j) (budget j) (hSections j)

noncomputable def bucketUniform : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

private instance : IsProbabilityMeasure bucketUniform := by
  refine ⟨?_⟩
  rw [bucketUniform, Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

theorem bucketTapeLaw_eq : continuousTapeLaw =
    Measure.infinitePi (fun _ : ℕ => bucketUniform) := rfl

theorem splitHeadBucketTape_preserves :
    MeasurePreserving (fun stream : BucketTape => (stream 0, shiftBucketTape stream))
      continuousTapeLaw (bucketUniform.prod continuousTapeLaw) := by
  classical
  have hEval (i : ℕ) : Measurable (fun stream : BucketTape => stream i) := measurable_pi_apply i
  have hShift : Measurable shiftBucketTape := measurable_pi_iff.mpr fun i => hEval (i + 1)
  have hI : ProbabilityTheory.iIndepFun (fun i (stream : BucketTape) => stream i) continuousTapeLaw := by
    rw [bucketTapeLaw_eq]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℝ) => x)
      (fun _ => measurable_id)
  let succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => by omega⟩
  have hIndep : ProbabilityTheory.IndepFun (fun stream : BucketTape => stream 0)
      shiftBucketTape continuousTapeLaw := by
    apply ProbabilityTheory.IndepFun.indepFun_process (hEval 0) (fun i => hEval (i + 1))
    intro I
    let J := I.map succEmbedding
    have hDisj : Disjoint ({0} : Finset ℕ) J := by
      refine Finset.disjoint_left.mpr ?_
      intro k hk hJ
      have : k = 0 := Finset.mem_singleton.mp hk
      subst k
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hJ
      change u + 1 = 0 at hu
      omega
    have hBoth := hI.indepFun_finset {0} J hDisj hEval
    let pick (f : ↥({0} : Finset ℕ) → ℝ) := f ⟨0, by simp⟩
    let tail (f : ↥J → ℝ) (i : ↥I) := f ⟨succEmbedding i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩
    have hPick : Measurable pick := measurable_pi_apply _
    have hTail : Measurable tail := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    exact hBoth.comp hPick hTail
  refine ⟨(hEval 0).prodMk hShift, ?_⟩
  rw [hIndep.map_prod_eq_prod_map_map (hEval 0).aemeasurable hShift.aemeasurable]
  have hm₀ : continuousTapeLaw.map (fun stream : BucketTape => stream 0) = bucketUniform := by
    rw [bucketTapeLaw_eq, Measure.infinitePi_map_eval]
  have hm₁ : continuousTapeLaw.map shiftBucketTape = continuousTapeLaw := by
    rw [bucketTapeLaw_eq]
    exact Measure.map_infinitePi_infinitePi_of_inj (fun i j (h : i + 1 = j + 1) => by omega)
  rw [hm₀, hm₁]

theorem popActivationTape_preserves {k : ℕ} (j : Fin (k + 1)) :
    MeasurePreserving (popActivationTape j) (activationTapeLaw (k + 1))
      (bucketUniform.prod (activationTapeLaw (k + 1))) := by
  let e := separateActivationTape j
  have step₁ := separateActivationTape_preserves j
  have step₂ := splitHeadBucketTape_preserves.prod (MeasurePreserving.id (activationTapeLaw k))
  have step₃ := measurePreserving_prodAssoc bucketUniform continuousTapeLaw (activationTapeLaw k)
  have step₄ := (MeasurePreserving.id bucketUniform).prod (step₁.symm e)
  exact step₄.comp (step₃.comp (step₂.comp step₁))

/-- The next draw has the same product law for every past-dependent
selection. The remaining tapes are independent of both the past and the
new draw. The selector has access to the past state and no unread tape. -/
theorem adaptiveActivationDraw_preserves {k : ℕ} {State : Type*} [MeasurableSpace State]
    (historyLaw : Measure State) [SFinite historyLaw]
    (select : State → Fin (k + 1)) (hSelect : Measurable select) :
    MeasurePreserving
      (fun p : State × (Fin (k + 1) → BucketTape) =>
        (p.1, popActivationTape (select p.1) p.2))
      (historyLaw.prod (activationTapeLaw (k + 1)))
      (historyLaw.prod (bucketUniform.prod (activationTapeLaw (k + 1)))) := by
  let f (p : Fin (k + 1) × (Fin (k + 1) → BucketTape)) :=
    popActivationTape p.1 p.2
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro j
    exact (popActivationTape_preserves j).measurable
  have hMeas : Measurable (Function.uncurry fun s => popActivationTape (select s)) :=
    hf.comp ((hSelect.comp measurable_fst).prodMk measurable_snd)
  exact (MeasurePreserving.id historyLaw).skew_product hMeas
    (ae_of_all _ fun s => (popActivationTape_preserves (select s)).map_eq)

/-- This state transition reads one fresh uniform sample. The state can
include the complete visible history and a flag marking termination. -/
noncomputable def nextStateLaw {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (μ : Measure State) : Measure State :=
  (μ.prod bucketUniform).map (Function.uncurry advance)

theorem stateAdvance_preserves {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) :
    MeasurePreserving (Function.uncurry advance) (μ.prod bucketUniform)
      (nextStateLaw advance μ) :=
  ⟨hAdvance, rfl⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

private instance : BorelSpace (List ℝ) := ⟨rfl⟩

private instance : BorelSpace (List ℕ) := ⟨rfl⟩

theorem continuous_listLookup (i : ℕ) :
    Continuous (fun l : List ℝ => l[i]?.getD 0) := by
  induction i with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact tendsto_fst
  | succ i ih =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact Tendsto.comp (ih.continuousAt (x := l)) tendsto_snd

theorem measurable_replayTape : Measurable replayTape := by
  apply measurable_pi_iff.mpr
  intro i
  exact (continuous_listLookup i).measurable.comp (measurable_snd.comp measurable_snd)

theorem measurable_childYieldCount : Measurable childYieldCount := by
  have hc : Continuous (fun ns : List ℕ => countRecordedYields ns.length ns) :=
    continuous_of_discreteTopology
  exact hc.measurable.comp measurable_fst

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

variable {Slot State : Type*} [DecidableEq Slot]

/-- Coordinatewise measurability is sufficient for the replay. Both the
selected context and its next tape index are countable lookups. -/
theorem measurable_routedTapeRun {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot] [Countable Slot]
    [MeasurableSingletonClass Slot]
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (t : ℕ) :
    Measurable (fun x => (routedTapeStep select advance (tapes x))^[t] (start x)) := by
  induction t with
  | zero => exact hStart
  | succ t ih =>
    let state (x : α) := (routedTapeStep select advance (tapes x))^[t] (start x)
    let slot (x : α) := select (state x).1
    let index (x : α) := (state x).2 (slot x)
    have hState : Measurable (fun x => (state x).1) := measurable_fst.comp ih
    have hCount (j : Slot) : Measurable (fun x => (state x).2 j) :=
      measurable_pi_iff.mp (measurable_snd.comp ih) j
    have hSlot : Measurable slot := hSelect.comp hState
    have hIndex : Measurable index := by
      have h : Measurable (fun z : Slot × α => (state z.2).2 z.1) :=
        measurable_from_prod_countable_right hCount
      exact h.comp (hSlot.prodMk measurable_id)
    have hOne (j : Slot) : Measurable (fun x => tapes x j (index x)) := by
      have h : Measurable (fun z : ℕ × α => tapes z.2 j z.1) :=
        measurable_from_prod_countable_right (hTape j)
      exact h.comp (hIndex.prodMk measurable_id)
    have hDraw : Measurable (fun x => tapes x (slot x) (index x)) := by
      have h : Measurable (fun z : Slot × α => tapes z.2 z.1 (index z.2)) :=
        measurable_from_prod_countable_right hOne
      exact h.comp (hSlot.prodMk measurable_id)
    have hMoved : Measurable (fun x => advance (state x).1 (tapes x (slot x) (index x))) :=
      hAdvance.comp (hState.prodMk hDraw)
    have hUpdated : Measurable (fun x => Function.update (state x).2 (slot x) (index x + 1)) := by
      apply measurable_pi_iff.mpr
      intro j
      simp only [Function.update_apply]
      exact (hIndex.add_const 1).ite (measurableSet_eq_fun measurable_const hSlot) (hCount j)
    simpa only [Function.iterate_succ_apply', routedTapeStep, state, slot, index] using
      hMoved.prodMk hUpdated

theorem routedReadRun_visible {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (old new : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) (k : ℕ) :
    (∀ j i, i < ((routedReadStep draw select advance old)^[k] s).2 j → old j i = new j i) →
    (routedReadStep draw select advance new)^[k] s = (routedReadStep draw select advance old)^[k] s := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let u := (routedReadStep draw select advance old)^[k] s
    simp only [Function.iterate_succ_apply']
    change (∀ j i, i < (routedReadStep draw select advance old u).2 j → _) → _
    intro recorded
    by_cases hit : u.1 ∈ draw
    · have count (j : Slot) : u.2 j ≤ (routedReadStep draw select advance old u).2 j := by
        by_cases same : j = select u.1 <;>
          simp [routedReadStep,hit,routedTapeStep,Function.update_apply,same]
      have forward := ih (fun j i hi => recorded j i (hi.trans_le (count j)))
      rw [forward]
      change routedReadStep draw select advance new u = routedReadStep draw select advance old u
      have drawAgrees : new (select u.1) (u.2 (select u.1)) =
          old (select u.1) (u.2 (select u.1)) := by
        apply Eq.symm
        apply recorded
        simp [routedReadStep,hit,routedTapeStep]
      simp [routedReadStep,hit,routedTapeStep,drawAgrees]
    · have forward := ih (fun j i hi => recorded j i (by simpa [routedReadStep,hit] using hi))
      rw [forward]
      change routedReadStep draw select advance new u = routedReadStep draw select advance old u
      simp [routedReadStep,hit]

theorem routedReadRun_before_first_draw (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (ticks : ℕ) (slot : Slot) (fresh : ((routedReadStep draw select advance tapes)^[ticks] start).2 slot = 0)
    (replacement : ℕ → ℝ) :
    (routedReadStep draw select advance (Function.update tapes slot replacement))^[ticks] start =
      (routedReadStep draw select advance tapes)^[ticks] start := by
  apply routedReadRun_visible
  intro j i seen
  by_cases same : j = slot
  · subst j
    rw [fresh] at seen
    omega
  · rw [Function.update_of_ne same]

theorem measurable_routedReadRun {α State Slot : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [DecidableEq Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (k : ℕ) :
    Measurable (fun x => (routedReadStep draw select advance (tapes x))^[k] (start x)) := by
  classical
  induction k with
  | zero => exact hStart
  | succ k ih =>
    let previous (x : α) := (routedReadStep draw select advance (tapes x))^[k] (start x)
    have sampled := measurable_routedTapeRun select hSelect advance hAdvance tapes hTape previous ih 1
    have fixed : Measurable (fun s => advance s 0) := hAdvance.comp (measurable_id.prodMk measurable_const)
    have deterministic : Measurable (fun x => (advance (previous x).1 0,(previous x).2)) :=
      (fixed.comp (measurable_fst.comp ih)).prodMk (measurable_snd.comp ih)
    have sampleStep : Measurable (fun x => routedTapeStep select advance (tapes x) (previous x)) := by
      simpa only [Function.iterate_one] using sampled
    have chosen : Measurable (fun x => if (previous x).1 ∈ draw then
        routedTapeStep select advance (tapes x) (previous x) else (advance (previous x).1 0,(previous x).2)) :=
      sampleStep.ite ((measurable_fst.comp ih) hDraw) deterministic
    simpa only [Function.iterate_succ_apply',routedReadStep,previous] using chosen

theorem measurable_replayIndexOn {α : Type*} [MeasurableSpace α]
    (isHit : α → History → ℕ → Prop) (hist : α → History)
    (meas : ∀ k, MeasurableSet {x | isHit x (hist x) k}) :
    Measurable (fun x => replayIndex (isHit x) (hist x)) := by
  classical
  unfold replayIndex
  apply measurable_find (fun x => replayHit_exists (isHit x) (hist x))
  intro k
  by_cases zero : k = 0
  · subst k
    have hits : MeasurableSet {x | ∃ j, isHit x (hist x) j} := by
      simpa only [Set.ofPred_exists] using MeasurableSet.iUnion meas
    have absent : MeasurableSet {x | ¬ ∃ j, isHit x (hist x) j} := hits.compl
    simpa only [replayHit,true_and,Set.ofPred_or] using (meas 0).union absent
  · simpa [replayHit,zero] using meas k

/-- Joint measurability permits conditioning on the other streams while
using the same measurable replay in the global failure event. -/
theorem measurable_replayedChildResponse_family {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (start : State × (Slot → ℕ)) (hist : α → History) (hHist : Measurable hist)
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload) :
    Measurable (fun x => replayedChildResponse draw arrivals select advance (tapes x)
      start slot available ordinal payload (hist x)) := by
  classical
  have stream (j : Slot) (i : ℕ) :
      Measurable (fun x => Function.update (tapes x) slot (replayTape (hist x)) j i) := by
    by_cases same : j = slot
    · subst j
      simpa only [Function.update_self,Function.comp_def] using
        ((measurable_pi_iff.mp measurable_replayTape) i).comp hHist
    · simpa only [Function.update_of_ne same] using hTape j i
  have run (t : ℕ) : Measurable (fun x => replayedChildState draw select advance (tapes x) start slot (hist x) t) :=
    measurable_routedReadRun draw hDraw select hSelect advance hAdvance _ stream _ measurable_const t
  let matchDelivery := fun x h i =>
    let q := replayedChildState draw select advance (tapes x) start slot h i
    q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h
  let reply i x := if matchDelivery x (hist x) i then
    payload (replayedChildState draw select advance (tapes x) start slot (hist x) i).1 else ([],[])
  have measurableMatches (i : ℕ) : MeasurableSet {x | matchDelivery x (hist x) i} := by
    have visible := measurable_fst.comp (run i)
    have count := measurable_pi_iff.mp (measurable_snd.comp (run i)) slot
    exact (visible hArrival).inter
      ((measurableSet_eq_fun (hOrdinal.comp visible) (measurable_childYieldCount.comp hHist)).inter
        (measurableSet_le count (hAvailable.comp hHist)))
  have hr (i : ℕ) : Measurable (reply i) :=
    (hPayload.comp (measurable_fst.comp (run i))).ite (measurableMatches i) measurable_const
  have joint : Measurable (fun z : ℕ × α => reply z.1 z.2) := measurable_from_prod_countable_right hr
  change Measurable (fun x => reply (replayIndex (matchDelivery x) (hist x)) x)
  exact joint.comp ((measurable_replayIndexOn matchDelivery hist measurableMatches).prodMk measurable_id)

theorem replayedChildResponse_replace_local (draw arrivals : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (replacement : ℕ → ℝ) :
    replayedChildResponse draw arrivals select advance (Function.update tapes slot replacement)
      start slot available ordinal payload =
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload := by
  classical
  have same : replayedChildState draw select advance (Function.update tapes slot replacement) start slot =
      replayedChildState draw select advance tapes start slot := by
    funext h k
    simp only [replayedChildState,Function.update_idem]
  let respond (replay : History → ℕ → State × (Slot → ℕ)) : Strategy :=
    let deliver h i := (replay h i).1 ∈ arrivals ∧ ordinal (replay h i).1 = childYieldCount h ∧
      (replay h i).2 slot ≤ available h
    routedChildStrategy deliver (fun i h => if deliver h i then payload (replay h i).1 else ([],[]))
  exact congrArg respond same

theorem measurable_historyDrawCount : Measurable (fun h : History => h.2.2.length) := by
  have hLength : Continuous (fun xs : List ℝ => xs.length) := by
    apply continuous_iff_continuousAt.mpr
    intro xs
    induction xs with
    | nil => rw [ContinuousAt,nhds_nil]; exact tendsto_pure_nhds _ _
    | cons x xs ih =>
      rw [ContinuousAt,List.tendsto_cons_iff]
      exact Tendsto.comp
        ((continuous_of_discreteTopology : Continuous (fun n : ℕ => n+1)).continuousAt.tendsto)
        (Tendsto.comp ih.tendsto tendsto_snd)
  letI : BorelSpace (List ℝ) := ⟨rfl⟩
  exact hLength.measurable.comp (measurable_snd.comp measurable_snd)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem optionalSchedulerDraw_preserves {State Tape : Type*}
    [MeasurableSpace State] [MeasurableSpace Tape]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (ν : Measure Tape) [IsProbabilityMeasure ν]
    (pop : State → Tape → ℝ × Tape) (hPop : Measurable (Function.uncurry pop))
    (hSplit : ∀ ρ : Measure State, IsFiniteMeasure ρ →
      MeasurePreserving (fun p : State × Tape => (p.1,pop p.1 p.2))
        (ρ.prod ν) (ρ.prod (bucketUniform.prod ν))) :
    MeasurePreserving (optionalSchedulerDraw draw advance pop) (μ.prod ν)
      ((nextStateLaw advance (μ.restrict draw) +
        (μ.restrict drawᶜ).map (fun s => advance s 0)).prod ν) := by
  classical
  let yes := μ.restrict draw
  let no := μ.restrict drawᶜ
  let deterministic : State × Tape → State × Tape := fun p => (advance p.1 0,p.2)
  let sampled : State × Tape → State × Tape := fun p => (advance p.1 (pop p.1 p.2).1,(pop p.1 p.2).2)
  have fixed : Measurable (fun s => advance s 0) := hAdvance.comp (measurable_id.prodMk measurable_const)
  have det : Measurable deterministic := (fixed.comp measurable_fst).prodMk measurable_snd
  have rand : Measurable sampled :=
    (hAdvance.comp (measurable_fst.prodMk (measurable_fst.comp hPop))).prodMk (measurable_snd.comp hPop)
  have meas : Measurable (optionalSchedulerDraw draw advance pop) :=
    rand.ite (measurable_fst hDraw) det
  refine ⟨meas,?_⟩
  have split : μ.prod ν = yes.prod ν + no.prod ν := by
    rw [← Measure.add_prod,Measure.restrict_add_restrict_compl hDraw]
  have onYes : optionalSchedulerDraw draw advance pop =ᵐ[yes.prod ν] sampled := by
    have support : ∀ᵐ p : State × Tape ∂(yes.prod ν), p.1 ∈ draw :=
      (measurePreserving_fst (μ := yes) (ν := ν)).quasiMeasurePreserving.ae (ae_restrict_mem hDraw)
    filter_upwards [support] with p hp using if_pos hp
  have onNo : optionalSchedulerDraw draw advance pop =ᵐ[no.prod ν] deterministic := by
    have support : ∀ᵐ p : State × Tape ∂(no.prod ν), p.1 ∈ drawᶜ :=
      (measurePreserving_fst (μ := no) (ν := ν)).quasiMeasurePreserving.ae (ae_restrict_mem hDraw.compl)
    filter_upwards [support] with p hp using if_neg hp
  have splitYes := hSplit yes inferInstance
  have rel := (measurePreserving_prodAssoc yes bucketUniform ν).symm
    (MeasurableEquiv.prodAssoc : (State × ℝ) × Tape ≃ᵐ State × ℝ × Tape)
  have moved := (stateAdvance_preserves advance hAdvance yes).prod (MeasurePreserving.id ν)
  have calculation : (yes.prod ν).map sampled = (nextStateLaw advance yes).prod ν :=
    (moved.comp (rel.comp splitYes)).map_eq
  have deterministicLaw : (no.prod ν).map deterministic =
      (no.map (fun s => advance s 0)).prod ν := by
    change (no.prod ν).map (Prod.map (fun s => advance s 0) id) = _
    simpa using (Measure.map_prod_map no ν fixed measurable_id).symm
  letI : IsFiniteMeasure (nextStateLaw advance (μ.restrict draw)) := by
    unfold nextStateLaw
    infer_instance
  rw [split,Measure.map_add _ _ meas,Measure.map_congr onYes,Measure.map_congr onNo,calculation,
    Measure.add_prod,deterministicLaw]

theorem optionalSchedulerDraw_iterate {State Tape : Type*}
    [MeasurableSpace State] [MeasurableSpace Tape]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (ν : Measure Tape) [IsProbabilityMeasure ν]
    (pop : State → Tape → ℝ × Tape) (hPop : Measurable (Function.uncurry pop))
    (hSplit : ∀ ρ : Measure State, IsFiniteMeasure ρ →
      MeasurePreserving (fun p : State × Tape => (p.1,pop p.1 p.2))
        (ρ.prod ν) (ρ.prod (bucketUniform.prod ν))) (ticks : ℕ) :
    let law (ρ : Measure State) := nextStateLaw advance (ρ.restrict draw) +
      (ρ.restrict drawᶜ).map (fun s => advance s 0)
    MeasurePreserving ((optionalSchedulerDraw draw advance pop)^[ticks])
      (μ.prod ν) ((law^[ticks] μ).prod ν) := by
  let law (ρ : Measure State) := nextStateLaw advance (ρ.restrict draw) +
    (ρ.restrict drawᶜ).map (fun s => advance s 0)
  change MeasurePreserving _ _ ((law^[ticks] μ).prod ν)
  induction ticks with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    have prodProb : IsProbabilityMeasure ((law^[k] μ).prod ν) := by
      rw [← ih.map_eq]
      exact Measure.isProbabilityMeasure_map ih.measurable.aemeasurable
    haveI stateProb : IsProbabilityMeasure (law^[k] μ) := by
      have eq := (measurePreserving_fst (μ := law^[k] μ) (ν := ν)).map_eq
      rw [← eq]
      exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    rw [Function.iterate_succ',Function.iterate_succ_apply']
    exact (optionalSchedulerDraw_preserves draw hDraw advance hAdvance
      (law^[k] μ) ν pop hPop hSplit).comp ih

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

theorem schedulerSequential_at (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (ticks : ℕ) :
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := interaction P n m b T ε G dec S ω ticks
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      ({G := G},ω) = (s,fun i => ω (s.history.2.2.length+i)) := by
  simpa [interaction] using schedulerSequential_from P n m b T ε G dec S ω {G := G} ticks

set_option synthInstance.maxHeartbeats 100000 in
theorem optionalScheduler_same_event_law {k : ℕ} {State : Type*} [MeasurableSpace State]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Fin (k+1)) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (event : Set State) (hEvent : MeasurableSet event)
    (absorb : ∀ s ∈ event, ∀ x, advance s x ∈ event) :
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let single := optionalSchedulerDraw draw advance (fun _ tape => (tape 0,shiftBucketTape tape))
    (μ.prod (activationTapeLaw (k+1))) (⋃ t : ℕ, {p | (routed^[t] p).1 ∈ event}) =
      (μ.prod continuousTapeLaw) (⋃ t : ℕ, {p | (single^[t] p).1 ∈ event}) := by
  classical
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  let single := optionalSchedulerDraw draw advance (fun (_ : State) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  let law (ρ : Measure State) := nextStateLaw advance (ρ.restrict draw) +
    (ρ.restrict drawᶜ).map (fun s => advance s 0)
  have rSplit (ρ : Measure State) (hρ : IsFiniteMeasure ρ) :
      MeasurePreserving (fun p : State × (Fin (k+1) → BucketTape) => (p.1,popActivationTape (select p.1) p.2))
        (ρ.prod (activationTapeLaw (k+1))) (ρ.prod (bucketUniform.prod (activationTapeLaw (k+1)))) := by
    letI := hρ
    exact adaptiveActivationDraw_preserves ρ select hSelect
  have sSplit (ρ : Measure State) (_ : IsFiniteMeasure ρ) :=
    (MeasurePreserving.id ρ).prod splitHeadBucketTape_preserves
  have popR : Measurable (Function.uncurry (fun s => popActivationTape (select s))) := by
    have := (rSplit μ inferInstance).measurable
    exact measurable_snd.comp this
  have popS : Measurable (Function.uncurry (fun (_ : State) (tape : BucketTape) =>
      (tape 0,shiftBucketTape tape))) := measurable_snd.comp (sSplit μ inferInstance).measurable
  have mono {Tape : Type} (pop : State → Tape → ℝ × Tape) :
      Monotone (fun t : ℕ => {p | (((optionalSchedulerDraw draw advance pop)^[t]) p).1 ∈ event}) :=
    monotone_nat_of_le_succ fun t p h => by
      rw [Set.mem_setOf_eq,Function.iterate_succ_apply']
      unfold optionalSchedulerDraw
      split <;> exact absorb _ h _
  change (μ.prod (activationTapeLaw (k+1))) (⋃ t : ℕ, {p | (routed^[t] p).1 ∈ event}) =
    (μ.prod continuousTapeLaw) (⋃ t : ℕ, {p | (single^[t] p).1 ∈ event})
  have monoR : Monotone (fun t : ℕ => {p | (routed^[t] p).1 ∈ event}) :=
    mono (fun s => popActivationTape (select s))
  have monoS : Monotone (fun t : ℕ => {p | (single^[t] p).1 ∈ event}) :=
    mono (fun (_ : State) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  rw [monoR.measure_iUnion,monoS.measure_iUnion]
  congr with ticks
  have r := optionalSchedulerDraw_iterate draw hDraw advance hAdvance μ
    (activationTapeLaw (k+1)) _ popR rSplit ticks
  have s := optionalSchedulerDraw_iterate draw hDraw advance hAdvance μ
    continuousTapeLaw _ popS sSplit ticks
  let ρ := law^[ticks] μ
  change MeasurePreserving (routed^[ticks]) _ (ρ.prod _) at r
  change MeasurePreserving (single^[ticks]) _ (ρ.prod _) at s
  letI : IsProbabilityMeasure (activationTapeLaw (k+1)) := inferInstance
  have mr := (measurePreserving_fst (μ := ρ) (ν := activationTapeLaw (k+1))).comp r
  have ms := (measurePreserving_fst (μ := ρ) (ν := continuousTapeLaw)).comp s
  have hr := congrArg (fun ν : Measure State => ν event) mr.map_eq
  have hs := congrArg (fun ν : Measure State => ν event) ms.map_eq
  rw [Measure.map_apply mr.measurable hEvent] at hr
  rw [Measure.map_apply ms.measurable hEvent] at hs
  exact hr.trans hs.symm

/-- A polynomial number of activation slots can share one failure budget.
The individual bound is measured at the global capacity, even for a
piece with few edges. -/
theorem scheduler_failure_of_global_sections {k m d : ℕ} {c : ℝ}
    (hSlots : k + 1 ≤ (max 2 m) ^ d)
    (failure : Fin (k + 1) → Set (Fin (k + 1) → BucketTape))
    (hMeas : ∀ j, MeasurableSet (failure j))
    (hSections : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape, rest) ∈ failure j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-(c + (d : ℝ))))) :
    activationTapeLaw (k + 1) (⋃ j, failure j) ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-c)) := by
  let M : ℝ := (max 2 m : ℕ)
  let p : ℝ := M ^ (-(c + (d : ℝ)))
  have hM : 0 < M := by dsimp [M]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hSlotsReal : ((k + 1 : ℕ) : ℝ) ≤ M ^ d := by
    dsimp [M]
    exact_mod_cast hSlots
  have hProduct : ((k + 1 : ℕ) : ℝ) * p ≤ M ^ (-c) := by
    calc
      _ ≤ M ^ d * p := mul_le_mul_of_nonneg_right hSlotsReal hp
      _ = M ^ (-c) := by
        dsimp [p]
        rw [← Real.rpow_natCast, ← Real.rpow_add hM]
        congr 1
        ring
  have h := activationJointFailure_of_sections failure hMeas (fun _ => ENNReal.ofReal p) hSections
  refine h.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ))]
  exact ENNReal.ofReal_le_ofReal hProduct

/-- The decomposer's confidence is fixed before its work constant and
the resulting bound on child activations are known. Only the child
confidence exponent depends on that bound. -/
theorem scheduler_success_of_separate_budgets {k m d : ℕ} (c : ℝ)
    (slots : k+1 ≤ (max 2 m)^d)
    (badDecomp good : Set (Fin (k+1) → BucketTape)) (badChild : Fin (k+1) → Set (Fin (k+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decomposer : activationTapeLaw (k+1) badDecomp ≤ ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (children : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (covers : goodᶜ ⊆ badDecomp ∪ ⋃ j, badChild j) :
    ENNReal.ofReal (1-((max 2 m : ℕ) : ℝ)^(-c)) ≤ activationTapeLaw (k+1) good := by
  let M : ℝ := (max 2 m : ℕ)
  have two : 2 ≤ M := by dsimp [M]; exact_mod_cast (le_max_left 2 m)
  have pos : 0 < M := by linarith
  have half : 2*M^(-(c+1)) ≤ M^(-c) := by
    calc
      _ ≤ M*M^(-(c+1)) := mul_le_mul_of_nonneg_right two (Real.rpow_nonneg pos.le _)
      _ = M^(-c) := by
        nth_rw 1 [← Real.rpow_one M]
        rw [← Real.rpow_add pos]; ring_nf
  have child := scheduler_failure_of_global_sections (c := c+1) slots badChild meas children
  have nonneg := Real.rpow_nonneg pos.le (-(c+1))
  have compl : activationTapeLaw (k+1) goodᶜ ≤ ENNReal.ofReal (M^(-c)) := by
    apply (measure_mono covers).trans
    apply (measure_union_le ..).trans
    apply (add_le_add decomposer child).trans
    change ENNReal.ofReal (M^(-(c+1))) + ENNReal.ofReal (M^(-(c+1))) ≤ _
    rw [← ENNReal.ofReal_add nonneg nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [half])
  change ENNReal.ofReal (1-M^(-c)) ≤ _
  rw [ENNReal.ofReal_sub _ (Real.rpow_nonneg pos.le _),ENNReal.ofReal_one]
  apply tsub_le_iff_right.mpr
  have union := measure_union_le (μ := activationTapeLaw (k+1)) good goodᶜ
  rw [Set.union_compl_self,measure_univ] at union
  exact union.trans (add_le_add le_rfl compl)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

abbrev MachineObservation :=
  ℕ × Bool × (ℕ → ℕ) × (ℕ → ℝ) × (ℕ → ℕ) × (ℕ → ℝ)

abbrev StateObservation :=
  MachineObservation × Graph × EncodedUpdate × History × ℕ × ℕ × Bool × (ℕ → FrameObservation)

def observeState (s : InteractionState) : StateObservation :=
  ((s.machine.pc,s.machine.halted,s.machine.nr,s.machine.rr,s.machine.nm,s.machine.rm),
    s.G,s.message,s.history,s.outputs.length,s.work,s.done,observedFrame s)

/-- The complete checkpoint history is represented by its length and
coordinatewise observations. This retains real-valued output weights. -/
noncomputable def schedulerInteractionSpace : MeasurableSpace InteractionState :=
  MeasurableSpace.comap observeState inferInstance

local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

theorem observeState_measurable : Measurable observeState := comap_measurable _

theorem measurableSchedulerState_iff {α : Type*} [MeasurableSpace α] (s : α → InteractionState) :
    Measurable s ↔ MeasurableOnlineState s ∧ ∀ i, Measurable (fun x => observedFrame (s x) i) := by
  constructor
  · intro h
    have o := observeState_measurable.comp h
    have q := measurable_fst.comp o
    have tail := measurable_snd.comp o
    have q1 := measurable_snd.comp q
    have q2 := measurable_snd.comp q1
    have q3 := measurable_snd.comp q2
    have q4 := measurable_snd.comp q3
    have q5 := measurable_snd.comp q4
    have t1 := measurable_snd.comp tail
    have t2 := measurable_snd.comp t1
    have t3 := measurable_snd.comp t2
    have t4 := measurable_snd.comp t3
    have t5 := measurable_snd.comp t4
    have t6 := measurable_snd.comp t5
    exact ⟨⟨⟨measurable_fst.comp q,measurable_fst.comp q1,
      measurable_pi_iff.mp (measurable_fst.comp q2),measurable_pi_iff.mp (measurable_fst.comp q3),
      measurable_pi_iff.mp (measurable_fst.comp q4),measurable_pi_iff.mp q5⟩,
      measurable_fst.comp tail,measurable_fst.comp t1,measurable_fst.comp t2,measurable_fst.comp t3,
      measurable_fst.comp t4,measurable_fst.comp t5⟩,measurable_pi_iff.mp t6⟩
  · rintro ⟨h,frames⟩
    have machine : Measurable (fun x => (observeState (s x)).1) :=
      h.machine.pc.prodMk (h.machine.halted.prodMk ((measurable_pi_iff.mpr h.machine.nr).prodMk
        ((measurable_pi_iff.mpr h.machine.rr).prodMk ((measurable_pi_iff.mpr h.machine.nm).prodMk
          (measurable_pi_iff.mpr h.machine.rm)))))
    have joined : Measurable (observeState ∘ s) :=
      machine.prodMk (h.graph.prodMk (h.message.prodMk (h.history.prodMk
        (h.yields.prodMk (h.work.prodMk (h.done.prodMk (measurable_pi_iff.mpr frames)))))))
    exact measurable_comap_iff.mpr joined

theorem schedulerState_measurableFields : MeasurableOnlineState (id : InteractionState → InteractionState) :=
  ((measurableSchedulerState_iff id).mp measurable_id).1

theorem measurableSchedulerStep (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S) :
    Measurable (fun p : InteractionState × ℝ => onlineStep P n m b T ε G dec S (fun _ => p.2) p.1) := by
  classical
  let s : InteractionState × ℝ → InteractionState := Prod.fst
  let t (p : InteractionState × ℝ) := onlineStep P n m b T ε G dec S (fun _ => p.2) (s p)
  obtain ⟨state,old⟩ := (measurableSchedulerState_iff s).mp measurable_fst
  have after : MeasurableOnlineState t :=
    measurable_onlineStep P n m b T ε G dec S hS _ (fun _ => measurable_snd) s state
  apply (measurableSchedulerState_iff t).mpr ⟨after,?_⟩
  intro i
  let appendAt (p : InteractionState × ℝ) :=
    (s p).outputs.length < (t p).outputs.length ∧ (s p).outputs.length = i
  have test : MeasurableSet {p | appendAt p} :=
    (measurableSet_lt state.yields after.yields).inter (measurableSet_eq_fun state.yields measurable_const)
  let new (p : InteractionState × ℝ) : FrameObservation :=
    ((s p).G,readOutput (s p).machine,(s p).work+1)
  have obs : Measurable new :=
    state.graph.prodMk ((measurable_outputGraph _ state.machine).prodMk (state.work.add_const 1))
  have shape (p : InteractionState × ℝ) :
      observedFrame (t p) i = if appendAt p then new p else observedFrame (s p) i := by
    let checkpoint : Snapshot := ⟨(s p).G,readOutput (s p).machine,(s p).work+1⟩
    have out : (t p).outputs = if (s p).outputs.length < (t p).outputs.length then
        (s p).outputs ++ [checkpoint] else (s p).outputs :=
      step_frames P n m b T ε G dec S (fun _ => p.2) (s p)
    unfold observedFrame
    by_cases longer : (s p).outputs.length < (t p).outputs.length
    · rw [if_pos longer] at out
      conv_lhs => rw [out]
      by_cases oldSlot : i < (s p).outputs.length
      · simp [appendAt,longer,List.getElem?_append_left oldSlot,ne_of_gt oldSlot]
      by_cases same : (s p).outputs.length = i
      · have le : (s p).outputs.length ≤ i := same.le
        rw [List.getElem?_append_right le]
        have hit : i < (t p).outputs.length := same ▸ longer
        simp [appendAt,hit,same,new,checkpoint]
      · have afterEnd : (s p).outputs.length + 1 ≤ i := by omega
        have endAll : ((s p).outputs ++ [checkpoint]).length ≤ i := by simpa using afterEnd
        simp [appendAt,longer,same,List.getElem?_eq_none (by omega : (s p).outputs.length ≤ i),
          List.getElem?_eq_none endAll]
    · rw [if_neg longer] at out
      conv_lhs => rw [out]
      simp [appendAt,longer]
  convert obs.ite test (old i) using 1
  exact funext shape

theorem measurable_pairWeight (n : ℕ) (u v : Fin n) :
    Measurable (fun G : Graph => pairWeights n G u v) := by
  let weight (e : Edge) :=
    if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0
  have unit : Measurable weight := by
    have h₁ : MeasurableSet {e : Edge | e.u = u.val} := measurableSet_eq_fun measurable_edgeU measurable_const
    have h₂ : MeasurableSet {e : Edge | e.u = v.val} := measurableSet_eq_fun measurable_edgeU measurable_const
    have h₃ : MeasurableSet {e : Edge | e.v = u.val} := measurableSet_eq_fun measurable_edgeV measurable_const
    have h₄ : MeasurableSet {e : Edge | e.v = v.val} := measurableSet_eq_fun measurable_edgeV measurable_const
    exact measurable_edgeWeight.ite ((h₁.inter h₄).union (h₃.inter h₂)) measurable_const
  let energy (k : ℕ) (G : Graph) :=
    ∑ j ∈ Finset.range k, weight (G[j]?.getD ⟨0,0,0,0⟩)
  have measurableFixed (k : ℕ) : Measurable (energy k) :=
    Finset.measurable_sum _ fun j _ => unit.comp (measurable_graphRead j)
  have read : Measurable (fun p : ℕ × Graph => energy p.1 p.2) :=
    measurable_from_prod_countable_right measurableFixed
  have eval (G : Graph) : pairWeights n G u v = energy G.length G := by
    induction G with
    | nil => simp [pairWeights,energy]
    | cons e rest ih =>
      simp only [pairWeights,List.map_cons,List.sum_cons,List.length_cons,energy,
        Finset.sum_range_succ',List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at ih ⊢
      rw [ih]
      exact add_comm _ _
  have combined : Measurable (fun G : Graph => energy G.length G) :=
    read.comp (measurable_graphLength.prodMk measurable_id)
  simpa only [← eval] using combined

theorem measurableSet_reweightedFrame (n : ℕ) :
    MeasurableSet {p : Graph × Graph | ReweightedSubgraph n p.1 p.2} := by
  let row (G : Graph) (i : ℕ) := G[i]?.getD ⟨0,0,0,0⟩
  let source (p : Graph × Graph) (j : ℕ) := row p.1 j
  let output (p : Graph × Graph) (i : ℕ) := row p.2 i
  let same (e f : Edge) :=
    e.id = f.id ∧ ((e.u = f.u ∧ e.v = f.v) ∨ (e.u = f.v ∧ e.v = f.u))
  let available (p : Graph × Graph) (i j : ℕ) :=
    j < p.1.length ∧ same (output p i) (source p j)
  let rowOK (p : Graph × Graph) (i : ℕ) :=
    (output p i).u < n ∧ (output p i).v < n ∧ (output p i).u ≠ (output p i).v ∧
      0 ≤ (output p i).weight ∧ ∃ j, available p i j
  have ms (j : ℕ) : Measurable (fun p => source p j) := (measurable_graphRead j).comp measurable_fst
  have mo (i : ℕ) : Measurable (fun p => output p i) := (measurable_graphRead i).comp measurable_snd
  have ml := measurable_graphLength
  have support (i j : ℕ) : MeasurableSet {p | available p i j} := by
    have a := measurable_edgeId.comp (mo i)
    have b := measurable_edgeId.comp (ms j)
    have u := measurable_edgeU.comp (mo i)
    have v := measurable_edgeV.comp (mo i)
    have x := measurable_edgeU.comp (ms j)
    have y := measurable_edgeV.comp (ms j)
    exact (measurableSet_lt measurable_const (ml.comp measurable_fst)).inter
      ((measurableSet_eq_fun a b).inter
        (((measurableSet_eq_fun u x).inter (measurableSet_eq_fun v y)).union
          ((measurableSet_eq_fun u y).inter (measurableSet_eq_fun v x))))
  have good (i : ℕ) : MeasurableSet {p : Graph × Graph | i < p.2.length → rowOK p i} := by
    have u := measurable_edgeU.comp (mo i)
    have v := measurable_edgeV.comp (mo i)
    have w := measurable_edgeWeight.comp (mo i)
    have present : MeasurableSet {p : Graph × Graph | ∃ j, available p i j} := by
      simpa only [Set.setOf_exists] using MeasurableSet.iUnion (support i)
    have rowMeas : MeasurableSet {p | rowOK p i} :=
      (measurableSet_lt u (measurable_const (a := n))).inter
        ((measurableSet_lt v (measurable_const (a := n))).inter
        ((measurableSet_eq_fun u v).compl.inter ((measurableSet_le (measurable_const (a := 0)) w).inter present)))
    convert (measurableSet_lt (measurable_const (a := i)) (ml.comp measurable_snd)).compl.union rowMeas using 1
    ext p
    simp [imp_iff_not_or,Function.comp_def]
  have all : MeasurableSet {p : Graph × Graph | ∀ i, i < p.2.length → rowOK p i} := by
    simpa only [Set.setOf_forall] using MeasurableSet.iInter good
  have ids : MeasurableSet {p : Graph × Graph | (p.2.map Edge.id).Nodup} :=
    (measurable_graphIds.comp measurable_snd) MeasurableSet.of_discrete
  have eq : {p : Graph × Graph | ReweightedSubgraph n p.1 p.2} =
      {p | (p.2.map Edge.id).Nodup} ∩ {p | ∀ i, i < p.2.length → rowOK p i} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,ReweightedSubgraph]
    constructor
    · rintro ⟨distinct, each⟩
      refine ⟨distinct,fun i hi => ?_⟩
      obtain ⟨hu,hv,hne,hw,f,hf,matchEdge⟩ := each p.2[i] (List.getElem_mem hi)
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hf
      refine ⟨?_,?_,?_,?_,j,hj,?_⟩
      all_goals first | simpa [output,row,List.getElem?_eq_getElem hi] using hu |
        simpa [output,row,List.getElem?_eq_getElem hi] using hv |
        simpa [output,row,List.getElem?_eq_getElem hi] using hne |
        simpa [output,row,List.getElem?_eq_getElem hi] using hw |
        simpa [same,output,source,row,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using matchEdge
    · rintro ⟨distinct, each⟩
      refine ⟨distinct,fun e he => ?_⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hu,hv,hne,hw,j,hj,matchEdge⟩ := each i hi
      refine ⟨?_,?_,?_,?_,p.1[j],List.getElem_mem hj,?_⟩
      all_goals first | simpa [output,row,List.getElem?_eq_getElem hi] using hu |
        simpa [output,row,List.getElem?_eq_getElem hi] using hv |
        simpa [output,row,List.getElem?_eq_getElem hi] using hne |
        simpa [output,row,List.getElem?_eq_getElem hi] using hw |
        simpa [same,output,source,row,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using matchEdge
  rw [eq]
  exact ids.inter all

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

theorem measurableSet_schedulerDrawStates (P : OnlineProgram) :
    MeasurableSet (schedulerDrawStates P) := by
  have fields := schedulerState_measurableFields
  have pcs : MeasurableSet {j : ℕ | ∃ r, P[j]? = some (.uniform r)} := MeasurableSet.of_discrete
  exact (measurableSet_eq_fun fields.done measurable_const).inter
    ((measurableSet_eq_fun fields.machine.halted measurable_const).inter (fields.machine.pc pcs))

theorem measurable_schedulerActiveSlot (slots : ℕ) : Measurable (schedulerActiveSlot slots) := by
  let index (j : ℕ) : Fin (slots+1) := if h : j < slots+1 then ⟨j,h⟩ else 0
  exact (measurable_of_countable index).comp (schedulerState_measurableFields.machine.nr 1)

theorem measurable_schedulerEncodedMessage : Measurable schedulerEncodedMessage := by
  let m := schedulerState_measurableFields.machine
  have naturals (j : ℕ) :
      Measurable (fun s : InteractionState => List.ofFn (fun i : Fin j => s.machine.nm (s.machine.nr 19+i.val))) := by
    have reads : Measurable (fun (s : InteractionState) (i : Fin j) => s.machine.nm (s.machine.nr 19+i.val)) :=
      measurable_pi_iff.mpr fun i => measurable_ramLookup (fun s : InteractionState => s.machine.nm)
        (fun s => s.machine.nr 19+i.val) m.nm ((m.nr 19).add_const i.val)
    exact (measurable_of_countable (List.ofFn : (Fin j → ℕ) → List ℕ)).comp reads
  have weight : Measurable (fun s : InteractionState => s.machine.rm (s.machine.nr 20)) :=
    measurable_ramLookup (fun s : InteractionState => s.machine.rm) (fun s => s.machine.nr 20) m.rm (m.nr 20)
  letI : BorelSpace (List ℝ) := ⟨rfl⟩
  have singleton : Measurable (fun w : ℝ => ([w] : List ℝ)) :=
    (List.continuous_cons.comp (continuous_id.prodMk continuous_const)).measurable
  exact ((naturals 2).prodMk measurable_const).ite (measurableSet_eq_fun (m.nr 23) measurable_const)
    (((naturals 4).prodMk (singleton.comp weight)).ite (measurableSet_eq_fun (m.nr 23) measurable_const)
      measurable_const)

theorem measurable_monitorScheduler (slots decomposition piece : ℕ)
    (advance : InteractionState → ℝ → InteractionState)
    (hAdvance : Measurable (Function.uncurry advance)) :
    Measurable (Function.uncurry (monitorScheduler slots decomposition piece advance)) := by
  classical
  let state (p : SchedulerMonitor slots × ℝ) := p.1.1
  let count (p : SchedulerMonitor slots × ℝ) := p.1.2
  let select (p : SchedulerMonitor slots × ℝ) := schedulerActiveSlot slots (state p)
  have stateMeas : Measurable state := measurable_fst.comp measurable_fst
  have counts : Measurable count := measurable_snd.comp measurable_fst
  have selected : Measurable select := (measurable_schedulerActiveSlot slots).comp stateMeas
  have pending (i : Fin (slots+1)) : Measurable (fun p => count p i) := measurable_pi_iff.mp counts i
  have updated : Measurable (fun p => count p (select p)+1) := by
    have dynamic : Measurable (fun q : Fin (slots+1) × (SchedulerMonitor slots × ℝ) =>
        count q.2 q.1) := measurable_from_prod_countable_right pending
    exact (dynamic.comp (selected.prodMk measurable_id)).add_const 1
  have entered : MeasurableSet {p | state p ∈ schedulerPauseEvent decomposition piece} := by
    have pc := schedulerState_measurableFields.machine.pc.comp stateMeas
    exact (measurableSet_eq_fun pc measurable_const).union (measurableSet_eq_fun pc measurable_const)
  refine (hAdvance.comp (stateMeas.prodMk measurable_snd)).prodMk ?_
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun p =>
    (if state p ∈ schedulerPauseEvent decomposition piece then
      Function.update (count p) (select p) (count p (select p)+1) else count p) i)
  simp only [apply_ite (fun counters : Fin (slots+1) → ℕ => counters i),Function.update_apply]
  exact ((updated.ite (measurableSet_eq_fun measurable_const selected) (pending i)).ite entered (pending i))

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

theorem failure_of_successLowerBound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {good : Set α} {m : ℕ} {c : ℝ}
    (meas : MeasurableSet good) (lower : successLowerBound m c ≤ μ good) :
    μ goodᶜ ≤ ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c)) := by
  change ENNReal.ofReal (1-((max 2 m : ℕ) : ℝ)^(-c)) ≤ μ good at lower
  have nonneg : 0 ≤ ((max 2 m : ℕ) : ℝ)^(-c) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [ENNReal.ofReal_sub _ nonneg,ENNReal.ofReal_one] at lower
  apply ENNReal.le_of_add_le_add_left (measure_ne_top μ good)
  rw [measure_add_measure_compl meas,measure_univ]
  exact tsub_le_iff_right.mp lower

theorem separatedActivationTape_own {slots : ℕ} (slot : Fin (slots+1))
    (tape : BucketTape) (rest : Fin slots → BucketTape) :
    (separateActivationTape slot).symm (tape,rest) slot = tape := by
  simp [separateActivationTape]

theorem separatedActivationTape_update {slots : ℕ} (slot : Fin (slots+1))
    (tape defaultTape : BucketTape) (rest : Fin slots → BucketTape) :
    (separateActivationTape slot).symm (tape,rest) =
      Function.update ((separateActivationTape slot).symm (defaultTape,rest)) slot tape := by
  apply funext
  exact (slot.forall_iff_succAbove (P := fun j => (separateActivationTape slot).symm (tape,rest) j =
    Function.update ((separateActivationTape slot).symm (defaultTape,rest)) slot tape j)).mpr
      ⟨by simp [separatedActivationTape_own],fun i => by simp [separateActivationTape]⟩

theorem measurable_schedulerBirthWords : Measurable schedulerBirthWords := by
  let fields := schedulerState_measurableFields.machine
  have fixed (count : ℕ) : Measurable (fun s : InteractionState =>
      List.ofFn (fun i : Fin count => s.machine.nm (s.machine.nr 17+i.val))) := by
    have each (i : Fin count) : Measurable (fun s : InteractionState => s.machine.nm (s.machine.nr 17+i.val)) :=
      measurable_ramLookup (fun s : InteractionState => s.machine.nm) (fun s => s.machine.nr 17+i.val)
        fields.nm ((fields.nr 17).add_const i.val)
    exact (measurable_of_countable (List.ofFn : (Fin count → ℕ) → List ℕ)).comp (measurable_pi_iff.mpr each)
  have read : Measurable (fun p : ℕ × InteractionState =>
      List.ofFn (fun i : Fin p.1 => p.2.machine.nm (p.2.machine.nr 17+i.val))) :=
    measurable_from_prod_countable_right fixed
  exact read.comp ((fields.nr 21).prodMk measurable_id)

theorem unitEdgeWords_unit : ∀ words, UnweightedInput (unitEdgeWords words)
  | [] | [_] | [_,_] => by simp [unitEdgeWords,UnweightedInput]
  | _::_::_::more => by
    intro edge mem
    simp only [unitEdgeWords,List.mem_cons] at mem
    rcases mem with rfl|inside
    · rfl
    · exact unitEdgeWords_unit more _ inside

theorem schedulerBirthGraph_unit (words : List ℕ) : UnweightedInput (schedulerBirthGraph words) :=
  unitEdgeWords_unit (words.drop 3)

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

variable {slots : ℕ}

theorem measurableSet_expanderBirthHit (entry : ℕ) (slot : Fin (slots + 1)) :
    MeasurableSet {p | expanderBirthHit entry slot p} := by
  let fields := schedulerState_measurableFields
  exact (measurableSet_eq_fun (fields.machine.pc.comp measurable_fst) measurable_const).inter
    ((measurableSet_eq_fun (fields.done.comp measurable_fst) measurable_const).inter
      ((measurableSet_eq_fun (fields.machine.halted.comp measurable_fst) measurable_const).inter
        ((measurableSet_eq_fun ((measurable_schedulerActiveSlot slots).comp measurable_fst) measurable_const).inter
          (measurableSet_eq_fun ((measurable_pi_apply slot).comp measurable_snd) measurable_const))))

theorem measurable_expanderBirthState (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (hS : Measurable S) (ticks : ℕ) :
    Measurable (fun tapes : Fin (slots + 1) → BucketTape => expanderBirthState P n m T eps G S tapes ticks) :=
  measurable_routedReadRun (schedulerDrawStates P) (measurableSet_schedulerDrawStates P)
    (schedulerActiveSlot slots) (measurable_schedulerActiveSlot slots)
    (fun s x => onlineStep P n m 0 T eps G true S (fun _ => x) s)
    (measurableSchedulerStep P n m 0 T eps G true S hS) id
    (fun j i => (measurable_pi_apply i).comp (measurable_pi_apply j))
    _ measurable_const ticks

theorem measurable_expanderBirthData (P : OnlineProgram) (n m T entry : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (hS : Measurable S) (slot : Fin (slots + 1)) :
    Measurable (expanderBirthData P n m T entry eps G S slot) := by
  classical
  let run (tapes : Fin (slots + 1) → BucketTape) i := expanderBirthState P n m T eps G S tapes i
  let hit tapes (_ : History) i := expanderBirthHit entry slot (run tapes i)
  let index tapes := replayIndex (hit tapes) ([], [], [])
  have hRun (i : ℕ) : Measurable (fun tapes => run tapes i) :=
    measurable_expanderBirthState P n m T eps G S hS i
  have hIndex : Measurable index :=
    measurable_replayIndexOn hit (fun _ => ([], [], []))
      (fun i => hRun i (measurableSet_expanderBirthHit entry slot))
  have hEval : Measurable (fun p : ℕ × (Fin (slots + 1) → BucketTape) => run p.2 p.1) :=
    measurable_from_prod_countable_right hRun
  have hSelected : Measurable (fun tapes => run tapes (index tapes)) :=
    hEval.comp (hIndex.prodMk measurable_id)
  exact (measurable_const.prodMk (measurable_schedulerBirthWords.comp (measurable_fst.comp hSelected))).ite
    (hSelected (measurableSet_expanderBirthHit entry slot)) measurable_const

theorem expanderBirthData_replace_local (P : OnlineProgram) (n m T entry : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (slot : Fin (slots + 1)) (tapes : Fin (slots + 1) → BucketTape) (replacement : BucketTape) :
    expanderBirthData P n m T entry eps G S slot (Function.update tapes slot replacement) =
      expanderBirthData P n m T entry eps G S slot tapes := by
  classical
  let update := Function.update tapes slot replacement
  let run := expanderBirthState P n m T eps G S tapes
  let run' := expanderBirthState P n m T eps G S update
  have hSame (i : ℕ) (h : (run i).2 slot = 0) : run' i = run i :=
    routedReadRun_before_first_draw (schedulerDrawStates P) (schedulerActiveSlot slots) _
      tapes _ i slot h replacement
  have hReverse (i : ℕ) (h : (run' i).2 slot = 0) : run i = run' i := by
    have back : Function.update update slot (tapes slot) = tapes := by simp [update]
    have he := routedReadRun_before_first_draw (schedulerDrawStates P) (schedulerActiveSlot slots)
      (fun s x => onlineStep P n m 0 T eps G true S (fun _ => x) s) update
      ({G := G}, fun _ => 0) i slot h (tapes slot)
    rw [back] at he
    exact he
  have hitSame (i : ℕ) : expanderBirthHit entry slot (run' i) ↔ expanderBirthHit entry slot (run i) := by
    constructor
    · intro h
      rwa [hReverse i h.2.2.2.2]
    · intro h
      rwa [hSame i h.2.2.2.2]
  let hit' (_ : History) i := expanderBirthHit entry slot (run' i)
  let hit (_ : History) i := expanderBirthHit entry slot (run i)
  have hEq : hit' = hit := funext fun _ => funext fun i => propext (hitSame i)
  let index := replayIndex hit ([], [], [])
  change (if expanderBirthHit entry slot (run' (replayIndex hit' ([], [], []))) then
      (true, schedulerBirthWords (run' (replayIndex hit' ([], [], []))).1) else (false, [])) =
    (if expanderBirthHit entry slot (run index) then (true, schedulerBirthWords (run index).1) else (false, []))
  rw [hEq]
  change (if expanderBirthHit entry slot (run' index) then (true, schedulerBirthWords (run' index).1)
    else (false, [])) = _
  by_cases h : expanderBirthHit entry slot (run index)
  · rw [hSame index h.2.2.2.2]
  · rw [if_neg ((hitSame index).not.mpr h), if_neg h]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderIterateRAM {α : Type*} [MeasurableSpace α]
    (P : List ArithmeticInstruction) (s : α → ArithmeticState) (hS : MeasurableRAM s) (i : ℕ) :
    MeasurableRAM (fun x => (arithmeticStep P)^[i] (s x)) := by
  induction i with
  | zero => exact hS
  | succ i ih =>
      simp only [Function.iterate_succ_apply']
      exact measurableRAM_arithmeticStep P _ ih

theorem measurableSet_expanderScanBuffer {α : Type*} [MeasurableSpace α]
    (s : α → ArithmeticState) (natStart realStart : α → ℕ) (g : α → Graph)
    (hs : MeasurableRAM s) (ha : Measurable natStart) (hr : Measurable realStart)
    (hg : Measurable g) :
    MeasurableSet {x | ExpanderScanBuffer (s x).nm (s x).rm (natStart x) (realStart x) (g x)} := by
  let cell (i : ℕ) (x : α) := ((g x)[i]?).getD ⟨0, 0, 0, 0⟩
  let checked (i : ℕ) : Set α := {x | i < (g x).length}ᶜ ∪
    {x | (s x).nm (natStart x + 3 * i) = (cell i x).id} ∩
    {x | (s x).nm (natStart x + 3 * i + 1) = (cell i x).u} ∩
    {x | (s x).nm (natStart x + 3 * i + 2) = (cell i x).v} ∩
    {x | (s x).rm (realStart x + i) = (cell i x).weight}
  have hCell (i : ℕ) : Measurable (cell i) := (measurable_graphRead i).comp hg
  have hChecked (i : ℕ) : MeasurableSet (checked i) := by
    unfold checked
    have read (k : ℕ) : Measurable (fun x => (s x).nm (natStart x + k)) :=
      measurable_ramLookup _ _ hs.nm (ha.add_const k)
    have readReal : Measurable (fun x => (s x).rm (realStart x + i)) :=
      measurable_ramLookup _ _ hs.rm (hr.add_const i)
    exact (measurableSet_lt measurable_const (measurable_graphLength.comp hg)).compl.union
      (((measurableSet_eq_fun (read (3 * i)) (measurable_edgeId.comp (hCell i))).inter
        (measurableSet_eq_fun (by simpa only [Nat.add_assoc] using read (3 * i + 1))
          (measurable_edgeU.comp (hCell i)))).inter
        (measurableSet_eq_fun (by simpa only [Nat.add_assoc] using read (3 * i + 2))
          (measurable_edgeV.comp (hCell i))) |>.inter
        (measurableSet_eq_fun readReal (measurable_edgeWeight.comp (hCell i))))
  convert MeasurableSet.iInter hChecked using 1
  ext x
  classical
  simp only [Set.mem_setOf_eq, ExpanderScanBuffer, Set.mem_iInter, checked, Set.mem_union,
    Set.mem_compl_iff, Set.mem_inter_iff]
  constructor
  · intro h i
    by_cases hi : i < (g x).length
    · have values := h i hi
      simp only [cell, List.getElem?_eq_getElem hi, Option.getD_some, hi, not_true_eq_false, false_or]
      exact ⟨⟨⟨values.1, values.2.1⟩, values.2.2.1⟩, values.2.2.2⟩
    · exact Or.inl hi
  · intro h i hi
    have values := (h i).resolve_left (not_not.mpr hi)
    simp only [cell, List.getElem?_eq_getElem hi, Option.getD_some] at values
    exact ⟨values.1.1.1, values.1.1.2, values.1.2, values.2⟩

/-- The restart certificate is a measurable property of a child's current
state. In particular the proof does not need a measurable selector for
the coupled reference tape or the sampler invariant. -/
theorem measurableSet_expanderScan_observation {α : Type*} [MeasurableSpace α]
    (r : α → InteractionState) (maxTicks : α → ℕ) (hMax : Measurable maxTicks)
    (hR : MeasurableOnlineState r) :
    MeasurableSet {x |
      let s := r x
      let start := {s.machine with pc := 0}
      let alloc := (arithmeticStep expanderScanAllocateCode)^[14] start
      ∃ ticks ≤ maxTicks x,
        let t := (arithmeticStep expanderRestartScanCode)^[ticks] start
        t.pc = 43 ∧ t.halted = false ∧
        t.nr 25 = alloc.nr 17 + 3 * s.G.length + 3 ∧
        t.nr 26 = alloc.nr 18 + s.G.length + 1 ∧
        ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G} := by
  let start (x : α) := {(r x).machine with pc := 0}
  let alloc (x : α) := (arithmeticStep expanderScanAllocateCode)^[14] (start x)
  let stepped (ticks : ℕ) (x : α) := (arithmeticStep expanderRestartScanCode)^[ticks] (start x)
  have hStart : MeasurableRAM start :=
    ⟨measurable_const, hR.machine.halted, hR.machine.nr, hR.machine.rr, hR.machine.nm, hR.machine.rm⟩
  have hAlloc : MeasurableRAM alloc := expanderIterateRAM _ _ hStart 14
  have hLength := measurable_graphLength.comp hR.graph
  let bounded (ticks : ℕ) := {x | ticks ≤ maxTicks x ∧
    (stepped ticks x).pc = 43 ∧ (stepped ticks x).halted = false ∧
    (stepped ticks x).nr 25 = (alloc x).nr 17 + 3 * (r x).G.length + 3 ∧
    (stepped ticks x).nr 26 = (alloc x).nr 18 + (r x).G.length + 1 ∧
    ExpanderScanBuffer (stepped ticks x).nm (stepped ticks x).rm
      ((alloc x).nr 17 + 3) ((alloc x).nr 18 + 1) (r x).G}
  have hBounded (ticks : ℕ) : MeasurableSet (bounded ticks) := by
    have hStep : MeasurableRAM (stepped ticks) := expanderIterateRAM _ _ hStart _
    exact (measurableSet_le measurable_const hMax).inter
      ((measurableSet_eq_fun hStep.pc measurable_const).inter
        ((measurableSet_eq_fun hStep.halted measurable_const).inter
          ((measurableSet_eq_fun (hStep.nr 25) (((hAlloc.nr 17).add (hLength.const_mul 3)).add_const 3)).inter
            ((measurableSet_eq_fun (hStep.nr 26) (((hAlloc.nr 18).add hLength).add_const 1)).inter
              (measurableSet_expanderScanBuffer _ _ _ _ hStep
                ((hAlloc.nr 17).add_const 3) ((hAlloc.nr 18).add_const 1) hR.graph)))))
  convert MeasurableSet.iUnion hBounded using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, bounded, stepped, alloc, start]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

theorem measurable_yieldBranch {α : Type*} [MeasurableSpace α]
    (n m b T : ℕ) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (s : α → InteractionState) (hs : MeasurableOnlineState s) :
    MeasurableOnlineState (fun x =>
      let q := s x
      let H := readOutput q.machine
      let outs := q.outputs ++ [⟨q.G,H,q.work+1⟩]
      let hist : History :=
        (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
          q.history.2.1 ++ H.map Edge.weight, q.history.2.2)
      let next := {q with
        machine := {q.machine with pc := q.machine.pc+1}
        history := hist
        outputs := outs
        work := q.work+1}
      if T+1 ≤ outs.length then {next with done := true}
      else
        let msg := S x hist
        match deliver n m b dec q.G msg with
        | none => {next with done := true}
        | some G' => {next with
            G := G'
            message := msg
            history := (hist.1 ++ msg.1, hist.2.1 ++ msg.2, hist.2.2)}) := by
  classical
  let outs := fun x => (s x).outputs ++ [⟨(s x).G,readOutput (s x).machine,(s x).work+1⟩]
  let hist : α → History := fun x =>
    let q := s x
    let H := readOutput q.machine
    (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
      q.history.2.1 ++ H.map Edge.weight, q.history.2.2)
  let next := fun x => {s x with
    machine := {(s x).machine with pc := (s x).machine.pc+1}
    history := hist x
    outputs := outs x
    work := (s x).work+1}
  let msg := fun x => S x (hist x)
  let result := fun x => deliveryOutcome n m b dec (s x).G (msg x)
  let rejected := fun x => {next x with done := true}
  let accepted := fun x => {next x with
    G := (result x).2
    message := msg x
    history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)}
  have hHist : Measurable hist := measurable_yieldHistory s hs.machine hs.work hs.history
  have hMsg : Measurable msg := hS.comp (measurable_id.prodMk hHist)
  have hResult : Measurable result := (measurable_deliveryOutcome n m b dec).comp (hs.graph.prodMk hMsg)
  have hNext : MeasurableOnlineState next := by
    have hOut : Measurable (fun x => (outs x).length) := by
      simpa only [outs,List.length_append,List.length_cons,List.length_nil] using hs.yields.add_const 1
    exact ⟨measurableRAM_setPC hs.machine _ (hs.machine.pc.add_const 1),
      hs.graph,hs.message,hHist,hOut,hs.work.add_const 1,hs.done⟩
  have hReject : MeasurableOnlineState rejected :=
    ⟨hNext.machine,hNext.graph,hNext.message,hNext.history,hNext.yields,hNext.work,measurable_const⟩
  have hAccept : MeasurableOnlineState accepted := by
    have hNatAppend : Measurable (fun p : List ℕ × List ℕ => p.1 ++ p.2) :=
      (continuous_of_discreteTopology : Continuous (fun p : List ℕ × List ℕ => p.1 ++ p.2)).measurable
    have hn := hNatAppend.comp ((measurable_fst.comp hHist).prodMk (measurable_fst.comp hMsg))
    have hr := measurable_realListAppend _ _ (measurable_fst.comp (measurable_snd.comp hHist))
      (measurable_snd.comp hMsg)
    have hu := hn.prodMk (hr.prodMk (measurable_snd.comp (measurable_snd.comp hHist)))
    exact ⟨hNext.machine,measurable_snd.comp hResult,hMsg,hu,hNext.yields,hNext.work,hNext.done⟩
  change MeasurableOnlineState (fun x =>
    if T+1 ≤ (outs x).length then rejected x
    else
      match deliver n m b dec (s x).G (msg x) with
      | none => rejected x
      | some H =>
        {next x with
          G := H
          message := msg x
          history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)})
  apply measurableOnlineState_ite rejected _ hReject _
    (measurableSet_le measurable_const hNext.yields)
  have hEq : (fun x => match deliver n m b dec (s x).G (msg x) with
    | none => rejected x
    | some H => {next x with
        G := H
        message := msg x
        history := ((hist x).1 ++ (msg x).1,(hist x).2.1 ++ (msg x).2,(hist x).2.2)}) =
      fun x => if (result x).1 = true then accepted x else rejected x := by
    funext x
    cases he : deliver n m b dec (s x).G (msg x) <;> simp [result,deliveryOutcome,accepted,he]
  rw [hEq]
  exact measurableOnlineState_ite accepted rejected hAccept hReject
    (measurableSet_eq_fun (measurable_fst.comp hResult) measurable_const)

theorem measurable_onlineStep_family {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i))
    (s : α → InteractionState) (hs : MeasurableOnlineState s) :
    MeasurableOnlineState (fun x => onlineStep P n m b T ε G dec (S x) (ω x) (s x)) := by
  classical
  let atPC := fun (k : ℕ) x => {s x with machine := {(s x).machine with pc := k}}
  let execAt := fun (k : ℕ) x => onlineStep P n m b T ε G dec (S x) (ω x) (atPC k x)
  have fixed (k : ℕ) : MeasurableOnlineState (execAt k) := by
    have hx : MeasurableOnlineState (atPC k) :=
      ⟨measurableRAM_setPC hs.machine _ measurable_const, hs.graph,hs.message,hs.history,
        hs.yields,hs.work,hs.done⟩
    have hn := measurableRAM_setPC hx.machine (fun _ => k+1) measurable_const
    have hw := hs.work.add_const 1
    have idle : MeasurableSet {x : α | (s x).done = true ∨ (s x).machine.halted = true} :=
      (measurableSet_eq_fun hs.done measurable_const).union
        (measurableSet_eq_fun hs.machine.halted measurable_const)
    unfold execAt onlineStep
    apply measurableOnlineState_ite _ _ hx _ idle
    dsimp only [atPC]
    cases he : P[k]? with
    | none =>
      exact ⟨⟨measurable_const,measurable_const,hs.machine.nr,hs.machine.rr,hs.machine.nm,hs.machine.rm⟩,
        hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
    | some op =>
      cases op with
      | core ins =>
        exact ⟨measurableRAM_arithmeticStep _ _ hx.machine,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | inputNat d a =>
        have h : Measurable (fun x => ((initialNatInput n m G)[(s x).machine.nr a]?).getD 0) :=
          (measurable_from_nat : Measurable (fun i => ((initialNatInput n m G)[i]?).getD 0)).comp (hs.machine.nr a)
        exact ⟨measurableRAM_setNat hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | inputReal d a =>
        have h : Measurable (fun x => ((initialRealInput ε G)[(s x).machine.nr a]?).getD (0 : ℝ)) :=
          (measurable_from_nat : Measurable (fun i => ((initialRealInput ε G)[i]?).getD (0 : ℝ))).comp
            (hs.machine.nr a)
        exact ⟨measurableRAM_setReal hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | updateNat d a =>
        have h : Measurable (fun x => (s x).message.1[(s x).machine.nr a]?.getD 0) :=
          measurable_ramLookup (fun x i => (s x).message.1[i]?.getD 0) _
            (fun i => (continuous_listRead 0 i).measurable.comp (measurable_fst.comp hs.message))
            (hs.machine.nr a)
        exact ⟨measurableRAM_setNat hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | updateReal d a =>
        have h := measurable_realListRead _ _ (measurable_snd.comp hs.message) (hs.machine.nr a)
        exact ⟨measurableRAM_setReal hn _ _ h,hs.graph,hs.message,hs.history,hs.yields,hw,hs.done⟩
      | uniform d =>
        let draws := fun x => (s x).history.2.2
        let value := fun x => ω x (draws x).length
        have hdraws : Measurable draws := measurable_snd.comp (measurable_snd.comp hs.history)
        have hvalue : Measurable value :=
          measurable_ramLookup ω _ hω (measurable_realListLength.comp hdraws)
        have hsingle : Measurable (fun x : ℝ => ([x] : List ℝ)) :=
          (List.continuous_cons.comp (continuous_id.prodMk continuous_const)).measurable
        have ht := measurable_realListAppend draws (fun x => [value x]) hdraws (hsingle.comp hvalue)
        have hhist := (measurable_fst.comp hs.history).prodMk
          ((measurable_fst.comp (measurable_snd.comp hs.history)).prodMk ht)
        exact ⟨measurableRAM_setReal hn _ _ hvalue,hs.graph,hs.message,hhist,hs.yields,hw,hs.done⟩
      | yield => exact measurable_yieldBranch n m b T dec S hS (atPC k) hx
  exact measurableOnlineState_select execAt (fun x => (s x).machine.pc) fixed hs.machine.pc

theorem measurableSchedulerStep_family {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (s : α → InteractionState) (hs : Measurable s) :
    Measurable (fun p => onlineStep P n m b T ε G dec (S p) (ω p) (s p)) := by
  classical
  let t (p : α) := onlineStep P n m b T ε G dec (S p) (ω p) (s p)
  obtain ⟨state,old⟩ := (measurableSchedulerState_iff s).mp hs
  have after : MeasurableOnlineState t :=
    measurable_onlineStep_family P n m b T ε G dec S hS ω hω s state
  apply (measurableSchedulerState_iff t).mpr ⟨after,?_⟩
  intro i
  let appendAt (p : α) :=
    (s p).outputs.length < (t p).outputs.length ∧ (s p).outputs.length = i
  have test : MeasurableSet {p | appendAt p} :=
    (measurableSet_lt state.yields after.yields).inter (measurableSet_eq_fun state.yields measurable_const)
  let new (p : α) : FrameObservation :=
    ((s p).G,readOutput (s p).machine,(s p).work+1)
  have obs : Measurable new :=
    state.graph.prodMk ((measurable_outputGraph _ state.machine).prodMk (state.work.add_const 1))
  have shape (p : α) :
      observedFrame (t p) i = if appendAt p then new p else observedFrame (s p) i := by
    let checkpoint : Snapshot := ⟨(s p).G,readOutput (s p).machine,(s p).work+1⟩
    have out : (t p).outputs = if (s p).outputs.length < (t p).outputs.length then
        (s p).outputs ++ [checkpoint] else (s p).outputs :=
      step_frames P n m b T ε G dec (S p) (ω p) (s p)
    unfold observedFrame
    by_cases longer : (s p).outputs.length < (t p).outputs.length
    · rw [if_pos longer] at out
      conv_lhs => rw [out]
      by_cases oldSlot : i < (s p).outputs.length
      · simp [appendAt,longer,List.getElem?_append_left oldSlot,ne_of_gt oldSlot]
      by_cases same : (s p).outputs.length = i
      · have le : (s p).outputs.length ≤ i := same.le
        rw [List.getElem?_append_right le]
        have hit : i < (t p).outputs.length := same ▸ longer
        simp [appendAt,hit,same,new,checkpoint]
      · have afterEnd : (s p).outputs.length + 1 ≤ i := by omega
        have endAll : ((s p).outputs ++ [checkpoint]).length ≤ i := by simpa using afterEnd
        simp [appendAt,longer,same,List.getElem?_eq_none (by omega : (s p).outputs.length ≤ i),
          List.getElem?_eq_none endAll]
    · rw [if_neg longer] at out
      conv_lhs => rw [out]
      simp [appendAt,longer]
  convert obs.ite test (old i) using 1
  exact funext shape

theorem measurableSchedulerInteraction_family {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i)) (k : ℕ) :
    Measurable (fun p => interaction P n m b T ε G dec (S p) (ω p) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simpa only [interaction,Function.iterate_succ_apply'] using
      measurableSchedulerStep_family P n m b T ε G dec S hS ω hω _ ih

theorem measurableSet_additiveError (n : ℕ) (bound : ℝ) :
    MeasurableSet {p : Graph × Graph | opNorm (laplacian n p.2 - laplacian n p.1) ≤ bound} := by
  let W := Fin n → Fin n → ℝ
  let L : W → W := SpectralSparsify.Sampling.lapMat
  have lap : Continuous L := by
    apply continuous_pi
    intro u
    apply continuous_pi
    intro v
    have entry (z : Fin n) : Continuous (fun A : W => A u z) :=
      (continuous_apply z).comp (continuous_apply u)
    by_cases eq : u = v
    · subst v
      have diagonal (A : W) : L A u u = (∑ z, A u z) - A u u := by
        simp [L,SpectralSparsify.Sampling.lapMat,SpectralSparsify.Sampling.degMat,
          SpectralSparsify.Sampling.adjMat,SpectralSparsify.Sampling.wDegree,Matrix.of_apply]
      simp only [diagonal]
      exact (continuous_finsetSum Finset.univ (fun i _ => entry i)).sub (entry u)
    · have offDiagonal (A : W) : L A u v = -A u v := by
        simp [L,SpectralSparsify.Sampling.lapMat,SpectralSparsify.Sampling.degMat,
          SpectralSparsify.Sampling.adjMat,Matrix.of_apply,eq]
      simp only [offDiagonal]
      exact (entry v).neg
  let operator : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have ofContinuous : Continuous (Matrix.of : W → Matrix (Fin n) (Fin n) ℝ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply j).comp (continuous_apply i)
  have norm : Continuous (fun A : W => opNorm A) :=
    operator.continuous_of_finiteDimensional.norm.comp ofContinuous
  have weights : Measurable (fun G : Graph => (pairWeights n G : W)) :=
    measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun v => measurable_pairWeight n u v
  let graphLap : Graph → W := fun G => laplacian n G
  have fromGraph : Measurable graphLap := lap.measurable.comp weights
  exact measurableSet_le (norm.measurable.comp ((fromGraph.comp measurable_snd).sub
    (fromGraph.comp measurable_fst))) measurable_const

noncomputable def observedSuccessEvent (B : ResourceBounds) (n m : ℕ) (ε : ℝ)
    (finished : Set InteractionState) (accuracy : Set (Graph × Graph)) : Set InteractionState :=
  {s | s ∈ finished ∧ 0 < s.outputs.length ∧
    ((observedFrame s 0).2.2 : ℝ) ≤ initBudget B n m ε ∧
    ∀ i, i < s.outputs.length → let f := observedFrame s i
      ReweightedSubgraph n f.1 f.2.1 ∧ (f.1,f.2.1) ∈ accuracy ∧
        (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
        (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε}

theorem measurableSet_observedSuccessEvent (B : ResourceBounds) (n m : ℕ) (ε : ℝ)
    (finished : Set InteractionState) (accuracy : Set (Graph × Graph))
    (inactive : MeasurableSet finished) (accurate : MeasurableSet accuracy) :
    MeasurableSet (observedSuccessEvent B n m ε finished accuracy) := by
  obtain ⟨state,observations⟩ := (measurableSchedulerState_iff id).mp measurable_id
  have natWork (i : ℕ) : Measurable (fun s => ((observedFrame s i).2.2 : ℝ)) :=
    (measurable_from_nat : Measurable (fun x : ℕ => (x : ℝ))).comp
      (measurable_snd.comp (measurable_snd.comp (observations i)))
  have frame (i : ℕ) : MeasurableSet {s : InteractionState | i < s.outputs.length →
      let f := observedFrame s i
      ReweightedSubgraph n f.1 f.2.1 ∧ (f.1,f.2.1) ∈ accuracy ∧
        (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
        (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε} := by
    have outputs := measurable_fst.comp (measurable_snd.comp (observations i))
    have pair := (measurable_fst.comp (observations i)).prodMk outputs
    have size : Measurable (fun s => ((observedFrame s i).2.1.length : ℝ)) :=
      (measurable_from_nat : Measurable (fun x : ℕ => (x : ℝ))).comp (measurable_graphLength.comp outputs)
    have allChecks : MeasurableSet {s : InteractionState | let f := observedFrame s i
        ReweightedSubgraph n f.1 f.2.1 ∧ (f.1,f.2.1) ∈ accuracy ∧
          (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
          (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε} := by
      convert (pair (measurableSet_reweightedFrame n)).inter
          ((pair accurate).inter
            ((measurableSet_le size (measurable_const (a := sizeBudget B n m ε))).inter
              (measurableSet_le ((natWork i).sub (natWork 0)) (measurable_const (a := updateBudget B m i ε))))) using 1
      ext s
      simp [Function.comp_def,Pi.sub_apply] <;> tauto
    convert (measurableSet_lt (measurable_const (a := i)) state.yields).compl.union allChecks using 1
    ext s
    simp [imp_iff_not_or]
  let good (i : ℕ) (s : InteractionState) :=
    i < s.outputs.length → let f := observedFrame s i
      ReweightedSubgraph n f.1 f.2.1 ∧ (f.1,f.2.1) ∈ accuracy ∧
        (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
        (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε
  have allFrames : MeasurableSet {s : InteractionState | ∀ i, good i s} := by
    have h : {s : InteractionState | ∀ i, good i s} = ⋂ i, {s | good i s} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [h]
    exact MeasurableSet.iInter frame
  exact inactive.inter ((measurableSet_lt measurable_const state.yields).inter
    ((measurableSet_le (natWork 0) measurable_const).inter allFrames))

theorem measurableSet_successful_family {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (B : ResourceBounds) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (accuracy : Set (Graph × Graph)) (accurate : MeasurableSet accuracy) :
    MeasurableSet {x | Successful P B n m b T ε G dec (S x) (fun H H' => (H,H') ∈ accuracy) (ω x)} := by
  let finished : Set InteractionState := {s | s.done = true}
  let run k x := interaction P n m b T ε G dec (S x) (ω x) k
  let event := observedSuccessEvent B n m ε finished accuracy
  have common : MeasurableSet event := measurableSet_observedSuccessEvent B n m ε finished accuracy
    (measurableSet_eq_fun schedulerState_measurableFields.done measurable_const) accurate
  have form (s : InteractionState) :
      (s.done = true ∧ ∃ first rest, s.outputs = first::rest ∧ (first.work : ℝ) ≤ initBudget B n m ε ∧
        ∀ j (o : Snapshot), s.outputs[j]? = some o → ReweightedSubgraph n o.G o.H ∧
          (o.G,o.H) ∈ accuracy ∧ (o.H.length : ℝ) ≤ sizeBudget B n m ε ∧
          (o.work : ℝ) - first.work ≤ updateBudget B m j ε) ↔ s ∈ event := by
    cases eq : s.outputs with
    | nil => simp [event,observedSuccessEvent,eq]
    | cons first rest =>
      have head : observedFrame s 0 = (first.G,first.H,first.work) := by simp [observedFrame,eq]
      simp only [event,observedSuccessEvent,finished,Set.mem_setOf_eq,List.cons.injEq,and_assoc,
        head,eq,List.length_cons,Nat.zero_lt_succ,true_and]
      apply and_congr_right; intro _
      constructor
      · rintro ⟨first',rest',rfl,rfl,work,all⟩
        refine ⟨work,fun i present => ?_⟩
        have hi : i < s.outputs.length := by rw [eq]; exact present
        have read : s.outputs[i]? = some s.outputs[i] := List.getElem?_eq_getElem hi
        simpa [observedFrame,read,head] using all i _ (by simpa [eq] using read)
      · rintro ⟨work,all⟩
        refine ⟨first,rest,rfl,rfl,work,fun i o seen => ?_⟩
        have get : s.outputs[i]? = some o := by simpa [eq] using seen
        have hi := (List.getElem?_eq_some_iff.mp get).1
        simpa [observedFrame,get,head] using all i (by simpa [eq] using hi)
  have events : {x | Successful P B n m b T ε G dec (S x) (fun H H' => (H,H') ∈ accuracy) (ω x)} =
      ⋃ k, run k ⁻¹' event := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_preimage,Successful]
    exact exists_congr (fun k => form (run k x))
  rw [events]
  exact MeasurableSet.iUnion fun k => (measurableSchedulerInteraction_family P n m b T ε G dec S hS ω hω k) common

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem measurableSet_expanderSamplerScans_family {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m T : ℕ) (eta : ℝ) (G : Graph)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (tape : α → BucketTape) (hTape : ∀ i, Measurable (fun x => tape x i)) :
    MeasurableSet {x | ExpanderSamplerScans P n m T eta G (S x) (tape x)} := by
  let r (i : ℕ) (x : α) := interaction P n m 0 T eta G true (S x) (tape x) i
  have hR (i : ℕ) : MeasurableOnlineState (r i) :=
    ((measurableSchedulerState_iff (r i)).mp
      (measurableSchedulerInteraction_family P n m 0 T eta G true S hS tape hTape i)).1
  let ready (i : ℕ) : Set α := {x | (r i x).done = false ∧ (r i x).machine.halted = false ∧
    P[(r i x).machine.pc]? = some .yield}
  have hReady (i : ℕ) : MeasurableSet (ready i) := by
    have atYield : MeasurableSet {p : ℕ | P[p]? = some .yield} := MeasurableSet.of_discrete
    exact (measurableSet_eq_fun (hR i).done measurable_const).inter
      ((measurableSet_eq_fun (hR i).machine.halted measurable_const).inter
        ((hR i).machine.pc atYield))
  let scanned (i : ℕ) : Set α := {x | (r i x).machine.pc = 1270 ∧
    let s := r i x
    let start := {s.machine with pc := 0}
    let alloc := (arithmeticStep expanderScanAllocateCode)^[14] start
    ∃ ticks ≤ 29 * G.length + 15,
      let t := (arithmeticStep expanderRestartScanCode)^[ticks] start
      t.pc = 43 ∧ t.halted = false ∧
        t.nr 25 = alloc.nr 17 + 3 + 3 * s.G.length ∧
        t.nr 26 = alloc.nr 18 + 1 + s.G.length ∧
        ExpanderScanBuffer t.nm t.rm (alloc.nr 17 + 3) (alloc.nr 18 + 1) s.G}
  have hScanned (i : ℕ) : MeasurableSet (scanned i) := by
    have address := measurableSet_eq_fun (hR i).machine.pc (measurable_const (a := (1270 : ℕ)))
    simpa only [scanned, Set.setOf_and, Nat.add_right_comm] using address.inter
      (measurableSet_expanderScan_observation (r i) (fun _ => 29 * G.length + 15) measurable_const (hR i))
  let finished (stop : ℕ) : Set α := {x | (r stop x).done = true} ∩
    ⋂ i : Fin stop, ((ready (i : ℕ))ᶜ ∪ scanned (i : ℕ))
  have hFinished (stop : ℕ) : MeasurableSet (finished stop) :=
    (measurableSet_eq_fun (hR stop).done measurable_const).inter
      (MeasurableSet.iInter fun i => (hReady i).compl.union (hScanned i))
  convert MeasurableSet.iUnion hFinished using 1
  ext x
  classical
  simp only [Set.mem_setOf_eq, ExpanderSamplerScans, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, finished]
  constructor
  · rintro ⟨stop, hDone, hEach⟩
    refine ⟨stop, hDone, ?_⟩
    intro i
    by_cases h : x ∈ ready (i : ℕ)
    · exact Or.inr (hEach i i.isLt h.1 h.2.1 h.2.2)
    · exact Or.inl h
  · rintro ⟨stop, hDone, hEach⟩
    refine ⟨stop, hDone, ?_⟩
    intro i hi hDone' hLive hYield
    exact (hEach ⟨i, hi⟩).resolve_left (fun no => no ⟨hDone', hLive, hYield⟩)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem laplacian_eq_of_perm (n : ℕ) {G H : Graph} (h : G.Perm H) :
    laplacian n G = laplacian n H := by
  unfold laplacian
  congr 1
  funext u v
  exact (h.map _).sum_eq

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

theorem capacity_lt_two_pow_bits (capacity : ℕ) : capacity < 2 ^ capacityBits capacity := by
  by_cases h : capacity = 0
  · simp [h, capacityBits]
  · exact (Nat.log2_lt h).mp (by simp [capacityBits, h])

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

theorem birth_capacity_confidence_scale (globalM birthM : ℕ) :
    max 2 globalM ≤ (max 2 birthM)^capacityBits (max 2 globalM) :=
  (capacity_lt_two_pow_bits _).le.trans (Nat.pow_le_pow_left (le_max_left 2 birthM) _)

theorem two_le_outerBits (m : ℕ) : 2 ≤ capacityBits (max 2 m) := by
  have nonzero : max 2 m ≠ 0 := by omega
  have log : 1 ≤ (max 2 m).log2 := (Nat.le_log2 nonzero).mpr (by omega)
  unfold capacityBits
  rw [if_neg nonzero]
  omega

theorem rescaled_birth_sampling (K globalM birthM : ℕ) (η Δ : ℝ) :
    let b := capacityBits (max 2 globalM)
    let l := capacityBits (max 2 birthM)
    let reference := 2^(b*l-1)
    max (max 2 globalM) (max 2 birthM) ≤ reference ∧
      budgetSamplingRate (K*b^2) birthM η Δ = budgetSamplingRate K reference η Δ := by
  let b := capacityBits (max 2 globalM)
  let l := capacityBits (max 2 birthM)
  let reference : ℕ := 2^(b*l-1)
  have hb : 2 ≤ b := two_le_outerBits globalM
  have hl : 2 ≤ l := two_le_outerBits birthM
  have lef := Nat.mul_le_mul_left b hl
  have rig := Nat.mul_le_mul_right l hb
  have globalCap : max 2 globalM ≤ reference :=
    (capacity_lt_two_pow_bits _).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
      change b ≤ b*l-1
      omega))
  have birth : max 2 birthM ≤ reference :=
    (capacity_lt_two_pow_bits _).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
      change l ≤ b*l-1
      omega))
  refine ⟨max_le globalCap birth,?_⟩
  have inflated : 1+(max 2 reference).log2 = b*l := by
    rw [max_eq_right ((le_max_left 2 globalM).trans globalCap)]
    simp only [reference,Nat.log2_two_pow]
    omega
  have localScale : 1+(max 2 birthM).log2 = l := by
    simp [l,capacityBits,show max 2 birthM ≠ 0 by omega,Nat.add_comm]
  have inflatedReal : 1+((max 2 reference).log2 : ℝ) = (b : ℝ)*l := by exact_mod_cast inflated
  have localReal : 1+((max 2 birthM).log2 : ℝ) = (l : ℝ) := by exact_mod_cast localScale
  change budgetSamplingRate (K*b^2) birthM η Δ = budgetSamplingRate K reference η Δ
  unfold budgetSamplingRate
  rw [inflatedReal,localReal,Nat.cast_mul,Nat.cast_pow]
  congr 1
  ring

theorem budgetReferenceGood_same_rate (K₁ K₂ n m₁ m₂ T : ℕ)
    (η : ℝ) (G : Graph) (S : Strategy) (Q : Graph → Graph → Prop)
    (same : budgetSamplingRate K₁ m₁ η (initialMaxDegree n G) =
      budgetSamplingRate K₂ m₂ η (initialMaxDegree n G)) :
    budgetReferenceGood K₁ n m₁ T η G S Q = budgetReferenceGood K₂ n m₂ T η G S Q := by
  have path (ω : ℕ → ℝ) (i : ℕ) :
      budgetRefreshRun K₁ m₁ n G η T false S ω i =
        budgetRefreshRun K₂ m₂ n G η T false S ω i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [budgetRefreshRun,ih,budgetRefreshStep,same]
  ext ω
  simp only [budgetReferenceGood,Set.mem_setOf_eq,same,path]

theorem referenceAccuracy_at_birth_capacity (K h : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (referenceAccuracy : ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c))
    (n globalM birthM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (pos : 0 < η) (small : η < 1/2) (valid : ValidGraph n G) (cap : G.length ≤ birthM)
    (unit : UnweightedInput G) (horizon : T ≤ (n+birthM+2)^h) (hS : Measurable S) :
    let b := capacityBits (max 2 globalM)
    continuousTapeLaw (budgetReferenceGood (K*b^2) n birthM T η G S (fun live H =>
      opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf globalM c) := by
  let b := capacityBits (max 2 globalM)
  let reference := 2^(b*capacityBits (max 2 birthM)-1)
  let Q live H := opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G
  have ⟨range,rate⟩ := rescaled_birth_sampling K globalM birthM η (initialMaxDegree n G)
  change _ ≤ reference at range
  have localCap : birthM ≤ reference := le_trans (le_max_right 2 birthM) (le_trans (le_max_right _ _) range)
  have globalCap : max 2 globalM ≤ max 2 reference := (le_trans (le_max_left _ _) range).trans (le_max_right _ _)
  have same := budgetReferenceGood_same_rate (K*b^2) K n birthM reference T η G S Q rate
  have count : T ≤ (n+reference+2)^h := horizon.trans (Nat.pow_le_pow_left (by omega) _)
  change continuousTapeLaw (budgetReferenceGood (K*b^2) n birthM T η G S Q)ᶜ ≤ _
  rw [same]
  apply (referenceAccuracy n reference T η G S pos small valid (cap.trans localCap) unit count hS).trans
  apply ENNReal.ofReal_le_ofReal
  unfold budgetFailureHalf
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast (show 0 < max 2 globalM by omega))
    (by exact_mod_cast globalCap) (neg_nonpos.mpr hc)

theorem birth_transfer_failure_le (globalM birthM : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    budgetFailureHalf birthM ((capacityBits (max 2 globalM) : ℝ)*c) ≤ budgetFailureHalf globalM c := by
  let b := capacityBits (max 2 globalM)
  have bound : ((max 2 globalM : ℕ) : ℝ) ≤ ((max 2 birthM : ℕ) : ℝ)^b := by
    exact_mod_cast birth_capacity_confidence_scale globalM birthM
  unfold budgetFailureHalf
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change ((max 2 birthM : ℕ) : ℝ)^(-((b : ℝ)*c)) ≤ ((max 2 globalM : ℕ) : ℝ)^(-c)
  rw [show -((b : ℝ)*c) = (b : ℝ)*(-c) by ring, Real.rpow_mul (Nat.cast_nonneg _) _ _,Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast (show 0 < max 2 globalM by omega)) bound (neg_nonpos.mpr hc)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem measurableSet_expanderBirthRestartSuccess {α : Type*} [MeasurableSpace α]
    (K m : ℕ) (confidence eta : ℝ) (words : List ℕ)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (tape : α → BucketTape) (hTape : ∀ i, Measurable (fun x => tape x i)) :
    MeasurableSet {x | expanderBirthRestartSuccess K m confidence eta words (S x) (tape x)} := by
  let G := schedulerBirthGraph words
  let n := words.headD 0
  let strength := K * (capacityBits (max 2 m)) ^ 2
  have hAccuracy : MeasurableSet {x | sampledBirthSuccess K m confidence eta words (S x) (tape x)} := by
    unfold sampledBirthSuccess
    exact measurableSet_successful_family _ _ _ _ _ _ _ _ true S hS tape hTape _
      (measurableSet_additiveError _ _)
  have hScan := measurableSet_expanderSamplerScans_family (sampledRefreshProgram strength)
    n G.length G.length eta G S hS tape hTape
  change MeasurableSet {x | sampledBirthSuccess K m confidence eta words (S x) (tape x) ∧
    ((n < G.length ∧ budgetSamplingRate strength G.length eta (initialMaxDegree n G) ≠ 1) →
      ExpanderSamplerScans (sampledRefreshProgram strength) n G.length G.length eta G (S x) (tape x))}
  by_cases hSample : n < G.length ∧ budgetSamplingRate strength G.length eta (initialMaxDegree n G) ≠ 1
  · convert hAccuracy.inter hScan using 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, h.2 hSample⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  · simpa only [hSample, false_implies, and_true] using hAccuracy

theorem expanderBirthRestart_failure (K m : ℕ) (confidence eta : ℝ) (words : List ℕ) (S : Strategy)
    (hK : 1 ≤ K) (hConf : 0 ≤ confidence) (hEta : 0 < eta) (hSmall : eta < 1 / 2)
    (hValid : ValidGraph (words.headD 0) (schedulerBirthGraph words)) (hS : Measurable S)
    (hReference : ∀ (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy),
      0 < eps → eps < 1 / 2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n + m + 2) ^ 1 → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T eps G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ eps * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m confidence)) :
    continuousTapeLaw {tape | expanderBirthRestartSuccess K m confidence eta words S tape}ᶜ ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-confidence)) := by
  let G := schedulerBirthGraph words
  let n := words.headD 0
  let bits := capacityBits (max 2 m)
  let strength := K * bits ^ 2
  let Q live H := opNorm (laplacian n H - laplacian n live) ≤ eta * initialMaxDegree n G
  have hUnit : UnweightedInput G := schedulerBirthGraph_unit words
  have hHorizon : G.length ≤ (n + G.length + 2) ^ 1 := by simp <;> omega
  have hPositive : 1 ≤ strength := by
    have hBits : 0 < bits := by simp [bits, capacityBits, show max 2 m ≠ 0 by omega]
    exact Nat.mul_pos (by omega) (pow_pos hBits _)
  change continuousTapeLaw
    {tape | sampledBirthSuccess K m confidence eta words S tape ∧
      ((n < G.length ∧ budgetSamplingRate strength G.length eta (initialMaxDegree n G) ≠ 1) →
        ExpanderSamplerScans (sampledRefreshProgram strength) n G.length G.length eta G S tape)}ᶜ ≤ _
  by_cases casesSample : n < G.length ∧
      budgetSamplingRate strength G.length eta (initialMaxDegree n G) ≠ 1
  · obtain ⟨S', hS', transfer⟩ := expanderSampled_restart_transfer strength n G.length G.length
      ((bits : ℝ) * confidence) eta G S hPositive hEta hSmall hValid le_rfl hUnit hS
      casesSample.1 casesSample.2
    have hPerm : ∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H' := by
      intro live live' H H' hLive hH
      unfold Q
      rw [laplacian_eq_of_perm n hLive, laplacian_eq_of_perm n hH]
      exact id
    have bound := (transfer Q hPerm).trans (add_le_add
      (referenceAccuracy_at_birth_capacity K 1 confidence hConf hReference n m G.length G.length eta
        G S' hEta hSmall hValid le_rfl hUnit hHorizon hS')
      (ENNReal.ofReal_le_ofReal (birth_transfer_failure_le m G.length confidence hConf)))
    have hHalf : ENNReal.ofReal (budgetFailureHalf m confidence) + ENNReal.ofReal (budgetFailureHalf m confidence) =
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-confidence)) := by
      have nonneg : 0 ≤ ((max 2 m : ℕ) : ℝ) ^ (-confidence) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [← ENNReal.ofReal_add (by exact div_nonneg nonneg (by norm_num))
        (by exact div_nonneg nonneg (by norm_num))]
      congr 1
      change Real.rpow (max 2 m : ℕ) (-confidence) / 2 + Real.rpow (max 2 m : ℕ) (-confidence) / 2 =
        Real.rpow (max 2 m : ℕ) (-confidence)
      ring
    have event :
        {tape | sampledBirthSuccess K m confidence eta words S tape ∧
          ((n < G.length ∧ budgetSamplingRate strength G.length eta (initialMaxDegree n G) ≠ 1) →
            ExpanderSamplerScans (sampledRefreshProgram strength) n G.length G.length eta G S tape)} =
        {tape | sampledBirthSuccess K m confidence eta words S tape ∧
          ExpanderSamplerScans (sampledRefreshProgram strength) n G.length G.length eta G S tape} := by
      ext tape
      simp only [Set.mem_setOf_eq]
      exact ⟨fun h => ⟨h.1, h.2 casesSample⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    rw [event]
    exact bound.trans_eq hHalf
  · have exactBranch : G.length ≤ n ∨
        budgetSamplingRate strength G.length eta (initialMaxDegree n G) = 1 := by
      by_cases dense : n < G.length
      · right
        by_contra rate
        exact casesSample ⟨dense, rate⟩
      · exact Or.inl (Nat.le_of_not_gt dense)
    have nonnegative : 0 ≤ initialMaxDegree n G := by
      have leFold (d : ℝ) (xs : List ℝ) : d ≤ xs.foldl max d := by
        induction xs generalizing d with
        | nil => exact le_rfl
        | cons x xs ih => exact (le_max_left d x).trans (ih _)
      exact leFold 0 _
    have exactQ (live H : Graph) (same : H.Perm live) : Q live H := by
      unfold Q
      rw [laplacian_eq_of_perm n same, sub_self, opNorm]
      simpa using mul_nonneg hEta.le nonnegative
    have succeeds (tape : BucketTape) :
        sampledBirthSuccess K m confidence eta words S tape := by
      exact RAMImplementation.ram_exact_execution strength n G.length G.length eta
        ((bits : ℝ) * confidence) G S tape hPositive hValid le_rfl hUnit hEta hSmall
        exactBranch Q exactQ
    have none : {tape | sampledBirthSuccess K m confidence eta words S tape ∧
        ((n < G.length ∧ budgetSamplingRate strength G.length eta (initialMaxDegree n G) ≠ 1) →
          ExpanderSamplerScans (sampledRefreshProgram strength) n G.length G.length eta G S tape)}ᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro tape failure
      exact failure ⟨succeeds tape, fun sampled => (casesSample sampled).elim⟩
    rw [none, measure_empty]
    exact bot_le

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

theorem measurable_expanderInducedStrategy_family {α : Type*} [MeasurableSpace α]
    (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : α → Fin (slots+1) → BucketTape) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (slot : Fin (slots+1)) (hist : α → History) (hHist : Measurable hist) :
    Measurable (fun x => expanderInducedStrategy slots decomposition piece resume P n m T ε G S
      (tapes x) slot (hist x)) := by
  unfold expanderInducedStrategy
  apply measurable_replayedChildResponse_family
  · exact measurable_fst (measurableSet_schedulerDrawStates P)
  · let state := schedulerState_measurableFields
    exact ((measurableSet_eq_fun state.done measurable_const).inter
      ((measurableSet_eq_fun state.machine.halted measurable_const).inter
      ((measurableSet_eq_fun state.machine.pc measurable_const).inter
      (measurableSet_eq_fun (measurable_schedulerActiveSlot slots) measurable_const)))).preimage measurable_fst
  · exact (measurable_schedulerActiveSlot slots).comp measurable_fst
  · exact measurable_monitorScheduler _ _ _ _ (measurableSchedulerStep P n m 0 T ε G true S hS)
  · exact hTape
  · exact hHist
  · exact measurable_historyDrawCount
  · exact (measurable_pi_apply slot).comp measurable_snd
  · exact measurable_schedulerEncodedMessage.comp measurable_fst

theorem measurable_expanderInducedStrategy (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) :
    Measurable (expanderInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot) :=
  measurable_expanderInducedStrategy_family slots decomposition piece resume P n m T ε G S hS
    (fun _ : History => tapes) (fun _ _ => measurable_const) slot id measurable_id

theorem expanderInducedStrategy_replace_local (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (replacement : BucketTape) :
    expanderInducedStrategy slots decomposition piece resume P n m T ε G S
      (Function.update tapes slot replacement) slot =
    expanderInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot := by
  unfold expanderInducedStrategy
  apply replayedChildResponse_replace_local

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem measurableSet_expanderPhaseRestartFailure {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (entry callback resume K : ℕ) (eps eta confidence : ℝ) (G : Graph) (S : Strategy)
    (hS : Measurable S) (slot : Fin (slots + 1)) :
    MeasurableSet (expanderPhaseRestartFailure P n m T entry callback resume K eps eta confidence G S slot) := by
  let birth := expanderBirthData P n m T entry eps G S slot
  let response tapes := expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot
  let bad (words : List ℕ) := {tapes | (birth tapes).1 = true ∧ (birth tapes).2 = words ∧
    ValidGraph (words.headD 0) (schedulerBirthGraph words) ∧
      ¬ expanderBirthRestartSuccess K m confidence eta words (response tapes) (tapes slot)}
  have form : expanderPhaseRestartFailure P n m T entry callback resume K eps eta confidence G S slot =
      ⋃ words, bad words := by
    ext tapes
    simp [expanderPhaseRestartFailure, birth, response, bad]
  have hBirth : Measurable birth := measurable_expanderBirthData P n m T entry eps G S hS slot
  have hCoordinates (j : Fin (slots + 1)) (i : ℕ) :
      Measurable (fun x : (Fin (slots + 1) → BucketTape) × History => x.1 j i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst)
  have hResponse : Measurable (fun x : (Fin (slots + 1) → BucketTape) × History => response x.1 x.2) :=
    measurable_expanderInducedStrategy_family slots callback callback resume P n m T eps G S hS
      Prod.fst hCoordinates slot Prod.snd measurable_snd
  rw [form]
  apply MeasurableSet.iUnion
  intro words
  have measured := measurableSet_expanderBirthRestartSuccess K m confidence eta words response hResponse
    (fun t => t slot) (fun i => (measurable_pi_apply i).comp (measurable_pi_apply slot))
  exact (measurableSet_eq_fun (measurable_fst.comp hBirth) measurable_const).inter
    ((measurableSet_eq_fun (measurable_snd.comp hBirth) measurable_const).inter
      ((MeasurableSet.const _).inter measured.compl))

theorem expanderPhaseRestartFailure_sections {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (entry callback resume K : ℕ) (eps eta confidence : ℝ) (G : Graph) (S : Strategy)
    (hS : Measurable S) (slot : Fin (slots + 1)) (hK : 1 ≤ K)
    (hConf : 0 ≤ confidence) (hEta : 0 < eta) (hSmall : eta < 1 / 2)
    (hReference : ∀ (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy),
      0 < eps → eps < 1 / 2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n + m + 2) ^ 1 → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T eps G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ eps * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m confidence)) :
    ∀ rest, continuousTapeLaw {tape | (separateActivationTape slot).symm (tape, rest) ∈
      expanderPhaseRestartFailure P n m T entry callback resume K eps eta confidence G S slot} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-confidence)) := by
  intro rest
  let fill tape := (separateActivationTape slot).symm (tape, rest)
  let frozen := fill (fun _ => 0)
  let birth := expanderBirthData P n m T entry eps G S slot
  let response tapes := expanderInducedStrategy slots callback callback resume P n m T eps G S tapes slot
  let words := (birth frozen).2
  let failure := expanderPhaseRestartFailure P n m T entry callback resume K eps eta confidence G S slot
  have stable (tape : BucketTape) (hit : fill tape ∈ failure) :
      ValidGraph (words.headD 0) (schedulerBirthGraph words) ∧
        ¬ expanderBirthRestartSuccess K m confidence eta words (response frozen) tape := by
    change (birth (fill tape)).1 = true ∧ ValidGraph ((birth (fill tape)).2.headD 0)
      (schedulerBirthGraph (birth (fill tape)).2) ∧
      ¬ expanderBirthRestartSuccess K m confidence eta (birth (fill tape)).2
        (response (fill tape)) (fill tape slot) at hit
    rw [show fill tape slot = tape from separatedActivationTape_own slot tape rest,
      show fill tape = Function.update frozen slot tape from separatedActivationTape_update slot tape (fun _ => 0) rest,
      show birth (Function.update frozen slot tape) = birth frozen from
        expanderBirthData_replace_local P n m T entry eps G S slot frozen tape,
      show response (Function.update frozen slot tape) = response frozen from
        expanderInducedStrategy_replace_local slots callback callback resume P n m T eps G S frozen slot tape] at hit
    exact hit.2
  by_cases valid : ValidGraph (words.headD 0) (schedulerBirthGraph words)
  · have hResponse : Measurable (response frozen) :=
      measurable_expanderInducedStrategy slots callback callback resume P n m T eps G S hS frozen slot
    exact (measure_mono (fun tape hit => (stable tape hit).2)).trans
      (expanderBirthRestart_failure K m confidence eta words (response frozen)
        hK hConf hEta hSmall valid hResponse hReference)
  · have none : {tape | fill tape ∈ failure} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun tape hit => valid (stable tape hit).1)
    change continuousTapeLaw {tape | fill tape ∈ failure} ≤ _
    rw [none, measure_empty]
    exact bot_le

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The additive guarantee is a measurable condition on the same
finite matrix of pair weights used to observe spectral guarantees. -/
theorem measurableSet_expanderAdditiveError (n : ℕ) (bound : ℝ) :
    MeasurableSet {p : Graph × Graph | opNorm (laplacian n p.2 - laplacian n p.1) ≤ bound} := by
  let W := Fin n → Fin n → ℝ
  let L : W → W := SpectralSparsify.Sampling.lapMat
  have lap : Continuous L := by
    apply continuous_pi
    intro u
    apply continuous_pi
    intro v
    have entry (z : Fin n) : Continuous (fun A : W => A u z) :=
      (continuous_apply z).comp (continuous_apply u)
    by_cases eq : u = v
    · subst v
      have diagonal (A : W) : L A u u = (∑ z, A u z) - A u u := by
        simp [L,SpectralSparsify.Sampling.lapMat,SpectralSparsify.Sampling.degMat,
          SpectralSparsify.Sampling.adjMat,SpectralSparsify.Sampling.wDegree,Matrix.of_apply]
      simp only [diagonal]
      exact (continuous_finsetSum Finset.univ (fun i _ => entry i)).sub (entry u)
    · have offDiagonal (A : W) : L A u v = -A u v := by
        simp [L,SpectralSparsify.Sampling.lapMat,SpectralSparsify.Sampling.degMat,
          SpectralSparsify.Sampling.adjMat,Matrix.of_apply,eq]
      simp only [offDiagonal]
      exact (entry v).neg
  let operator : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have ofContinuous : Continuous (Matrix.of : W → Matrix (Fin n) (Fin n) ℝ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply j).comp (continuous_apply i)
  have norm : Continuous (fun A : W => opNorm A) :=
    operator.continuous_of_finiteDimensional.norm.comp ofContinuous
  have weights : Measurable (fun G : Graph => (pairWeights n G : W)) :=
    measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun v => measurable_pairWeight n u v
  let graphLap : Graph → W := fun G => laplacian n G
  have fromGraph : Measurable graphLap := lap.measurable.comp weights
  exact measurableSet_le (norm.measurable.comp ((fromGraph.comp measurable_snd).sub
    (fromGraph.comp measurable_fst))) measurable_const

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem coordinates_injective : Function.Injective edgeCoordinates := by
  intro a b h
  cases a
  cases b
  simpa only [edgeCoordinates, Prod.mk.injEq, Edge.mk.injEq] using h

private local instance : MeasurableSingletonClass Graph where
  measurableSet_singleton G := by
    let read (H : Graph) (i : ℕ) := H[i]?.getD ⟨0, 0, 0, 0⟩
    let shape := {H : Graph | H.length = G.length}
    let rows (i : ℕ) := {H : Graph | edgeCoordinates (read H i) = edgeCoordinates (read G i)}
    have hShape : MeasurableSet shape := measurableSet_eq_fun measurable_graphLength measurable_const
    have hRow (i : ℕ) : MeasurableSet (rows i) :=
      measurableSet_eq_fun (measurable_edgeFields.comp (measurable_graphRead i)) measurable_const
    have hSet : ({G} : Set Graph) = shape ∩ ⋂ i, rows i := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, shape, rows]
      constructor
      · rintro rfl
        exact ⟨rfl, fun _ => rfl⟩
      · rintro ⟨hLength, hRows⟩
        apply List.ext_getElem hLength
        intro i hI hJ
        have hRead := coordinates_injective (hRows i)
        simpa only [read, List.getElem?_eq_getElem hI, List.getElem?_eq_getElem hJ,
          Option.getD_some] using hRead
    rw [hSet]
    exact hShape.inter (MeasurableSet.iInter hRow)

/-- Integer endpoint and identifier lists exhaust the unit-weight input
graphs. Consequently any predicate restricted to those graphs is Borel. -/
theorem countable_unitGraphs (event : Set Graph)
    (hUnit : ∀ G ∈ event, UnweightedInput G) : event.Countable := by
  let decode (rows : List (ℕ × ℕ × ℕ)) : Graph :=
    rows.map fun row => ⟨row.1, row.2.1, row.2.2, 1⟩
  let encode (G : Graph) : List (ℕ × ℕ × ℕ) :=
    G.map fun e => (e.id, e.u, e.v)
  have hDecode (G : Graph) (h : UnweightedInput G) : decode (encode G) = G := by
    induction G with
    | nil => rfl
    | cons e tail ih =>
        have hOne : e.weight = 1 := h e (by simp)
        have hTail : UnweightedInput tail := fun a ha => h a (List.mem_cons_of_mem e ha)
        have he : (⟨e.id, e.u, e.v, (1 : ℝ)⟩ : Edge) = e := by
          cases e
          simp_all
        change (⟨e.id, e.u, e.v, 1⟩ : Edge) :: decode (encode tail) = e :: tail
        rw [he, ih hTail]
  apply (Set.countable_range decode).mono
  intro G hG
  exact Set.mem_range.mpr ⟨encode G, hDecode G (hUnit G hG)⟩

theorem measurableSet_of_unitGraphs (event : Set Graph)
    (hUnit : ∀ G ∈ event, UnweightedInput G) : MeasurableSet event :=
  (countable_unitGraphs event hUnit).measurableSet

theorem measurableSet_expanderInputs (n : ℕ) (phi rho : ℝ) :
    MeasurableSet {G | ExpanderInputs n phi rho G} :=
  measurableSet_of_unitGraphs _ (fun _ h => h.1)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A published checkpoint is checked using graph observations alone.
Possible phase births range over a countable set of unit-weight graphs. -/
theorem measurableSet_expanderPhaseFrame (n : ℕ) (phi rho eta : ℝ) :
    MeasurableSet {p : Graph × Graph | ExpanderInputs n phi rho p.1 ∧
      ExpanderPhaseFrame n phi rho eta ⟨p.1, p.2, 0⟩} := by
  let unitGraphs := {G : Graph | UnweightedInput G}
  have hCount : unitGraphs.Countable := countable_unitGraphs unitGraphs (fun _ h => h)
  letI : Countable unitGraphs := hCount.to_subtype
  let exacts (birth : unitGraphs) :=
    {p : Graph × Graph | p.1 = (birth : Graph) ∧ p.2.Perm (birth : Graph)}
  have hExact (birth : unitGraphs) : MeasurableSet (exacts birth) := by
    have hFirst := measurableSet_of_unitGraphs {G | G = (birth : Graph)} (by
      intro G hG
      change G = (birth : Graph) at hG
      subst G
      exact birth.property)
    have hSecond := measurableSet_of_unitGraphs {H | H.Perm (birth : Graph)} (by
      intro H hH e he
      change H.Perm (birth : Graph) at hH
      exact birth.property e (hH.mem_iff.mp he))
    exact (measurable_fst hFirst).inter (measurable_snd hSecond)
  let allowed (birth : unitGraphs) (G : Graph) :=
    ValidGraph n (birth : Graph) ∧ ExpanderInputs n phi rho (birth : Graph) ∧
    ExpanderInputs n phi rho G ∧ G.Sublist (birth : Graph) ∧
    (birth : Graph).length ≤ 2 * G.length ∧ 0 ≤ initialMaxDegree n (birth : Graph)
  let sampled (birth : unitGraphs) :=
    {p : Graph × Graph | allowed birth p.1 ∧
      opNorm (laplacian n p.2 - laplacian n p.1) ≤ eta * initialMaxDegree n (birth : Graph)}
  have hSampled (birth : unitGraphs) : MeasurableSet (sampled birth) :=
    (measurable_fst (measurableSet_of_unitGraphs {G | allowed birth G} (fun _ h => h.2.2.1.1))).inter
      (measurableSet_expanderAdditiveError n _)
  let common := {p : Graph × Graph | ExpanderInputs n phi rho p.1 ∧ ValidGraph n p.1}
  have hCommon : MeasurableSet common :=
    measurable_fst ((measurableSet_expanderInputs n phi rho).inter (measurableSet_ValidGraph n))
  have hMeasured : MeasurableSet (common ∩ ((⋃ birth, exacts birth) ∪ ⋃ birth, sampled birth)) :=
    hCommon.inter ((MeasurableSet.iUnion hExact).union (MeasurableSet.iUnion hSampled))
  convert hMeasured using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, common,
    ExpanderPhaseFrame, exacts, sampled, allowed]
  constructor
  · rintro ⟨hInput, hValid, hPerm | ⟨birth, hBirth, hAdmissible, hLive, hSub, hHalf, hDelta, hErr⟩⟩
    · exact ⟨⟨hInput, hValid⟩, Or.inl ⟨⟨p.1, hInput.1⟩, rfl, hPerm⟩⟩
    · exact ⟨⟨hInput, hValid⟩, Or.inr ⟨⟨birth, hAdmissible.1⟩,
        ⟨hBirth, hAdmissible, hLive, hSub, hHalf, hDelta⟩, hErr⟩⟩
  · rintro ⟨⟨hInput, hValid⟩, ⟨birth, hGraph, hPerm⟩ | ⟨birth, ⟨hBirth, hAdmissible, hLive,
      hSub, hHalf, hDelta⟩, hErr⟩⟩
    · exact ⟨hInput, hValid, Or.inl (hGraph.symm ▸ hPerm)⟩
    · exact ⟨hInput, hValid, Or.inr ⟨birth, hBirth, hAdmissible, hLive, hSub, hHalf, hDelta, hErr⟩⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

theorem eventually_iff_of_agree_outside {State Tape : Type*}
    (event : Set State) (f g : State × Tape → State × Tape)
    (agree : ∀ p, p.1 ∉ event → f p = g p) (p : State × Tape) :
    (∃ i, (f^[i] p).1 ∈ event) ↔ (∃ i, (g^[i] p).1 ∈ event) := by
  have never (u v : State × Tape → State × Tape)
      (same : ∀ q, q.1 ∉ event → u q = v q)
      (hn : ∀ i, (u^[i] p).1 ∉ event) (i : ℕ) : u^[i] p = v^[i] p := by
    induction i with
    | zero => rfl
    | succ i ih =>
        simp only [Function.iterate_succ_apply']
        rw [same _ (hn i), ih]
  have transfer (u v : State × Tape → State × Tape)
      (same : ∀ q, q.1 ∉ event → u q = v q) :
      (∃ i, (v^[i] p).1 ∈ event) → (∃ i, (u^[i] p).1 ∈ event) := by
    rintro ⟨i, hi⟩
    by_contra hn
    exact (fun h => hn ⟨i, h⟩) (by rw [never u v same (fun j hj => hn ⟨j, hj⟩) i]; exact hi)
  exact ⟨transfer g f (fun q hq => (agree q hq).symm), transfer f g agree⟩

/-- Compare the first visit to a measurable event, even if the RAM can
later leave it. Stop the abstract scheduler at that visit to apply the
existing persistent-event law. -/
theorem expander_RAM_hit_law (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ) (eps : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S)
    (event : Set InteractionState) (hEvent : MeasurableSet event) :
    let advance s x := onlineStep P n m b T eps G dec S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    activationTapeLaw (slots + 1) {tapes | ∃ ticks, ((routed^[ticks]) ({G := G}, tapes)).1 ∈ event} =
      continuousTapeLaw {tape | ∃ ticks, interaction P n m b T eps G dec S tape ticks ∈ event} := by
  classical
  let initial : InteractionState := {G := G}
  let mu := Measure.dirac initial
  let draw := schedulerDrawStates P
  let select := schedulerActiveSlot slots
  let advance s x := onlineStep P n m b T eps G dec S (fun _ => x) s
  let frozen s x := if s ∈ event then s else advance s x
  have hSelect := measurable_schedulerActiveSlot slots
  have hDraw := measurableSet_schedulerDrawStates P
  have hAdvance : Measurable (Function.uncurry advance) :=
    measurableSchedulerStep P n m b T eps G dec S hS
  have hFrozen : Measurable (Function.uncurry frozen) :=
    measurable_fst.ite (measurable_fst hEvent) hAdvance
  have hAbsorb (s : InteractionState) (hs : s ∈ event) (x : ℝ) : frozen s x ∈ event := by
    simpa only [frozen, if_pos hs] using hs
  let popR s := popActivationTape (select s)
  let popS (_ : InteractionState) (tape : BucketTape) := (tape 0, shiftBucketTape tape)
  let routed := optionalSchedulerDraw draw advance popR
  let single := optionalSchedulerDraw draw advance popS
  let stopR := optionalSchedulerDraw draw frozen popR
  let stopS := optionalSchedulerDraw draw frozen popS
  have agree {Tape : Type} (pop : InteractionState → Tape → ℝ × Tape)
      (p : InteractionState × Tape) (hp : p.1 ∉ event) :
      optionalSchedulerDraw draw frozen pop p = optionalSchedulerDraw draw advance pop p := by
    unfold optionalSchedulerDraw
    split <;> simp only [frozen, if_neg hp]
  have hR := optionalSchedulerDraw_preserves draw hDraw frozen hFrozen mu
    (activationTapeLaw (slots + 1)) popR
    (measurable_snd.comp (adaptiveActivationDraw_preserves mu select hSelect).measurable)
    (fun rho hRho => by letI := hRho; exact adaptiveActivationDraw_preserves rho select hSelect)
  have hSingle := optionalSchedulerDraw_preserves draw hDraw frozen hFrozen mu
    continuousTapeLaw popS
    (measurable_snd.comp ((MeasurePreserving.id mu).prod splitHeadBucketTape_preserves).measurable)
    (fun rho _ => (MeasurePreserving.id rho).prod splitHeadBucketTape_preserves)
  let R := ⋃ i : ℕ, {p | (stopR^[i] p).1 ∈ event}
  let Q := ⋃ i : ℕ, {p | (stopS^[i] p).1 ∈ event}
  have hRmeas : MeasurableSet R :=
    MeasurableSet.iUnion fun i => (measurable_fst.comp (hR.measurable.iterate i)) hEvent
  have hQmeas : MeasurableSet Q :=
    MeasurableSet.iUnion fun i => (measurable_fst.comp (hSingle.measurable.iterate i)) hEvent
  have law := optionalScheduler_same_event_law draw hDraw select hSelect frozen hFrozen mu event hEvent hAbsorb
  change (mu.prod (activationTapeLaw (slots + 1))) R = (mu.prod continuousTapeLaw) Q at law
  unfold mu at law
  rw [Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_apply (show Measurable (Prod.mk initial : (Fin (slots + 1) → BucketTape) → _)
      from measurable_const.prodMk measurable_id) hRmeas,
    Measure.map_apply (show Measurable (Prod.mk initial : BucketTape → _)
      from measurable_const.prodMk measurable_id) hQmeas] at law
  dsimp only
  convert law using 2
  · ext tapes
    change (∃ i, (routed^[i] (initial, tapes)).1 ∈ event) ↔ (initial, tapes) ∈ R
    simp only [R, Set.mem_iUnion, Set.mem_setOf_eq]
    exact (eventually_iff_of_agree_outside event stopR routed (agree popR) (initial, tapes)).symm
  · ext tape
    change (∃ i, interaction P n m b T eps G dec S tape i ∈ event) ↔ (initial, tape) ∈ Q
    simp only [Q, Set.mem_iUnion, Set.mem_setOf_eq]
    rw [eventually_iff_of_agree_outside event stopS single (agree popS) (initial, tape)]
    have hSame (i : ℕ) : (single^[i] (initial, tape)).1 =
        interaction P n m b T eps G dec S tape i :=
      congrArg Prod.fst (schedulerSequential_at P n m b T eps G dec S tape i)
    simp only [hSame]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

/-- A finite family of bad activation tapes controls the decremental RAM
execution. The coordinator supplies a measurable success event
and derives it on paths where every active phase succeeds. -/
theorem expander_routed_success_of_phase_failures {slots d n m T : ℕ}
    (P : OnlineProgram) (eps c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (hSlots : slots + 1 ≤ (max 2 m) ^ d) (event : Set InteractionState)
    (hEvent : MeasurableSet event)
    (bad : Fin (slots + 1) → Set (Fin (slots + 1) → BucketTape))
    (hBad : ∀ j, MeasurableSet (bad j))
    (hSection : ∀ j, ∀ᵐ rest ∂activationTapeLaw slots,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape, rest) ∈ bad j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-((c + 1) + (d : ℝ)))))
    (hReady :
      let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun s => popActivationTape (schedulerActiveSlot slots s))
      ∀ tapes, (∀ j, tapes ∉ bad j) → ∃ ticks, ((routed^[ticks]) ({G := G}, tapes)).1 ∈ event)
    (success : Set BucketTape)
    (hCert : ∀ tape ticks, interaction P n m 0 T eps G true S tape ticks ∈ event → tape ∈ success) :
    successLowerBound m c ≤ continuousTapeLaw success := by
  let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun s => popActivationTape (schedulerActiveSlot slots s))
  let good : Set (Fin (slots + 1) → BucketTape) :=
    {tapes | ∃ ticks, ((routed^[ticks]) ({G := G}, tapes)).1 ∈ event}
  have hCover : goodᶜ ⊆ (∅ : Set (Fin (slots + 1) → BucketTape)) ∪ ⋃ j, bad j := by
    intro tapes hFail
    by_contra hOut
    have hClean (j : Fin (slots + 1)) : tapes ∉ bad j := fun hMem =>
      hOut (Or.inr (Set.mem_iUnion.mpr ⟨j, hMem⟩))
    exact hFail (hReady tapes hClean)
  have hLower : successLowerBound m c ≤ activationTapeLaw (slots + 1) good :=
    scheduler_success_of_separate_budgets c hSlots ∅ good bad hBad (by simp) hSection hCover
  have hLaw := expander_RAM_hit_law slots P n m 0 T eps G true S hS event hEvent
  exact hLower.trans (hLaw.le.trans (measure_mono (by rintro tape ⟨ticks, h⟩; exact hCert tape ticks h)))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

noncomputable local instance : MeasurableSpace InteractionState := schedulerInteractionSpace

theorem measurableSet_expanderTerminal (B : ResourceBounds) (n m : ℕ) (eps phi rho eta : ℝ) :
    MeasurableSet (expanderTerminal B n m eps phi rho eta) := by
  obtain ⟨state, obs⟩ := (measurableSchedulerState_iff id).mp measurable_id
  have hStop : MeasurableSet {s : InteractionState | s.done = true ∨ ¬ExpanderInputs n phi rho s.G} :=
    (measurableSet_eq_fun state.done measurable_const).union
      (state.graph (measurableSet_expanderInputs n phi rho)).compl
  have work (i : ℕ) : Measurable (fun s => ((observedFrame s i).2.2 : ℝ)) :=
    (measurable_from_nat : Measurable (fun x : ℕ => (x : ℝ))).comp
      (measurable_snd.comp (measurable_snd.comp (obs i)))
  have hFrame (i : ℕ) : MeasurableSet {s | expanderFrameCheck B n m eps phi rho eta i s} := by
    let out (s : InteractionState) := observedFrame s i
    have hG : Measurable (fun s => (out s).1) := measurable_fst.comp (obs i)
    have hH : Measurable (fun s => (out s).2.1) := measurable_fst.comp (measurable_snd.comp (obs i))
    have hPair := hG.prodMk hH
    have hSize : Measurable (fun s => ((out s).2.1.length : ℝ)) :=
      (measurable_from_nat : Measurable (fun x : ℕ => (x : ℝ))).comp (measurable_graphLength.comp hH)
    have hBounds := (hPair (measurableSet_expanderPhaseFrame n phi rho eta)).inter
      ((hPair (measurableSet_reweightedFrame n)).inter
        ((measurableSet_le hSize (measurable_const (a := sizeBudget B n m eps))).inter
          (measurableSet_le ((work i).sub (work 0)) (measurable_const (a := updateBudget B m i eps)))))
    convert (measurableSet_lt (measurable_const (a := i)) state.yields).compl.union hBounds using 1
    ext s
    simp [expanderFrameCheck, ExpanderPhaseFrame, out, imp_iff_not_or, and_assoc]
  have hAll : MeasurableSet {s | ∀ i, expanderFrameCheck B n m eps phi rho eta i s} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter hFrame
  exact hStop.inter ((measurableSet_lt measurable_const state.yields).inter
    ((measurableSet_le (work 0) measurable_const).inter hAll))

theorem expanderPhases_of_terminal {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {eps phi rho eta : ℝ} {G : Graph} {S : Strategy} {tape : BucketTape} {ticks : ℕ}
    (hTerminal : interaction P n m 0 T eps G true S tape ticks ∈ expanderTerminal B n m eps phi rho eta) :
    SuccessfulExpanderPhases P B n m T eps phi rho eta G S tape := by
  let s := interaction P n m 0 T eps G true S tape ticks
  change s ∈ expanderTerminal B n m eps phi rho eta at hTerminal
  obtain ⟨hStop, hNonempty, hInit, hChecks⟩ := hTerminal
  cases hOutput : s.outputs with
  | nil => simp [hOutput] at hNonempty
  | cons first rest =>
      have hFirst : observedFrame s 0 = (first.G, first.H, first.work) := by simp [observedFrame, hOutput]
      refine ⟨ticks, hStop, first, rest, hOutput, by simpa only [hFirst] using hInit, ?_⟩
      intro i o hi
      change s.outputs[i]? = some o at hi
      have hOne : observedFrame s i = (o.G, o.H, o.work) := by simp [observedFrame, hi]
      have hCheck := hChecks i (List.getElem?_eq_some_iff.mp hi).1
      dsimp only at hCheck
      rw [hOne, hFirst] at hCheck
      exact ⟨hCheck.2.2.1, hCheck.2.1, hCheck.2.2.2.1, hCheck.2.2.2.2⟩

/-- Close the probability part of the expander leaf once the coordinator
has a phase-by-phase execution proof and separate conditional failures. -/
theorem expanderPhases_of_routed_execution {slots d n m T : ℕ}
    (P : OnlineProgram) (B : ResourceBounds) (eps phi rho eta c : ℝ) (G : Graph)
    (S : Strategy) (hS : Measurable S) (hSlots : slots + 1 ≤ (max 2 m) ^ d)
    (bad : Fin (slots + 1) → Set (Fin (slots + 1) → BucketTape))
    (hBad : ∀ j, MeasurableSet (bad j))
    (hSection : ∀ j, ∀ᵐ rest ∂activationTapeLaw slots,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape, rest) ∈ bad j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-((c + 1) + (d : ℝ)))))
    (hRun :
      let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun s => popActivationTape (schedulerActiveSlot slots s))
      ∀ tapes, (∀ j, tapes ∉ bad j) →
        ∃ ticks, ((routed^[ticks]) ({G := G}, tapes)).1 ∈ expanderTerminal B n m eps phi rho eta) :
    successLowerBound m c ≤ continuousTapeLaw
      {tape | SuccessfulExpanderPhases P B n m T eps phi rho eta G S tape} :=
  expander_routed_success_of_phase_failures P eps c G S hS hSlots
    (expanderTerminal B n m eps phi rho eta)
    (measurableSet_expanderTerminal B n m eps phi rho eta)
    bad hBad hSection hRun _ (fun _ _ h => expanderPhases_of_terminal h)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- For a linked coordinator, the remaining proof is pathwise. Each
phase inherits the existing additive guarantee at its own birth size,
and the routed tape law transfers the resulting checked prefix to the
original RAM. -/
theorem expanderPhases_of_certified_coordinator {slots d n m T : ℕ}
    (P : OnlineProgram) (B : ResourceBounds) (entry callback resume K : ℕ)
    (eps phi rho eta c : ℝ) (G : Graph) (S : Strategy)
    (hS : Measurable S) (hSlots : slots + 1 ≤ (max 2 m) ^ d)
    (hK : 1 ≤ K) (hc : 0 < c) (hEta : 0 < eta) (hSmall : eta < 1 / 2)
    (hReference : ∀ (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy),
      0 < eps → eps < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^1 → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T eps G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ eps * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m ((c + 1) + (d : ℝ))))
    (hRun :
      let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun s => popActivationTape (schedulerActiveSlot slots s))
      ∀ tapes, (∀ j, tapes ∉ expanderPhaseRestartFailure P n m T entry callback resume K
          eps eta ((c + 1) + (d : ℝ)) G S j) →
        ∃ ticks, ((routed^[ticks]) ({G := G}, tapes)).1 ∈ expanderTerminal B n m eps phi rho eta) :
    successLowerBound m c ≤ continuousTapeLaw
      {tape | SuccessfulExpanderPhases P B n m T eps phi rho eta G S tape} := by
  let confidence := (c + 1) + (d : ℝ)
  let failure := expanderPhaseRestartFailure (slots := slots) P n m T entry callback resume K eps eta confidence G S
  have hConfidence : 0 ≤ confidence := by dsimp [confidence]; positivity
  refine expanderPhases_of_routed_execution P B eps phi rho eta c G S hS hSlots failure ?_ ?_ hRun
  · intro j
    exact measurableSet_expanderPhaseRestartFailure P n m T entry callback resume K eps eta confidence G S hS j
  · intro j
    exact Filter.Eventually.of_forall
      (expanderPhaseRestartFailure_sections P n m T entry callback resume K eps eta confidence G S
        hS j hK hConfidence hEta hSmall hReference)

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main

theorem capacity_bits_le_log (m : ℕ) :
    (1 : ℝ) + ((max 2 m).log2 : ℝ) ≤ 2 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hpow : (2:ℝ)^M.log2 ≤ (M:ℝ) := by
    exact_mod_cast Nat.log2_self_le (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (M.log2 : ℝ) by positivity)
  change 1 + (M.log2 : ℝ) ≤ 2*(1+Real.log (M:ℝ))
  linarith

end AdaptiveRefresh.Main

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderLogScale_bounds (m : ℕ) :
    logCapacity m ≤ 2 + ((max 2 m).log2 : ℝ) ∧
    2 + ((max 2 m).log2 : ℝ) ≤ 3 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hPow : (M : ℝ) ≤ 2 ^ (M.log2 + 1) := by
    exact_mod_cast (show M ≤ 2 ^ (M.log2 + 1) by
      rw [Nat.log2_eq_log_two]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le)
  have hLog := Real.log_le_log hM₀ hPow
  rw [Real.log_pow] at hLog
  have hUpper := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ ((M.log2 + 1 : ℕ) : ℝ) by positivity)
  push_cast at hLog hUpper
  have hBits := capacity_bits_le_log m
  change 1 + Real.log (M : ℝ) ≤ 2 + (M.log2 : ℝ) ∧
    2 + (M.log2 : ℝ) ≤ 3 * (1 + Real.log (M : ℝ))
  change 1 + (M.log2 : ℝ) ≤ 2 * (1 + Real.log (M : ℝ)) at hBits
  constructor <;> linarith [Real.log_nonneg hM₁]

theorem phaseAccuracy_bounds {D q m : ℕ} {K R scale eps : ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hD : 4 * K ^ 2 * R ^ 2 ≤ (D : ℝ))
    (hScale : logCapacity m ≤ scale) (heps : 0 < eps) :
    0 < phaseAccuracy D q scale eps ∧
      phaseAccuracy D q scale eps ≤ eps ∧
      phaseAccuracy D q scale eps ≤
        eps * ((K * logCapacity m ^ 4)⁻¹ ^ 2 / (4 * (R * logCapacity m ^ q) ^ 2)) := by
  let L := logCapacity m
  have hL : 1 ≤ L := by
    unfold L logCapacity
    have hM : (1 : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
    linarith [Real.log_nonneg hM]
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hS : 1 ≤ scale := hL.trans hScale
  have hCoeff : 1 ≤ 4 * K ^ 2 * R ^ 2 := by
    have hA : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have hB : 1 ≤ R ^ 2 := one_le_pow₀ hR
    calc
      _ ≤ K ^ 2 * R ^ 2 := one_le_mul_of_one_le_of_one_le hA hB
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg R)]
  have hLarge : 1 ≤ (D : ℝ) * scale ^ (8 + 2 * q) :=
    one_le_mul_of_one_le_of_one_le (hCoeff.trans hD) (one_le_pow₀ hS)
  have hDenom : 4 * K ^ 2 * R ^ 2 * L ^ (8 + 2 * q) ≤ (D : ℝ) * scale ^ (8 + 2 * q) :=
    mul_le_mul hD (pow_le_pow_left₀ hL₀.le hScale _) (pow_nonneg hL₀.le _) (by positivity)
  have hSmallPositive : 0 < 4 * K ^ 2 * R ^ 2 * L ^ (8 + 2 * q) := by positivity
  unfold phaseAccuracy
  refine ⟨div_pos heps (zero_lt_one.trans_le hLarge), div_le_self heps.le hLarge, ?_⟩
  change eps / _ ≤ eps * ((K * L ^ 4)⁻¹ ^ 2 / (4 * (R * L ^ q) ^ 2))
  calc
    _ ≤ eps / (4 * K ^ 2 * R ^ 2 * L ^ (8 + 2 * q)) :=
      div_le_div_of_nonneg_left heps.le hSmallPositive hDenom
    _ = _ := by
      rw [pow_add, pow_mul]
      field_simp
      ring

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem phasedAdditiveExecution_of_expanderCoordinator
    (hAmplified : ∀ c : ℝ, 0 < c → ∃ K : ℕ, 1 ≤ K ∧ ExpanderReferenceAnalysis K c)
    (hPath : ExpanderCoordinatorPathwise) : PhasedAdditiveExecution := by
  intro h c K R q hc hK hR
  let D := ⌈4 * K ^ 2 * R ^ 2⌉₊
  have hD : 4 * K ^ 2 * R ^ 2 ≤ (D : ℝ) := Nat.le_ceil _
  obtain ⟨samplingK, hSamplingK, hReference⟩ := hAmplified ((c + 1) + 2) (by positivity)
  obtain ⟨B, hBounds, hRun⟩ :=
    hPath h D q samplingK c K R hc hK hR hD hSamplingK
  refine ⟨D, expanderCoordinatorProgram D q samplingK, B, hD, hBounds, ?_⟩
  intro n m T eps G S
  dsimp only
  intro hEps hSmall hValid hCap hInput hHorizon hMeas
  let slots := max 2 m
  have hSlots : slots + 1 ≤ (max 2 m) ^ (2 : ℕ) := by
    have hm : 2 ≤ slots := le_max_left _ _
    change slots + 1 ≤ slots ^ 2
    calc
      _ ≤ 2 * slots := by omega
      _ ≤ slots * slots := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have hEta := phaseAccuracy_bounds (D := D) (q := q) hK hR hD (expanderLogScale_bounds m).1 hEps
  let addresses := expanderCoordinatorAddresses D q samplingK
  exact expanderPhases_of_certified_coordinator _ B addresses.sampledChild addresses.publication addresses.resume samplingK
    eps _ _ _ c G S hMeas hSlots hSamplingK hc hEta.1 (hEta.2.1.trans_lt hSmall)
    (by simpa [ExpanderReferenceAnalysis] using hReference)
    (hRun n m T eps G S hEps hSmall hValid hCap hInput hHorizon hMeas)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution : PhasedAdditiveExecution :=
  phasedAdditiveExecution_of_expanderCoordinator (fun c hc => amplified_refresh_event 1 c hc)
    expanderCoordinatorPathwise_checkedLoop
