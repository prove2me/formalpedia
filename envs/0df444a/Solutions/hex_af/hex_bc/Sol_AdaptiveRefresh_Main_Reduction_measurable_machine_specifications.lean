-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.measurable_machine_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:14:33.938636+00:00
-- url     : https://prove2.me/submissions/7256ea93-620b-4552-91c9-b00867b20280

import Definitions.hex_25.hex_bc.Def_AdaptiveRefresh_Main_Reduction_MeasurableMachine

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing Filter
open scoped Topology

open private edgeCoordinates deliveryByFields from Definitions.hex_25.hex_bc.Def_AdaptiveRefresh_Main_Reduction_MeasurableMachine

namespace AdaptiveRefresh.Main.Reduction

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

private theorem measurableRAM_setPC {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
    (hq : MeasurableRAM q) (v : α → ℕ) (hv : Measurable v) :
    MeasurableRAM fun x => {q x with pc := v x} :=
  ⟨hv,hq.halted,hq.nr,hq.rr,hq.nm,hq.rm⟩

private theorem measurableRAM_setNat {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
    (hq : MeasurableRAM q) (d : ℕ) (v : α → ℕ) (hv : Measurable v) :
    MeasurableRAM fun x => {q x with nr := Function.update (q x).nr d (v x)} :=
  ⟨hq.pc,hq.halted,measurable_ramStore _ _ _ hq.nr measurable_const hv,hq.rr,hq.nm,hq.rm⟩

private theorem measurableRAM_setReal {α : Type*} [MeasurableSpace α] {q : α → ArithmeticState}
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

private theorem continuous_vecList (β : Type*) [TopologicalSpace β] (n : ℕ) :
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

theorem measurable_readOutputWeights {α : Type*} [MeasurableSpace α]
    (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    Measurable (fun x => (readOutput (q x)).map Edge.weight) := by
  simpa only [readOutput, List.map_map, Function.comp_def] using
    measurable_rangeMap (fun x => (q x).nm 0) (fun x i => (q x).rm i) (hq.nm 0) hq.rm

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

private theorem continuous_listRead {β : Type*} [TopologicalSpace β] (fallback : β) (i : ℕ) :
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

private theorem continuous_edgeCoordinates : Continuous edgeCoordinates := continuous_induced_dom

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

private theorem measurable_graphFilterPrefix (id k : ℕ) :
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

private theorem deliveryByFields_eq (n m b : ℕ) (dec : Bool) (G : Graph)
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

private theorem measurable_yieldBranch {α : Type*} [MeasurableSpace α]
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

theorem measurable_interaction_family {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)) (k : ℕ) :
    MeasurableOnlineState (fun x => interaction P n m b T ε G dec (S x) (ω x) k) := by
  induction k with
  | zero =>
    exact ⟨⟨measurable_const,measurable_const,fun _ => measurable_const,fun _ => measurable_const,
        fun _ => measurable_const,fun _ => measurable_const⟩,
      measurable_const,measurable_const,measurable_const,measurable_const,measurable_const,measurable_const⟩
  | succ k ih =>
    simpa only [interaction,Function.iterate_succ_apply'] using
      measurable_onlineStep_family P n m b T ε G dec S hS ω hω _ ih

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (bank : α → ℕ → β) (address : α → ℕ) (hb : ∀ i, Measurable (fun x => bank x i))
    (ha : Measurable address),
    Measurable fun x => bank x (address x)) ∧
  (∀ {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [MeasurableSpace (List β)] [BorelSpace (List β)]
    (len : α → ℕ) (v : α → ℕ → β) (hl : Measurable len)
    (hv : ∀ i, Measurable (fun x => v x i)),
    Measurable fun x => (List.range (len x)).map (v x)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (values : α → List ℝ) (address : α → ℕ) (hv : Measurable values) (ha : Measurable address),
    Measurable fun x => (values x)[address x]?.getD 0) ∧
  (∀ {α : Type*} [MeasurableSpace α] (s : α → InteractionState)
    (hq : MeasurableRAM fun x => (s x).machine)
    (hw : Measurable fun x => (s x).work) (hh : Measurable fun x => (s x).history),
    Measurable (fun x =>
      let q := s x
      let H := readOutput q.machine
      (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
        q.history.2.1 ++ H.map Edge.weight, q.history.2.2))) ∧
  (Measurable Edge.id) ∧
  (Measurable Edge.u) ∧
  (Measurable Edge.v) ∧
  (Measurable Edge.weight) ∧
  (Measurable (fun x : ℕ × ℕ × ℕ × ℝ => (⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ : Edge))) ∧
  (Measurable (List.length : Graph → ℕ)) ∧
  (∀ (i : ℕ),
    Measurable (fun G : Graph => G[i]?.getD ⟨0,0,0,0⟩)) ∧
  (∀ (pred : Edge → Prop) (hp : MeasurableSet {e | pred e}),
    MeasurableSet {G : Graph | ∀ e ∈ G, pred e}) ∧
  (Measurable (fun G : Graph => G.map Edge.id)) ∧
  (∀ (n : ℕ),
    MeasurableSet {G : Graph | ValidGraph n G}) ∧
  (∀ (n m b : ℕ) (dec : Bool),
    Measurable (fun p : Graph × EncodedUpdate => deliveryOutcome n m b dec p.1 p.2)) ∧
  (∀ {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i))
    (s : α → InteractionState) (hs : MeasurableOnlineState s),
    MeasurableOnlineState (fun x => onlineStep P n m b T ε G dec (S x) (ω x) (s x))) ∧
  (∀ {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)) (k : ℕ),
    MeasurableOnlineState (fun x => interaction P n m b T ε G dec (S x) (ω x) k)) :=
  ⟨@measurable_ramLookup,
    @measurable_rangeMap,
    @measurable_realListRead,
    @measurable_yieldHistory,
    @measurable_edgeId,
    @measurable_edgeU,
    @measurable_edgeV,
    @measurable_edgeWeight,
    @measurable_edgeMake,
    @measurable_graphLength,
    @measurable_graphRead,
    @measurableSet_allGraphEdges,
    @measurable_graphIds,
    @measurableSet_ValidGraph,
    @measurable_deliveryOutcome,
    @measurable_onlineStep_family,
    @measurable_interaction_family⟩

#print axioms solution
