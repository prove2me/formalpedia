-- Prove2me | solution 1 for MatroidSensOracle.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:20:39.182485+00:00
-- url     : https://prove2.me/submissions/d25250f5-f6c9-4cde-a003-4b1504b53b43

import Mathlib
import Definitions.hex_9a.hex_48.Def_MatroidSensOracle_InputGraph
import Theorems.hex_11.hex_6c.Thm_DirKECC1549_Main_unit_flow_min_cut

set_option autoImplicit false
open MatroidSensOracle CostMultigraph DirKECC1549.Main Finset
private def net {n} (G : CostMultigraph (Fin n)) (e : Fin G.m) := (G.arcs.tail e,G.arcs.head e)
private def active {m} (h : Fin m → Bool) := univ.filter fun e => h e = true
private lemma out_active {n} (G : CostMultigraph (Fin n)) (h : Fin G.m → Bool) (v : Fin n) : ((active h).filter (fun e => (net G e).1 = v)).card = G.outflow h v := by unfold active outflow; rw [Finset.filter_filter]; rfl
private lemma in_active {n} (G : CostMultigraph (Fin n)) (h : Fin G.m → Bool) (v : Fin n) : ((active h).filter (fun e => (net G e).2 = v)).card = G.inflow h v := by unfold active inflow; rw [Finset.filter_filter]; rfl
private lemma flow_set {n} (G : CostMultigraph (Fin n)) {s t : Fin n} (st : s ≠ t) : {k : ℕ | ∃ h, G.IsFlow s t h ∧ G.value s h = k} = {k : ℕ | ∃ F : Finset (Fin G.m), IsUnitFlow (net G) F s t k} := by
  ext k; constructor
  · rintro ⟨h,flow,val⟩; refine ⟨active h,?_⟩
    let b (v : Fin n) : ℤ := G.outflow h v - (G.inflow h v : ℤ)
    have bal : ∑ v, b v = 0 := by
      simp only [b,← out_active,← in_active, Finset.sum_sub_distrib,← Nat.cast_sum]; rw [← card_eq_sum_card_fiberwise (f:=fun e => (net G e).1) (fun _ _ => mem_univ _),← card_eq_sum_card_fiberwise (f:=fun e => (net G e).2) (fun _ _ => mem_univ _)]; simp
    have atS : b s = k := val
    have off (v) (vs : v ≠ s) (vt : v ≠ t) : b v = 0 := by simp [b,flow v vs vt]
    have all (v) : b v = (if v=s then (k:ℤ) else 0) + (if v=t then b t else 0) := by by_cases e : v=s <;> by_cases f : v=t <;> simp_all
    have bal' := Finset.sum_congr (s₁:=univ) rfl (fun v _ => all v); rw [bal] at bal'; simp [Finset.sum_add_distrib] at bal'
    intro v; rw [out_active,in_active]; change b v = _; rw [all]; split_ifs <;> omega
  · rintro ⟨F,flow⟩; let h (e : Fin G.m) := decide (e ∈ F)
    have eq : active h = F := by ext; simp [active,h]
    have b (v) := flow v
    simp only [← eq, out_active,in_active] at b
    refine ⟨h,fun v hs ht => ?_,?_⟩
    · have := b v; simp [hs,ht] at this; omega
    · simpa [value,st] using b s
private lemma minval {n} (G : CostMultigraph (Fin n)) {s t : Fin n} (st : s ≠ t) : IsLeast ((G.cutCapacity) '' {A : Finset (Fin n) | s ∈ A ∧ t ∉ A}) (G.maxFlow s t) := by
  obtain ⟨q,g,l⟩ := unit_flow_min_cut (net G) s t st
  have eq : G.maxFlow s t = q := by rw [maxFlow,flow_set G st]; exact g.csSup_eq
  rw [eq]; exact l
private lemma listcap {n} (l : List (Fin n × Fin n × ℤ)) (A : Finset (Fin n)) : (ofList l).cutCapacity A = (l.map (fun e => if e.1 ∈ A ∧ e.2.1 ∉ A then 1 else 0 : _ → ℕ)).sum := by
  rw [cutCapacity,Finset.card_filter]; change (∑ i : Fin l.length, if (l.get i).1 ∈ A ∧ (l.get i).2.1 ∉ A then 1 else 0) = _
  rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [List.get_eq_getElem]
private lemma maxFlowSpec {n} (H : CostMultigraph (Fin n)) {s t : Fin n} (st : s ≠ t) : IsGreatest {k : ℕ | ∃ h, H.IsFlow s t h ∧ H.value s h = k} (H.maxFlow s t) := by
  obtain ⟨q,g,_⟩ := unit_flow_min_cut (net H) s t st; rw [maxFlow,flow_set H st,g.csSup_eq]; exact g
private lemma intUpper {n} (H : CostMultigraph (Fin n)) {s t : Fin n} (st : s ≠ t) {h} (hh : H.IsFlow s t h) : H.value s h ≤ H.maxFlow s t := by
  by_cases pos : 0 ≤ H.value s h
  · have le := (maxFlowSpec H st).2 (show (H.value s h).toNat ∈ _ from ⟨h,hh,(Int.toNat_of_nonneg pos).symm⟩); omega
  · omega
private lemma subpairs {n} (A B : Finset (Fin n × Fin n)) (sub : A ⊆ B) : (pairList n A).Sublist (pairList n B) := by
  let row (S : Finset (Fin n × Fin n)) (u : Fin n) (l : List (Fin n)) := l.filterMap fun v => if (u,v) ∈ S then some (u,v) else none
  have mono (u : Fin n) (l : List (Fin n)) : (row A u l).Sublist (row B u l) := by
    induction l with
    | nil => exact .slnil
    | cons v l ih =>
      by_cases a : (u,v) ∈ A
      · simpa only [row,List.filterMap_cons,a,sub a,↓reduceIte] using ih.cons_cons (u,v)
      · by_cases b : (u,v) ∈ B
        · simpa only [row,List.filterMap_cons,a,b,↓reduceIte] using ih.cons (u,v)
        · simpa only [row,List.filterMap_cons,a,b,↓reduceIte] using ih
  have rows (l : List (Fin n)) : (l.flatMap fun u => row A u (List.finRange n)).Sublist (l.flatMap fun u => row B u (List.finRange n)) := by
    induction l with
    | nil => exact .slnil
    | cons u l ih => exact (mono u _).append ih
  exact rows _
private lemma insert_bound {n} (G : InputGraph n) (U : Update n) (A : Finset (Fin n)) : (G.plus U).cutCapacity A ≤ G.toMultigraph.cutCapacity A + U.ins.length := by
  let w (e : Fin n × Fin n × ℤ) : ℕ := if e.1 ∈ A ∧ e.2.1 ∉ A then 1 else 0
  let f (e : Fin n × Fin n) := (e.1,e.2,G.cost e)
  have sub := ((subpairs (G.E \ U.del) G.E (sdiff_subset)).map f).map w
  have ins : (U.ins.map w).sum ≤ U.ins.length := by
    induction U.ins with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have h : w x ≤ 1 := by dsimp [w]; split_ifs <;> omega
      omega
  simp only [InputGraph.toMultigraph,InputGraph.plus,listcap,List.map_append,List.sum_append,List.map_nil,List.sum_nil,add_zero,sdiff_empty]; exact Nat.add_le_add (List.Sublist.sum_le_sum sub (by intros; omega)) ins
private lemma bufLen {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r : ℕ) : (H.addParallel s t r).m = H.m+r := by simp [addParallel,addEdges,ofList,CostMultigraph.toList]
private def oldIx {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r : ℕ) (a : Fin H.m) : Fin (H.addParallel s t r).m := ⟨a.val,by rw [bufLen]; omega⟩
private def bufIx {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r : ℕ) (a : Fin r) : Fin (H.addParallel s t r).m := ⟨H.m+a.val,by rw [bufLen]; omega⟩
private lemma ixSum {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r : ℕ) (p : Fin (H.addParallel s t r).m → ℕ) : ∑ e, p e = (∑ e, p (oldIx H s t r e)) + ∑ j, p (bufIx H s t r j) := by
  let a := finCongr (bufLen H s t r).symm; rw [← a.sum_comp p,Fin.sum_univ_add]; rfl
private lemma oldArc {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r : ℕ) (a : Fin H.m) : (H.addParallel s t r).edge (oldIx H s t r a) = H.edge a := by
  have len : H.toList.length = H.m := by simp [CostMultigraph.toList]
  change (H.toList ++ List.replicate r (s,t,0))[a.val]'(by simp only [List.length_append,List.length_replicate,len]; omega) = _; rw [List.getElem_append_left (by omega)]; simp [CostMultigraph.toList]
private lemma bufArc {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r : ℕ) (j : Fin r) : (H.addParallel s t r).edge (bufIx H s t r j) = (s,t,0) := by
  have len : H.toList.length = H.m := by simp [CostMultigraph.toList]
  change (H.toList ++ List.replicate r (s,t,0))[H.m+j.val]'(by simp only [List.length_append,List.length_replicate,len]; omega) = _; rw [List.getElem_append_right (by omega)]; simp
private def bCount {r : ℕ} (c : Fin r → Bool) := (univ.filter (fun i => c i = true)).card
private lemma sumParts {n} (H : CostMultigraph (Fin n)) (s t v : Fin n) (r : ℕ) (g : Fin (H.addParallel s t r).m → Bool) (endpt : (Fin n × Fin n × ℤ) → Fin n) :
    (univ.filter (fun i => g i = true ∧ endpt ((H.addParallel s t r).edge i) = v)).card = (univ.filter (fun i => g (oldIx H s t r i) = true ∧ endpt (H.edge i) = v)).card + (if endpt (s,t,0) = v then bCount (g ∘ bufIx H s t r) else 0) := by
  simp only [card_filter,bCount,Function.comp_apply]; rw [ixSum]; simp only [oldArc,bufArc]; by_cases h : endpt (s,t,0)=v <;> simp [h]
private lemma useCount {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r : ℕ) (g : Fin (H.addParallel s t r).m → Bool) : bufferUse (H.addParallel s t r) H.m g = bCount (g ∘ bufIx H s t r) := by
  simp only [bufferUse,bCount,card_filter,Function.comp_apply]; rw [ixSum]; simp only [oldIx,bufIx,not_le_of_gt (Fin.isLt _),false_and,ite_false,sum_const_zero,Nat.le_add_right,true_and,zero_add]; rfl
private lemma splitFlow {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r : ℕ) (st : s ≠ t) (g : Fin (H.addParallel s t r).m → Bool) :
  let J := H.addParallel s t r; let h := g ∘ oldIx H s t r
  (J.IsFlow s t g ↔ H.IsFlow s t h) ∧ J.value s g = H.value s h + bufferUse J H.m g := by
  dsimp only; have o (v) := sumParts H s t v r g Prod.fst; have i (v) := sumParts H s t v r g (fun e => e.2.1)
  change ∀ v, _ at o
  change ∀ v, (H.addParallel s t r).outflow g v = H.outflow (g ∘ oldIx H s t r) v + (if s=v then _ else 0) at o
  change ∀ v, (H.addParallel s t r).inflow g v = H.inflow (g ∘ oldIx H s t r) v + (if t=v then _ else 0) at i
  constructor
  · unfold IsFlow; simp only [i,o]; constructor <;> intro f v vs vt <;> simpa [Ne.symm vs,Ne.symm vt] using f v vs vt
  · unfold value; rw [o,i,useCount]; simp [Ne.symm st]; ring
private def putBuf {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r j : ℕ) (h : Fin H.m → Bool) (i : Fin (H.addParallel s t r).m) : Bool := if e : i.val < H.m then h ⟨i.val,e⟩ else decide (i.val < H.m+j)
private lemma putOld {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r j : ℕ) (h : Fin H.m → Bool) : putBuf H s t r j h ∘ oldIx H s t r = h := by funext i; simp [Function.comp_apply,putBuf,oldIx]
private lemma putCount {n} (H : CostMultigraph (Fin n)) (s t : Fin n) (r j : ℕ) (h : Fin H.m → Bool) (le : j ≤ r) : bufferUse (H.addParallel s t r) H.m (putBuf H s t r j h) = j := by
  rw [useCount]; unfold bCount; have neg (i : Fin r) : ¬ H.m+i.val < H.m := by omega
  simp only [Function.comp_apply,putBuf,bufIx,neg,↓reduceDIte,Nat.add_lt_add_iff_left,decide_eq_true_eq]; rw [Fin.card_filter_val_lt,min_eq_right le]

theorem solution {n : ℕ} (G : InputGraph n) (s t : Fin n) (hst : s ≠ t) (f : ℕ) (U : Update n)
    (hU : U.del ⊆ G.E) (hf : U.size ≤ f) (i : ℕ)
    (hi : IsLeast {j : ℕ | ∃ g, ((G.plus U).addParallel s t (2 * f)).IsFlow s t g ∧
        ((G.plus U).addParallel s t (2 * f)).value s g = (f : ℤ) + G.toMultigraph.maxFlow s t ∧
        bufferUse ((G.plus U).addParallel s t (2 * f)) (G.plus U).m g = j} i) :
    ((G.plus U).maxFlow s t : ℤ) = G.toMultigraph.maxFlow s t + f - i := by
  classical
  let H := G.plus U
  let base := G.toMultigraph.maxFlow s t
  let goal := f+base
  let J := H.addParallel s t (2*f)
  obtain ⟨A,hA,ha⟩ := (minval G.toMultigraph hst).1
  have lim := (minval H hst).2 (show H.cutCapacity A ∈ _ from ⟨A,hA,rfl⟩)
  have add := insert_bound G U A; change H.cutCapacity A ≤ _ at add; rw [ha] at add
  have hGoal : H.maxFlow s t ≤ goal := by dsimp [goal,base]; unfold Update.size at hf; omega
  obtain ⟨g,hg,vg,ug⟩ := hi.1
  change J.IsFlow _ _ _ at hg; change J.value s g = _ at vg; change bufferUse J H.m g = i at ug
  obtain ⟨fg,val⟩ := splitFlow H s t (2*f) hst g
  have bound := intUpper H hst (fg.mp hg); change J.value s g = _ at val; rw [ug] at val
  have upper : i ≤ 2*f := by rw [←ug,useCount]; unfold bCount; exact (card_le_card (filter_subset _ _)).trans_eq (by simp)
  let j := goal-H.maxFlow s t
  have count : j ≤ i := by dsimp [j,goal,base]; omega
  obtain ⟨m,hm,vm⟩ := (maxFlowSpec H hst).1
  let best := putBuf H s t (2*f) j m
  have use : bufferUse J H.m best = j := putCount _ _ _ _ _ _ (count.trans upper)
  obtain ⟨flow,val'⟩ := splitFlow H s t (2*f) hst best; change J.value s best = _ at val'; rw [use] at val'
  have old : best ∘ oldIx H s t (2*f) = m := putOld _ _ _ _ _ _
  rw [old,vm] at val'; have least := hi.2 (show j ∈ _ from ⟨best,flow.mpr (old ▸ hm),by change J.value s best = _; dsimp [j,goal,base] at val' hGoal; omega,use⟩)
  change (H.maxFlow s t:ℤ) = _; dsimp [j,goal,base] at count least hGoal; omega
