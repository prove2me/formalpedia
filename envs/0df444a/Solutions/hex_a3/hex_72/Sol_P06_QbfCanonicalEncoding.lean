-- Prove2me | solution 1 for P06_QbfCanonicalEncoding
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:17:27.312846+00:00
-- url     : https://prove2.me/submissions/31d4171f-f35b-4f05-b21d-e013541ae964

import Definitions.hex_0e.hex_5e.Def_P06_QbfCanonicalEncodingModel
import Theorems.hex_76.hex_65.Thm_P06_QbfSixPlaneBridge
import Theorems.hex_c8.hex_09.Thm_P06_SparseQbfBlockerResult
import Theorems.hex_ec.hex_87.Thm_P06_DagBitstackVerifier

open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG
namespace SixPlane.Instance
variable (D : Instance)

attribute [local instance] codeEq codeBEq codeLawful

theorem numbered_position (nd : D.sources.Nodup) : D.Numbered D.position := by
  have distinct : D.ordered.Nodup := List.nodup_mergeSort.mpr nd
  have inj : ∀ a ∈ D.sources, ∀ b ∈ D.sources, D.position a = D.position b → a = b := by
    intro a ha b _ eq
    exact (List.idxOf_inj ((D.mem_ordered a).mpr ha)).mp (congrArg Fin.val eq)
  refine ⟨nd,inj,?_,?_⟩
  · intro i
    rw [← D.ordered_length]
    constructor
    · intro hi
      exact ⟨D.ordered[i.val],(D.mem_ordered _).mp (List.getElem_mem hi),
        Fin.ext (distinct.idxOf_getElem _ hi)⟩
    · rintro ⟨a,ha,rfl⟩
      exact List.idxOf_lt_length_of_mem ((D.mem_ordered a).mpr ha)
  · intro a ha b hb h
    have sorted : D.ordered.Pairwise (fun a b => decide (D.rank b ≤ D.rank a) = true) := by
      apply List.pairwise_mergeSort
      · intro i j k; simp only [decide_eq_true_eq]; omega
      · intro i j; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega
    rcases lt_trichotomy (D.position a) (D.position b) with hlt | heq | hgt
    · exact hlt
    · rw [inj a ha b hb heq] at h; exact absurd h (Nat.lt_irrefl _)
    · have bad := List.pairwise_iff_getElem.mp sorted _ _
        (List.idxOf_lt_length_of_mem ((D.mem_ordered b).mpr hb))
        (List.idxOf_lt_length_of_mem ((D.mem_ordered a).mpr ha)) hgt
      simp only [List.getElem_idxOf,decide_eq_true_eq] at bad
      exact absurd bad (Nat.not_le.mpr h)

theorem plane_eq (k : Nat) : D.plane k = DAGBits.fields (D.graph D.position k) := by
  funext t i j
  apply Bool.eq_iff_iff.mpr
  match t with
  | 0 | 1 | 2 | 3 | 4 | _+5 =>
    simp [plane,DAGBits.fields,graph,edgeBit,List.any_eq_true,Option.isSome_iff_exists,and_assoc]
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm

theorem emit_eq (k : Nat) : D.emit k = D.word D.position k := by rw [emit,D.plane_eq]; rfl

namespace CanonRows
theorem decode_encode (cnf : CNF) (w x : Nat) (n : Graph cnf w x) :
    decode cnf w x (encode cnf w x n) = n := by
  cases n <;> simp [encode, decode, terminalCode]

theorem mem_enumerateCodes (cnf : CNF) (w x : Nat) (c : Code cnf w x) :
    c ∈ enumerateCodes cnf w x := by
  rcases c with i | i | ⟨i, b⟩ | ⟨i, k⟩ | i | ⟨i, phase, bit⟩ | ⟨i, j⟩ | k <;>
    simp [enumerateCodes, terminalCode]

theorem terminalTarget_rank_le (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) :
    acyclicRank cnf w x hw hx (terminalTarget cnf w x n) ≤
      acyclicRank cnf w x hw hx n := by
  cases n <;> simp [terminalTarget, acyclicRank, gridBand, mainBase, pairBase, wBase]
    <;> (try split_ifs) <;> (try simp) <;> omega

theorem normalize_rank_le (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) :
    acyclicRank cnf w x hw hx (normalizeNode cnf w x n) ≤ acyclicRank cnf w x hw hx n := by
  unfold normalizeNode
  split_ifs
  · exact terminalTarget_rank_le cnf w x hw hx n
  · exact Nat.le_refl _

theorem compressedNext_rank_lt (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) (v : Nat) (b : Bool)
    (hq : query cnf w x n = some v) :
    acyclicRank cnf w x hw hx (compressedNext cnf w x hw hx n b) <
      acyclicRank cnf w x hw hx n := by
  unfold compressedNext
  have hnext := query_next_rank_lt cnf w x hw hx n v b hq
  exact lt_of_le_of_lt
    (normalize_rank_le cnf w x hw hx (next cnf w x hw hx n b)) hnext

theorem normalizeNode_idempotent (cnf : CNF) (w x : Nat) (n : Graph cnf w x) :
    normalizeNode cnf w x (normalizeNode cnf w x n) = normalizeNode cnf w x n := by
  cases n with
  | grid i j =>
      cases hq : query cnf w x (.grid i j) with
      | none =>
          have hgrid : queryLiteral cnf (.grid i j) = none := by simpa [query] using hq
          by_cases hi : i.val = cnf.length <;>
            simp [normalizeNode, query, hgrid, terminalTarget, hi]
      | some v => simp [normalizeNode, hq]
  | _ => simp [normalizeNode,query,terminalTarget]

end CanonRows

/-- A normalized graph node occurs as an actual source, reachable or not. -/
theorem sourceOfNormal (a : Graph D.c D.w D.x) (ha : normalizeNode D.c D.w D.x a = a) :
    encode D.c D.w D.x a ∈ D.sources := by
  let z := encode D.c D.w D.x a
  have m : z ∈ normalizedCodes D.c D.w D.x := by
    apply List.mem_filter.mpr
    refine ⟨CanonRows.mem_enumerateCodes ..,?_⟩
    simp [z,CanonRows.decode_encode,ha]
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨z,m,rfl⟩,rfl⟩

theorem c_sourceMem {r : D.Row} (h : r ∈ D.table) : r.source ∈ D.sources :=
  List.mem_map.mpr ⟨r,h,rfl⟩

theorem c_row_eq {r : D.Row} (h : r ∈ D.table) : r = encodedRow D.c D.w D.x D.hw D.hx r.source := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem c_same {f : D.Id → D.Index} (hf : D.Numbered f) {r s : D.Row}
    (hr : r ∈ D.table) (hs : s ∈ D.table) (eq : f r.source = f s.source) : r = s := by
  have e := hf.2.1 _ (D.c_sourceMem hr) _ (D.c_sourceMem hs) eq
  exact (D.c_row_eq hr).trans ((congrArg (encodedRow D.c D.w D.x D.hw D.hx) e).trans (D.c_row_eq hs).symm)

theorem c_labelBound (hxw : D.x ≤ D.w) (hv : ∀ d ∈ D.c, ∀ l ∈ d, l.1 < D.w)
    {r : D.Row} (hr : r ∈ D.table) {v : Nat} (q : r.label = some v) : v < D.n := by
  rw [D.c_row_eq hr] at q
  change query D.c D.w D.x (decode D.c D.w D.x r.source) = some v at q
  unfold n
  generalize decode D.c D.w D.x r.source = z at q
  cases z with
  | grid i j =>
    simp only [query,Option.map_eq_some_iff] at q
    obtain ⟨l,h,rfl⟩ := q
    obtain ⟨d,ds,tail,hd,hl⟩ := queryLiteral_shape D.c i j l h
    have := hv d (head_drop_mem _ _ _ _ hd) l (head_drop_mem _ _ _ _ hl)
    omega
  | _ => simp [query,selectorWVar,selectorPairVar,markerOne,markerZero,exitVar] at q <;>
      (try split at q) <;> omega

structure c_Facts : Prop where
  root : D.start ∈ D.sources
  poison : ∃ r ∈ D.table, r.source = D.sink ∧ r.label = none
  bound : ∀ r ∈ D.table, ∀ v, r.label = some v → v < D.n
  step : ∀ r ∈ D.table, ∀ b, D.dest r b ∈ D.sources ∧
    (∀ v, r.label = some v → D.rank (D.dest r b) < D.rank r.source)

theorem canonicalFacts (hxw : D.x ≤ D.w) (hv : ∀ d ∈ D.c, ∀ l ∈ d, l.1 < D.w) :
    D.c_Facts := by
  have poison : D.sink ∈ D.sources := D.sourceOfNormal .poison
    (by simp [normalizeNode,query,terminalTarget])
  obtain ⟨s,hs,es⟩ := List.mem_map.mp poison
  refine ⟨D.sourceOfNormal (.selectW ⟨0,D.hw⟩) (by simp [normalizeNode,query]),
    ⟨s,hs,es,?_⟩, fun _ h _ q => D.c_labelBound hxw hv h q, ?_⟩
  · rw [D.c_row_eq hs, es]; rfl
  · intro t ht b
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    let u := decode D.c D.w D.x a
    have e : D.dest (encodedRow D.c D.w D.x D.hw D.hx a) b =
        encode D.c D.w D.x (compressedNext D.c D.w D.x D.hw D.hx u b) := by cases b <;> rfl
    rw [e]
    refine ⟨D.sourceOfNormal _ (CanonRows.normalizeNode_idempotent ..),?_⟩
    intro v q
    unfold rank
    rw [CanonRows.decode_encode]
    exact CanonRows.compressedNext_rank_lt D.c D.w D.x D.hw D.hx u v b q

variable {D} {f : D.Id → D.Index} {k : Nat}

theorem c_valid (h : D.c_Facts) (hf : D.Numbered f) (k : Nat) : DAGBits.Valid (D.graph f k) := by
  refine ⟨⟨_,rfl⟩,fun _ _ a b => Eq.trans a (Eq.symm b),
    ⟨_,rfl⟩,fun _ _ a b => Eq.trans a (Eq.symm b),?_⟩
  intro i
  have side (b : Bool) : DAGBits.GoodSide (D.graph f k) b i := by
    refine ⟨?_,?_,?_⟩
    · rintro j l ⟨r,hr,er,_,hj⟩ ⟨s,hs,es,_,hl⟩
      have := D.c_same hf hr hs (er.trans es.symm)
      subst s; exact hj.symm.trans hl
    · rintro j ⟨r,hr,rfl,⟨v,q⟩,rfl⟩
      obtain ⟨m,d⟩ := h.step r hr b
      exact hf.2.2.2 _ (D.c_sourceMem hr) _ m (d v q)
    · constructor
      · rintro ⟨j,r,hr,e,⟨v,q⟩,_⟩
        exact ⟨⟨v,h.bound r hr v q⟩,r,hr,e,q⟩
      · rintro ⟨v,r,hr,e,q⟩
        exact ⟨_,r,hr,e,⟨_,q⟩,rfl⟩
  refine ⟨?_,?_,side false,side true⟩
  · rintro v w ⟨r,hr,er,qr⟩ ⟨s,hs,es,qs⟩
    have := D.c_same hf hr hs (er.trans es.symm)
    subst s
    exact Fin.ext (Option.some.inj (qr.symm.trans qs))
  · rintro hi ⟨v,r,hr,er,q⟩
    obtain ⟨s,hs,es,none⟩ := h.poison
    have := D.c_same hf hr hs (er.trans (hi.trans (congrArg f es.symm)))
    subst s; rw [none] at q; contradiction

theorem c_slotCard (f : D.Id → D.Index) (hk : k ≤ D.n) : (DAGBits.slots (D.graph f k)).card = k := by
  classical
  have eq : DAGBits.slots (D.graph f k) = Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [DAGBits.slots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    · rintro ⟨a,rfl⟩; exact a.isLt
  rw [eq,Finset.card_map,Finset.card_fin]

theorem c_toPath (h : D.c_Facts) (f : D.Id → D.Index) (k : Nat) {a t z}
    (p : D.Run a t z) (e : z = D.sink) :
    ∃ l, DAGBits.Path (D.graph f k) (f a) l ∧ D.trace l = t := by
  induction p with
  | stop r _ _ => exact ⟨[],.stop (congrArg f e),rfl⟩
  | step r v b t z hr q _ ih =>
    obtain ⟨l,pl,rfl⟩ := ih e
    let u : D.Index := ⟨v,h.bound r hr v q⟩
    exact ⟨(u,b)::l,.step ⟨r,hr,rfl,q⟩ ⟨r,hr,rfl,⟨v,q⟩,rfl⟩ pl,rfl⟩

theorem c_toRun (h : D.c_Facts) (hf : D.Numbered f) {i l}
    (p : DAGBits.Path (D.graph f k) i l) :
    ∀ a ∈ D.sources, f a = i → D.Run a (D.trace l) D.sink := by
  induction p with
  | stop hp =>
    intro a ha e
    obtain ⟨r,hr,er,q⟩ := h.poison
    have eq : a = r.source := hf.2.1 _ ha _ (D.c_sourceMem hr)
      (e.trans (hp.trans (congrArg f er.symm)))
    rw [eq,← er]
    exact .stop r hr q
  | @step i j v b l q edge _ ih =>
    intro a ha ea
    obtain ⟨r,hr,er,qr⟩ := q
    obtain ⟨s,hs,es,_,ej⟩ := edge
    have eq := D.c_same hf hr hs (er.trans es.symm)
    subst s
    rw [hf.2.1 _ ha _ (D.c_sourceMem hr) (ea.trans er.symm)]
    exact .step r v.val b (D.trace l) D.sink hr qr (ih _ (h.step r hr b).1 ej)

theorem c_conflict_iff (p : List (D.Index × Bool)) (v : D.Index) :
    DAGBits.Conflict p v ↔ Conflict (D.trace p) v.val := by
  have mem (b : Bool) : (v.val,b) ∈ D.trace p ↔ (v,b) ∈ p := by
    constructor
    · intro h
      obtain ⟨⟨u,d⟩,hm,eq⟩ := List.mem_map.mp h
      have he : u = v := Fin.ext (congrArg Prod.fst eq)
      have hd : d = b := congrArg Prod.snd eq
      subst u d; exact hm
    · intro h; exact List.mem_map.mpr ⟨(v,b),h,rfl⟩
  simp only [DAGBits.Conflict,Conflict,mem]

theorem c_blocker (h : D.c_Facts) (hf : D.Numbered f) (hk : k ≤ D.n) :
    D.Blocks k ↔ DAGBits.Blocked (D.graph f k) := by
  classical
  unfold DAGBits.Blocked
  rw [c_slotCard f hk]
  constructor
  · rintro ⟨S,sz,block⟩
    let T := Finset.univ.filter fun a : D.Index => a.val ∈ S
    have st : T.card ≤ S.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ ha => (Finset.mem_filter.mp ha).2) (fun _ _ _ _ he => Fin.ext he)
    refine ⟨T,st.trans sz,?_⟩
    rintro ⟨i,p,ri,path,free⟩
    have run := c_toRun h hf path D.start h.root (Eq.symm ri)
    obtain ⟨v,hv,cv⟩ := block _ run
    obtain ⟨⟨a,b⟩,_,eq⟩ := List.mem_map.mp cv.1
    have ea : a.val = v := congrArg Prod.fst eq
    subst v
    exact free a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩) ((c_conflict_iff p a).mpr cv)
  · rintro ⟨S,sz,block⟩
    refine ⟨S.image Fin.val,Finset.card_image_le.trans sz,?_⟩
    intro t run
    obtain ⟨p,path,rfl⟩ := c_toPath h f k run rfl
    by_contra no
    exact block ⟨_,p,rfl,path,fun v hv cv =>
      no ⟨v.val,Finset.mem_image_of_mem _ hv,(c_conflict_iff p v).mp cv⟩⟩

theorem c_transport (h : D.c_Facts) (hf : D.Numbered f) (hk : k ≤ D.n) : D.Transport f k := by
  have vg := c_valid h hf k
  have eq := c_blocker h hf hk
  refine ⟨vg,c_slotCard f hk,?_,fun a ha _ p => c_toRun h hf p a ha rfl,
    fun p v => c_conflict_iff p v,eq,?_⟩
  · intro a ha t
    constructor
    · intro run; exact c_toPath h f k run rfl
    · rintro ⟨p,hp,rfl⟩; exact c_toRun h hf hp a ha rfl
  · exact (_root_.P06_DagBitstackVerifier.1 D.n (D.graph f k)).2.2.2.trans
      ⟨fun a => eq.mpr a.2, fun b => ⟨vg,eq.mp b⟩⟩

end SixPlane.Instance

open SixPlane

theorem solution : SixPlane.CanonicalStatement := by
  intro c w x hx hv
  let D := sparse c x
  let k := D.w + D.x
  obtain ⟨_,_,_,_,bounds,_,eq⟩ := _root_.P06_SparseQbfBlockerResult c w x hx hv
  obtain ⟨f,hf,hn,hk,_,len,sz,_⟩ := _root_.P06_QbfSixPlaneBridge c w x hx hv
  have h := D.canonicalFacts (Nat.le_add_right _ _) bounds
  have hp := D.numbered_position hf.1
  have tr := fun b (hb : b ≤ D.n) => Instance.c_transport h hp hb
  have out : reduce c x = D.word D.position k := D.emit_eq k
  have exactLen : (reduce c x).length = D.n + 1 + D.n*(6*D.n) := by
    rw [out]; exact (_root_.P06_DagBitstackVerifier.1 D.n (D.graph D.position k)).1
  refine ⟨hp,hn,hk,D.emit_eq,tr,exactLen,(exactLen.trans len.symm).le.trans sz,?_,
    (_root_.P06_DagBitstackVerifier.2.2 _).1⟩
  rw [out]
  exact (tr k hk).2.2.2.2.2.2.trans eq
