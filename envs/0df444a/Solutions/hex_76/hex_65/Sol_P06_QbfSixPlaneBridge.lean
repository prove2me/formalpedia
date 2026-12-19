-- Prove2me | solution 1 for P06_QbfSixPlaneBridge
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:02:48.860858+00:00
-- url     : https://prove2.me/submissions/ef468a33-96d6-427d-8322-1264876b166b

import Definitions.hex_20.hex_77.Def_P06_QbfSixPlaneModel
import Theorems.hex_c8.hex_09.Thm_P06_SparseQbfBlockerResult
import Theorems.hex_ec.hex_87.Thm_P06_DagBitstackVerifier
import Theorems.hex_65.hex_16.Thm_P06_EncodedQbfBlockerResult

namespace SixPlane
open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG

theorem allCodes (c : CNF) (w x : Nat) : (enumerateCodes c w x).Nodup := by
  classical
  have full : (enumerateCodes c w x).toFinset = Finset.univ := by
    ext a
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    rcases a with i | i | ⟨i,b⟩ | ⟨i,k⟩ | i | ⟨i,p,b⟩ | ⟨i,j⟩ | k <;>
      simp [enumerateCodes,terminalCode]
  have prodLen {α β : Type} (a : List α) (b : List β) :
      (a.product b).length = a.length*b.length := by simpa [SProd.sprod] using List.length_product a b
  apply List.dedup_eq_self.mp
  apply (List.dedup_sublist _).eq_of_length
  change (enumerateCodes c w x).toFinset.card = (enumerateCodes c w x).length
  rw [full,Finset.card_univ]
  simp [Code,enumerateCodes,prodLen]

/-- Break ties in decreasing rank by a distinct finite index. -/
theorem sorted (α : Type) [Fintype α] (r : α → Nat) {m : Nat} (h : Fintype.card α = m) :
    ∃ e : α ≃ Fin m, ∀ a b, r b < r a → e a < e b := by
  let key := fun a => toLex (OrderDual.toDual (r a), (Fintype.equivFin α a).val)
  have inj : Function.Injective key := by
    intro a b e
    exact (Fintype.equivFin α).injective (Fin.ext (congrArg (fun z => (ofLex z).2) e))
  let _ := LinearOrder.lift' key inj
  let e := (Fintype.orderIsoFinOfCardEq α h).symm
  refine ⟨e.toEquiv,fun a b hab => e.strictMono ?_⟩
  exact Prod.Lex.left _ _ hab

namespace Instance
variable (D : Instance)

theorem noDup : D.sources.Nodup := by
  have eq : D.sources = normalizedCodes D.c D.w D.x := by
    simp [sources,table,normalizedRows,List.map_map,Function.comp_def,encodedRow]
  rw [eq]
  exact (allCodes ..).filter _

theorem number : ∃ f, D.Numbered f := by
  classical
  let L := D.sources.toFinset
  have card : Fintype.card ↥L = D.table.length := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup D.noDup]
    simp [sources]
  obtain ⟨e,order⟩ := sorted ↥L (fun a => D.rank a.val) card
  have lt : D.table.length < D.n := by unfold n; omega
  let f := fun a => if h : a ∈ L then Fin.castLE lt.le (e ⟨a,h⟩) else ⟨D.table.length,lt⟩
  have app (a : D.Id) (h : a ∈ D.sources) : (f a).val = (e ⟨a,List.mem_toFinset.mpr h⟩).val := by
    simp [f,L,h]
  refine ⟨f,D.noDup,?_,?_,?_⟩
  · intro a ha b hb he
    have eq := congrArg Fin.val he
    rw [app a ha,app b hb] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  · intro i
    constructor
    · intro hi
      obtain ⟨a,ha⟩ := e.surjective ⟨i.val,hi⟩
      have hm := List.mem_toFinset.mp a.property
      exact ⟨a,hm,Fin.ext ((app a hm).trans (congrArg Fin.val ha))⟩
    · rintro ⟨a,ha,rfl⟩
      rw [app a ha]; exact Fin.isLt _
  · intro a ha b hb hr
    rw [Fin.lt_def,app a ha,app b hb]
    exact order _ _ hr

theorem sourceMem {r : D.Row} (h : r ∈ D.table) : r.source ∈ D.sources :=
  List.mem_map.mpr ⟨r,h,rfl⟩

theorem row_eq {r : D.Row} (h : r ∈ D.table) : r = encodedRow D.c D.w D.x D.hw D.hx r.source := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem same {f : D.Id → D.Index} (hf : D.Numbered f) {r s : D.Row}
    (hr : r ∈ D.table) (hs : s ∈ D.table) (eq : f r.source = f s.source) : r = s := by
  have e := hf.2.1 _ (D.sourceMem hr) _ (D.sourceMem hs) eq
  exact (D.row_eq hr).trans ((congrArg (encodedRow D.c D.w D.x D.hw D.hx) e).trans (D.row_eq hs).symm)

theorem labelBound (hxw : D.x ≤ D.w) (hv : ∀ d ∈ D.c, ∀ l ∈ d, l.1 < D.w)
    {r : D.Row} (hr : r ∈ D.table) {v : Nat} (q : r.label = some v) : v < D.n := by
  rw [D.row_eq hr] at q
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

structure Facts : Prop where
  root : D.start ∈ D.sources
  poison : ∃ r ∈ D.table, r.source = D.sink ∧ r.label = none
  bound : ∀ r ∈ D.table, ∀ v, r.label = some v → v < D.n
  step : ∀ r ∈ D.table, ∀ b, D.dest r b ∈ D.sources ∧
    (∀ v, r.label = some v → D.rank (D.dest r b) < D.rank r.source)

theorem facts (hxw : D.x ≤ D.w) (hv : ∀ d ∈ D.c, ∀ l ∈ d, l.1 < D.w) :
    D.Facts ∧ D.table.length ≤ 3*D.w + 10*D.x + (D.c.length+1)*(maxWidth D.c+1)+4 := by
  obtain ⟨_,sz,cover,_,decr,closed⟩ :=
    _root_.P06_EncodedQbfBlockerResult D.c D.w D.x D.hw D.hx hxw hv
  obtain ⟨r,hr,er⟩ := cover (.selectW ⟨0,D.hw⟩) (by simp [normalizeNode,query])
  obtain ⟨s,hs,es⟩ := cover .poison (by simp [normalizeNode,query,terminalTarget])
  refine ⟨⟨List.mem_map.mpr ⟨r,hr,er⟩, ⟨s,hs,es,?_⟩, fun _ h _ q => D.labelBound hxw hv h q, ?_⟩, sz⟩
  · rw [D.row_eq hs, es]; rfl
  · intro t ht b
    obtain ⟨left,right⟩ := closed t ht
    cases b
    · exact ⟨List.mem_map.mpr left,fun v q => (decr t ht v q).1⟩
    · exact ⟨List.mem_map.mpr right,fun v q => (decr t ht v q).2⟩

variable {D} {f : D.Id → D.Index} {k : Nat}

theorem valid (h : D.Facts) (hf : D.Numbered f) (k : Nat) : DAGBits.Valid (D.graph f k) := by
  refine ⟨⟨_,rfl⟩,fun _ _ a b => Eq.trans a (Eq.symm b),
    ⟨_,rfl⟩,fun _ _ a b => Eq.trans a (Eq.symm b),?_⟩
  intro i
  have side (b : Bool) : DAGBits.GoodSide (D.graph f k) b i := by
    refine ⟨?_,?_,?_⟩
    · rintro j l ⟨r,hr,er,_,hj⟩ ⟨s,hs,es,_,hl⟩
      have := D.same hf hr hs (er.trans es.symm)
      subst s; exact hj.symm.trans hl
    · rintro j ⟨r,hr,rfl,⟨v,q⟩,rfl⟩
      obtain ⟨m,d⟩ := h.step r hr b
      exact hf.2.2.2 _ (D.sourceMem hr) _ m (d v q)
    · constructor
      · rintro ⟨j,r,hr,e,⟨v,q⟩,_⟩
        exact ⟨⟨v,h.bound r hr v q⟩,r,hr,e,q⟩
      · rintro ⟨v,r,hr,e,q⟩
        exact ⟨_,r,hr,e,⟨_,q⟩,rfl⟩
  refine ⟨?_,?_,side false,side true⟩
  · rintro v w ⟨r,hr,er,qr⟩ ⟨s,hs,es,qs⟩
    have := D.same hf hr hs (er.trans es.symm)
    subst s
    exact Fin.ext (Option.some.inj (qr.symm.trans qs))
  · rintro hi ⟨v,r,hr,er,q⟩
    obtain ⟨s,hs,es,none⟩ := h.poison
    have := D.same hf hr hs (er.trans (hi.trans (congrArg f es.symm)))
    subst s; rw [none] at q; contradiction

theorem slotCard (f : D.Id → D.Index) (hk : k ≤ D.n) : (DAGBits.slots (D.graph f k)).card = k := by
  classical
  have eq : DAGBits.slots (D.graph f k) = Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [DAGBits.slots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    · rintro ⟨a,rfl⟩; exact a.isLt
  rw [eq,Finset.card_map,Finset.card_fin]

theorem toPath (h : D.Facts) (f : D.Id → D.Index) (k : Nat) {a t z}
    (p : D.Run a t z) (e : z = D.sink) :
    ∃ l, DAGBits.Path (D.graph f k) (f a) l ∧ D.trace l = t := by
  induction p with
  | stop r _ _ => exact ⟨[],.stop (congrArg f e),rfl⟩
  | step r v b t z hr q _ ih =>
    obtain ⟨l,pl,rfl⟩ := ih e
    let u : D.Index := ⟨v,h.bound r hr v q⟩
    exact ⟨(u,b)::l,.step ⟨r,hr,rfl,q⟩ ⟨r,hr,rfl,⟨v,q⟩,rfl⟩ pl,rfl⟩

theorem toRun (h : D.Facts) (hf : D.Numbered f) {i l}
    (p : DAGBits.Path (D.graph f k) i l) :
    ∀ a ∈ D.sources, f a = i → D.Run a (D.trace l) D.sink := by
  induction p with
  | stop hp =>
    intro a ha e
    obtain ⟨r,hr,er,q⟩ := h.poison
    have eq : a = r.source := hf.2.1 _ ha _ (D.sourceMem hr)
      (e.trans (hp.trans (congrArg f er.symm)))
    rw [eq,← er]
    exact .stop r hr q
  | @step i j v b l q edge _ ih =>
    intro a ha ea
    obtain ⟨r,hr,er,qr⟩ := q
    obtain ⟨s,hs,es,_,ej⟩ := edge
    have eq := D.same hf hr hs (er.trans es.symm)
    subst s
    rw [hf.2.1 _ ha _ (D.sourceMem hr) (ea.trans er.symm)]
    exact .step r v.val b (D.trace l) D.sink hr qr (ih _ (h.step r hr b).1 ej)

theorem conflict_iff (p : List (D.Index × Bool)) (v : D.Index) :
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

theorem blocker (h : D.Facts) (hf : D.Numbered f) (hk : k ≤ D.n) :
    D.Blocks k ↔ DAGBits.Blocked (D.graph f k) := by
  classical
  unfold DAGBits.Blocked
  rw [slotCard f hk]
  constructor
  · rintro ⟨S,sz,block⟩
    let T := Finset.univ.filter fun a : D.Index => a.val ∈ S
    have st : T.card ≤ S.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ ha => (Finset.mem_filter.mp ha).2) (fun _ _ _ _ he => Fin.ext he)
    refine ⟨T,st.trans sz,?_⟩
    rintro ⟨i,p,ri,path,free⟩
    have run := toRun h hf path D.start h.root (Eq.symm ri)
    obtain ⟨v,hv,cv⟩ := block _ run
    obtain ⟨⟨a,b⟩,_,eq⟩ := List.mem_map.mp cv.1
    have ea : a.val = v := congrArg Prod.fst eq
    subst v
    exact free a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩) ((conflict_iff p a).mpr cv)
  · rintro ⟨S,sz,block⟩
    refine ⟨S.image Fin.val,Finset.card_image_le.trans sz,?_⟩
    intro t run
    obtain ⟨p,path,rfl⟩ := toPath h f k run rfl
    by_contra no
    exact block ⟨_,p,rfl,path,fun v hv cv =>
      no ⟨v.val,Finset.mem_image_of_mem _ hv,(conflict_iff p v).mp cv⟩⟩

theorem transport (h : D.Facts) (hf : D.Numbered f) (hk : k ≤ D.n) : D.Transport f k := by
  have vg := valid h hf k
  have eq := blocker h hf hk
  refine ⟨vg,slotCard f hk,?_,fun a ha _ p => toRun h hf p a ha rfl,
    fun p v => conflict_iff p v,eq,?_⟩
  · intro a ha t
    constructor
    · intro run; exact toPath h f k run rfl
    · rintro ⟨p,hp,rfl⟩; exact toRun h hf hp a ha rfl
  · exact (_root_.P06_DagBitstackVerifier.1 D.n (D.graph f k)).2.2.2.trans
      ⟨fun a => eq.mpr a.2, fun b => ⟨vg,eq.mp b⟩⟩

end Instance

theorem width_bound (c : CNF) (r : Nat → Nat) :
    maxWidth (SparseBlocker.relabel r c) ≤ c.flatten.length := by
  induction c with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    simp only [SparseBlocker.relabel,List.map_cons,maxWidth,List.length_map,List.flatten_cons,
      List.length_append] at ih ⊢
    exact max_le (Nat.le_add_right ..) (ih.trans (Nat.le_add_left ..))

end SixPlane

open SixPlane QueryDAG.FiniteGridChecker

theorem solution : SixPlane.Statement := by
  intro c w x hx hv
  obtain ⟨hw,hx',_,_,bounds,_,eq⟩ := _root_.P06_SparseQbfBlockerResult c w x hx hv
  let D := sparse c x
  let k := D.w + D.x
  obtain ⟨h,sz⟩ := D.facts (Nat.le_add_right _ _) bounds
  obtain ⟨f,hf⟩ := D.number
  have hk : k ≤ D.n := by unfold k Instance.n; omega
  have hn : D.n ≤ nodeBound c := by
    have wd : maxWidth D.c ≤ c.flatten.length := width_bound c _
    have len : D.c.length = c.length := by simp [D,sparse,SparseBlocker.compact,SparseBlocker.relabel]
    have area := Nat.mul_le_mul_left (D.c.length+1) (Nat.add_le_add_right wd 1)
    change D.w = _ at hw
    change D.x = _ at hx'
    unfold Instance.n nodeBound
    rw [len] at area sz
    omega
  have trans := fun b (hb : b ≤ D.n) => Instance.transport h hf hb
  have exactSize : (D.word f k).length = D.n + 1 + D.n*(6*D.n) :=
    (_root_.P06_DagBitstackVerifier.1 D.n (D.graph f k)).1
  refine ⟨f,hf,hn,hk,trans,exactSize,?_,?_,(_root_.P06_DagBitstackVerifier.2.2 _).1⟩
  · rw [exactSize]
    unfold bitBound
    apply Nat.add_le_add (Nat.succ_le_succ hn)
    rw [Nat.mul_comm D.n (6*D.n)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn) hn
  · exact (trans k hk).2.2.2.2.2.2.trans eq
