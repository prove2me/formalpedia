-- Prove2me | solution 1 for DynApproxIdx.Main.native_indexed_clipped_interval_decision
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T13:46:53.086964+00:00
-- url     : https://prove2.me/submissions/83f000ef-ad6e-4ca8-99ac-9bb23851abd9

import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_f0.hex_89.Thm_DynApproxIdx_Main_indexed_seed_interval_reporting
import Definitions.hex_35.hex_47.Def_DynApproxIdx_Main_NativeClippedInterval
import Theorems.hex_e4.hex_f9.Thm_DynApproxIdx_Main_native_clipped_interval_candidate_lookup
import Theorems.hex_c1.hex_bd.Thm_DynApproxIdx_Main_native_clipped_anchor_edge_coordinates
import Theorems.hex_ee.hex_4b.Thm_DynApproxIdx_Main_native_measured_anchor_allocation
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeApproximateStart DynApproxIdx.Main.NativeApproximatePath
open DynApproxIdx.Main.NativePersistentLCE DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeFragmentSplit
open DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.ErrataDivergence (lcp)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAt rowAddress)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private abbrev W:=List ParseSymbol
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192



open DynApproxIdx.Main.NativeIntervalLookup
private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : ∀j,128≤j → j<q → d.mem j=s.mem j) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f (p+5) (by omega) (by omega)];exact ia h1
    · rw [f (p+6) (by omega) (by omega)];exact ib h2


private theorem transRow {R q adr name inv op xs a} {s d:NatState} (ok:RowSource R q adr name inv op xs a s.mem)
    (keep:∀j,128≤j → j<q → d.mem j=s.mem j):RowSource R q adr name inv op xs a d.mem:=by
  refine {ok with entry:=?_,tree:=?_}
  · intro j;have lo:=ok.low;have hi:=ok.endRow;have small:=j.2
    exact (keep _ (by simp [rowAddress];omega) (by simp [rowAddress];omega)).trans (ok.entry j)
  · obtain ⟨row,t,decode⟩:=a;cases t with
    | none=>trivial
    | some t=>exact ⟨treeFrame _ ok.tree.1 keep,ok.tree.2⟩
private theorem transDirectory {R q ta tb name inv} {s d:NatState} (da db:ℕ) (xs ys:W) (rs:List Round)
    (ok:Directory R q ta tb name inv s.mem da db xs ys rs) (keep:∀j,128≤j → j<q → d.mem j=s.mem j):
    Directory R q ta tb name inv d.mem da db xs ys rs:=by
  induction rs generalizing da db xs ys with
  | nil=>
    obtain ⟨a,b⟩:=ok
    exact ⟨{a with stored:=(keep ta a.low a.high).trans a.stored},{b with stored:=(keep tb b.low b.high).trans b.stored}⟩
  | cons h t ih=>exact ⟨transRow ok.1 keep,transRow ok.2.1 keep,ih _ _ _ _ ok.2.2⟩
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : V R s (.lit x) x := ⟨bound,rfl⟩
private theorem regV {R : ℕ} (s : NatState) (r x : ℕ) (lo : r<64) (bound : x<R) (eq : s.mem r=x) : V R s (reg r) x := ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem plusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.add l.2 r.2⟩
private theorem loadV {R j x : ℕ} {s : NatState} {e : Expr} (addr : V R s e j) (high : 128 ≤ j) (bound : x<R) (eq : s.mem j=x) : V R s (.load e) x := by
  have v : s.mem (e.eval s.mem)=x := addr.2 ▸ eq
  exact ⟨⟨addr.1,Or.inr (addr.2 ▸ high),v.trans_lt bound⟩,v⟩
private theorem setV {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by obtain ⟨fit,rfl⟩:=v;exact .set fit
private theorem storeV {R x j : ℕ} {s : NatState} {a e : Expr} (addr : V R s a j) (high : 128 ≤ j) (v : V R s e x) :
    BEval R (.store a e) s 1 (s.put j x) := by
  have ev : BEval R (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem)) := .store addr.1 (Or.inr (addr.2 ▸ high)) v.1
  rwa [addr.2,v.2] at ev

private theorem minusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a-b) (x-y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.sub l.2 r.2⟩

open DynApproxIdx.Main.NativeClippedInterval
private theorem growTree {R C b q p : ℕ} {measure : Bin→Summary} {m : ℕ→ℕ} (t : Bin) (le:b ≤ q) (h:treeAt R C b measure m p t) :
    treeAt R C q measure m p t := by
  induction t generalizing p with
  | tip=>exact ⟨h.1,h.2.1.trans le,h.2.2.1,h.2.2.2.1.trans le,h.2.2.2.2⟩
  | fork deg a z ia iz=>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,ha,hz⟩:=h
    exact ⟨pl,ph.trans le,cl,ch.trans le,record,eqc,small,ia ha,iz hz⟩
private theorem growRow {R b q adr name inv op xs a m} (le:b ≤ q) (h:RowSource R b adr name inv op xs a m) :
    RowSource R q adr name inv op xs a m := by
  refine {h with endRow:=h.endRow.trans le,tree:=?_}
  obtain ⟨_,t,_⟩:=a;cases t with
  | none=>trivial
  | some t=>exact ⟨growTree t le h.tree.1,h.tree.2⟩
private theorem growDirectory {R b q ta tb name inv m} (le:b ≤ q) (da db:ℕ) (xs ys:W) (rs:List Round)
    (ok:Directory R b ta tb name inv m da db xs ys rs) : Directory R q ta tb name inv m da db xs ys rs := by
  induction rs generalizing da db xs ys with
  | nil=>obtain ⟨a,z⟩:=ok;exact ⟨{a with high:=a.high.trans_le le},{z with high:=z.high.trans_le le}⟩
  | cons h t ih=>exact ⟨growRow le ok.1,growRow le ok.2.1,ih _ _ _ _ ok.2.2⟩
private theorem word {R q i v : ℕ} {s : NatState} (qlo:128 ≤ q) (high:q+63<R) (idx:i ≤ 62) (qptr:s.mem 37=q) (stored:s.mem (q+i)=v) (small:v<R) :
    V R s (get i) v := loadV (plusV (regV _ _ _ (by decide) (by omega) qptr) (litV _ i (by omega))) (by omega) small stored
private theorem writeWord {R q i v : ℕ} {s : NatState} {e : Expr} (qlo:128 ≤ q) (high:q+63<R) (idx:i ≤ 62) (qptr:s.mem 37=q) (val:V R s e v) :
    BEval R (NativeApproximateStart.put i e) s 1 (s.put (q+i) v) :=
  storeV (plusV (regV _ _ _ (by decide) (by omega) qptr) (litV _ i (by omega))) (by omega) val
private def SetupFrame (q : ℕ) (s t : NatState) :=
  ∀ x,x∉([31,32,33,34,35]:List ℕ).toFinset → (x<q+60 ∨ q+63 ≤ x) → t.mem x=s.mem x
private structure Installed (j : NativeClippedInterval.Job) (s : NatState) : Prop where
  base : s.mem 31=j.base
  tree : s.mem 32=j.root
  alpha : s.mem 33=j.alpha
  radius : s.mem 34=j.depth+j.reach
  count : s.mem 35=IndexedAnchorRows.counted j.tree
  mode : s.mem (j.query.q+60)=(if j.query.edit then 1 else 0)
  lo : s.mem (j.query.q+61)=j.query.lo
  hi : s.mem (j.query.q+62)=j.query.hi
private theorem setUp {j : NativeClippedInterval.Job} {R : ℕ} {s : NatState} (bound:Bounds j R) (src:NativeClippedInterval.Input j R s) :
    ∃ t,BEval R setup s 8 t ∧ Installed j t ∧ SetupFrame j.query.q s t ∧ t.input=s.input ∧ t.output=s.output := by
  let a:=j.query;let q:=a.q
  have large:128 ≤ q:=bound.valid.1.floor
  have upper:q+63<R:=bound.ceiling
  have anchor:=src.anchor
  let flag:=if a.edit then 1 else 0
  have modeFit:flag<R:=by unfold flag;split <;>omega
  have modes:=regV (R:=R) s 31 flag (by decide) modeFit anchor.canEdit
  let t1:=s.put (q+60) flag
  let t2:=t1.put (q+61) a.lo
  let t3:=t2.put (q+62) a.hi
  let t4:=t3.put 31 j.base
  let t5:=t4.put 32 j.root
  let t6:=t5.put 33 j.alpha
  let t7:=t6.put 34 (j.depth+j.reach)
  let t8:=t7.put 35 (IndexedAnchorRows.counted j.tree)
  have f1 (x : ℕ) (l:x<q+60 ∨ q+63 ≤ x) : t1.mem x=s.mem x:=keep _ _ _ _ (by omega)
  have f2 (x : ℕ) (l:x<q+60 ∨ q+63 ≤ x) : t2.mem x=s.mem x:=(keep _ _ _ _ (by omega)).trans (f1 _ l)
  have f3 (x : ℕ) (l:x<q+60 ∨ q+63 ≤ x) : t3.mem x=s.mem x:=(keep _ _ _ _ (by omega)).trans (f2 _ l)
  have f4 (x : ℕ) (n:x≠31) (l:x<q+60 ∨ q+63 ≤ x) : t4.mem x=s.mem x:=(keep _ _ _ _ n).trans (f3 _ l)
  have f5 (x : ℕ) (n:x≠31 ∧ x≠32) (l:x<q+60 ∨ q+63 ≤ x) : t5.mem x=s.mem x:=(keep _ _ _ _ n.2).trans (f4 _ n.1 l)
  have f6 (x : ℕ) (n:x≠31 ∧ x≠32 ∧ x≠33) (l:x<q+60 ∨ q+63 ≤ x) : t6.mem x=s.mem x:=(keep _ _ _ _ n.2.2).trans (f5 _ ⟨n.1,n.2.1⟩ l)
  have f7 (x : ℕ) (n:x≠31 ∧ x≠32 ∧ x≠33 ∧ x≠34) (l:x<q+60 ∨ q+63 ≤ x) : t7.mem x=s.mem x:=(keep _ _ _ _ n.2.2.2).trans (f6 _ ⟨n.1,n.2.1,n.2.2.1⟩ l)
  have vb:j.base<R:=by have :=bound.buffer;change _ ≤ q at this;omega
  have p45:s.mem (q+45)=j.base:=src.config 5 (by change 5<9;decide) (by decide)
  have p54:s.mem (q+54)=j.root:=src.treeParams 0 (by change 0<4;decide)
  have p55:s.mem (q+55)=j.alpha:=src.treeParams 1 (by change 1<4;decide)
  have p56:s.mem (q+56)=j.depth+j.reach:=src.treeParams 2 (by change 2<4;decide)
  have p57:s.mem (q+57)=IndexedAnchorRows.counted j.tree:=src.treeParams 3 (by change 3<4;decide)
  have e1:=writeWord (i:=60) large upper (by decide) anchor.temp modes
  have e2:=writeWord (i:=61) large upper (by decide) ((f1 _ (.inl (by omega))).trans anchor.temp) (regV t1 50 a.lo (by decide) bound.valid.1.numbers.2.2.2.1 ((f1 _ (.inl (by omega))).trans src.lower))
  have e3:=writeWord (i:=62) large upper (by decide) ((f2 _ (.inl (by omega))).trans anchor.temp) (regV t2 51 a.hi (by decide) bound.valid.1.numbers.2.2.2.2 ((f2 _ (.inl (by omega))).trans src.upper))
  have e4:=setV (r:=31) (word (i:=45) large upper (by decide) ((f3 _ (.inl (by omega))).trans anchor.temp) ((f3 _ (.inl (by omega))).trans p45) vb)
  have e5:=setV (r:=32) (word (i:=54) large upper (by decide) ((f4 _ (by decide) (.inl (by omega))).trans anchor.temp) ((f4 _ (by omega) (.inl (by omega))).trans p54) bound.root)
  have e6:=setV (r:=33) (word (i:=55) large upper (by decide) ((f5 _ (by decide) (.inl (by omega))).trans anchor.temp) ((f5 _ (by omega) (.inl (by omega))).trans p55) bound.alpha)
  have e7:=setV (r:=34) (word (i:=56) large upper (by decide) ((f6 _ (by decide) (.inl (by omega))).trans anchor.temp) ((f6 _ (by omega) (.inl (by omega))).trans p56) bound.radius)
  have e8:=setV (r:=35) (word (i:=57) large upper (by decide) ((f7 _ (by decide) (.inl (by omega))).trans anchor.temp) ((f7 _ (by omega) (.inl (by omega))).trans p57) bound.count)
  refine ⟨t8,.seq (.seq e1 (.seq e2 (.seq e3 (.skip _)))) (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8 (.skip _)))))),?_,?_,rfl,rfl⟩
  · constructor <;> simp [t8,t7,t6,t5,t4,t3,t2,t1,NatState.put,q,a,flag] <;> first | rfl | (repeat' rw [Function.update_of_ne (by change _ ≠ _;change 128 ≤ j.query.q at large;omega)])
  · intro x nx gap;simp at nx;exact (keep _ _ _ _ (by tauto)).trans (f7 _ (by tauto) gap)
private def EndFrame (q : ℕ) (s d : NatState) := ∀x,x≠31 → x≠50 → x≠51 → x≠q+46 → d.mem x=s.mem x
private theorem finishRun {j : NativeClippedInterval.Job} {R : ℕ} {s : NatState} (b:Bounds j R) (qp:s.mem 37=j.query.q)
    (base:s.mem (j.query.q+45)=j.base) (p:s.mem 31=j.base+j.query.catalog.edges.length)
    (mode:s.mem (j.query.q+60)=(if j.query.edit then 1 else 0)) (lo:s.mem (j.query.q+61)=j.query.lo) (hi:s.mem (j.query.q+62)=j.query.hi) :
    ∃ t,BEval R NativeClippedInterval.finish s 4 t ∧ EndFrame j.query.q s t ∧
      t.mem 31=(if j.query.edit then 1 else 0) ∧ t.mem 50=j.query.lo ∧ t.mem 51=j.query.hi ∧
      t.mem (j.query.q+46)=j.query.catalog.edges.length ∧ t.input=s.input ∧ t.output=s.output := by
  let a:=j.query;let q:=a.q;let flag:=if a.edit then 1 else 0
  have large:128 ≤ q:=b.valid.1.floor;have ceiling:q+63<R:=b.ceiling
  have stop:=b.valid.1.edgeRange.2;change j.base+a.catalog.edges.length ≤ q at stop
  have vb:=word (i:=45) large ceiling (by decide) qp base (by omega)
  have vp:=regV (R:=R) s 31 _ (by decide) (by change j.base+a.catalog.edges.length<R;omega) p
  have num : V R s (reg 31-get 45) a.catalog.edges.length := by simpa using minusV vp vb
  let t1:=s.put (q+46) a.catalog.edges.length
  let t2:=t1.put 31 flag
  let t3:=t2.put 50 a.lo
  let t4:=t3.put 51 a.hi
  have f1 (x : ℕ) (h:x≠q+46) : t1.mem x=s.mem x:=keep _ _ _ _ h
  have f2 (x : ℕ) (h:x≠q+46) (u:x≠31) : t2.mem x=s.mem x:=(keep _ _ _ _ u).trans (f1 _ h)
  have f3 (x : ℕ) (h:x≠q+46) (u:x≠31) (v:x≠50) : t3.mem x=s.mem x:=(keep _ _ _ _ v).trans (f2 _ h u)
  have e1:=writeWord (i:=46) large ceiling (by decide) qp num
  have e2:=setV (r:=31) (word (i:=60) large ceiling (by decide) ((f1 _ (by omega)).trans qp) ((f1 _ (by omega)).trans mode)
    (by change flag<R;unfold flag;split <;>omega))
  have e3:=setV (r:=50) (word (i:=61) large ceiling (by decide) ((f2 _ (by omega) (by decide)).trans qp) ((f2 _ (by omega) (by omega)).trans lo) b.valid.1.numbers.2.2.2.1)
  have e4:=setV (r:=51) (word (i:=62) large ceiling (by decide) ((f3 _ (by omega) (by decide) (by decide)).trans qp) ((f3 _ (by omega) (by omega) (by omega)).trans hi) b.valid.1.numbers.2.2.2.2)
  refine ⟨t4,.seq e1 (.seq e2 (.seq e3 (.seq e4 (.skip _)))),fun x n m l p=>(keep _ _ _ _ l).trans (f3 _ p n m),?_,?_,?_,?_,rfl,rfl⟩
  · simp [t4,t3,t2,NatState.put,flag,a]
  · simp [t4,t3,NatState.put,a]
  · simp [t4,NatState.put,a]
  · change t4.mem (q+46)=_
    rw [keep t3 _ _ _ (by omega),keep t2 _ _ _ (by omega),keep t1 _ _ _ (by omega)];simp [t1,NatState.put,a]
private theorem integrated : Spec := by
  intro σ j s bounds src
  let a:=j.query;let q:=a.q;let b:=j.base;let R:=cap σ
  have fit:=bounds.valid.1
  have low:128 ≤ q:=fit.floor
  have baseLow:128 ≤ b:=fit.edgeRange.1
  have upper:q+63<R:=bounds.ceiling
  have buf:b+j.reserve ≤ q:=bounds.buffer
  obtain ⟨u,prep,setup_,su,iu,ou⟩:=setUp bounds src
  have untouchedHigh (x : ℕ) (l:128 ≤ x) (h:x<b) : u.mem x=s.mem x:=su _ (by simp;(first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (.inl (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))))
  have storage:NativeAnchorEdgeBands.RowHeap R b j.root u j.tree:=by
    intro tree he
    exact (native_measured_anchor_allocation R b s).2.1 _ _ b u.mem (src.rootTree _ he) le_rfl untouchedHigh
  have beautiful:=native_clipped_anchor_edge_coordinates.2.1 j.word j.tree j.depth j.reach j.alpha bounds.sound bounds.source
  have equiv:NativeAnchorEdgeBands.out j.tree j.depth j.reach j.alpha=a.catalog.edges:=beautiful.1.trans bounds.edges.symm
  have enough:a.catalog.edges.length ≤ j.reserve:=equiv ▸ beautiful.2
  obtain ⟨n,t,cost,collect,emit⟩:=native_clipped_anchor_edge_coordinates.1 R b j.root j.depth j.reach j.alpha j.tree u baseLow (by change b+j.reserve<R;(first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))
    bounds.root bounds.radius bounds.alpha bounds.count setup_.base setup_.tree setup_.alpha setup_.radius setup_.count bounds.sound storage
  rw [equiv] at emit
  have high (x : ℕ) (l:128 ≤ x) (loc:x<b ∨ b+a.catalog.edges.length ≤ x) : t.mem x=u.mem x:=
    emit.frame _ (fun h=>by have :=(show ∀z∈NativeAnchorEdgeBands.outerRegs,z<64 by decide) _ h;(first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) loc
  have saved (x : ℕ) (l:q ≤ x) : t.mem x=u.mem x := high _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (.inr (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))))
  have regs (i : ℕ) (small:i<64) (clear:i∉NativeAnchorEdgeBands.outerRegs) (clearU:i∉([31,32,33,34,35]:List ℕ).toFinset) (np:i≠31) :
      t.mem i=s.mem i := (emit.frame _ clear np (.inl (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))))).trans (su _ clearU (.inl (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))))
  have qp:t.mem 37=q:=(regs _ (by decide) (by decide) (by decide) (by decide)).trans src.anchor.temp
  have header (x : ℕ) (l:q ≤ x) (end_:x<q+60) : t.mem x=s.mem x:=(saved _ l).trans (su _ (by simp;(first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (.inl end_))
  have addr:t.mem (q+45)=b:=(header _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans (src.config 5 (by change 5<9;decide) (by decide))
  obtain ⟨v,end_,fr,mode,lo,hi,number,iv,ov⟩:=finishRun bounds qp addr emit.ptr ((saved _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans setup_.mode)
    ((saved _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans setup_.lo) ((saved _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans setup_.hi)
  have stable (x : ℕ) (l:128 ≤ x) (lt:x<b) : v.mem x=s.mem x :=
    (fr _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans ((high _ l (.inl lt)).trans (untouchedHigh _ l lt))
  have permanent:=transDirectory a.da a.db _ _ _ src.directory stable
  have dir:=growDirectory (show b ≤ q by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) _ _ _ _ _ permanent
  have reg (z : ℕ) (l:z<64) (k:z∉NativeAnchorEdgeBands.outerRegs) (c:z∉([31,32,33,34,35]:List ℕ).toFinset) (safe:z≠31 ∧ z≠50 ∧ z≠51) :
      v.mem z=s.mem z:=(fr _ safe.1 safe.2.1 safe.2.2 (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans (regs _ l k c safe.1)
  have anchor:=src.anchor
  have ctx : NativeIntervalLookup.Context a R v:=by
    refine ⟨⟨?_,?_,?_,?_⟩,dir,⟨(reg _ (by decide) (by decide) (by decide) (by decide)).trans anchor.first,(reg _ (by decide) (by decide) (by decide) (by decide)).trans anchor.second,
      (reg _ (by decide) (by decide) (by decide) (by decide)).trans anchor.depth,(reg _ (by decide) (by decide) (by decide) (by decide)).trans anchor.temp,
      (reg _ (by decide) (by decide) (by decide) (by decide)).trans anchor.topA,(reg _ (by decide) (by decide) (by decide) (by decide)).trans anchor.topB,mode⟩⟩
    · intro i limit;change i<9 at limit
      by_cases eq:i=6
      · subst i;exact number
      · exact (fr _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans ((header _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans (src.config _ limit eq))
    · intro i il;have cl:=fit.cutRange.1;have ce:=bounds.cutEnd;change a.catalog.cutBase+a.catalog.cuts.length ≤ b at ce
      exact (stable _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans (src.cuts i il)
    · intro i il
      exact (fr _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by change b+i≠q+46;(first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans (emit.words i il)
    · intro i il;have cl:=fit.seedRange.1;have ce:=bounds.seedEnd;change a.catalog.seedBase+a.catalog.seeds.size ≤ b at ce
      exact (stable _ (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))) (by (first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans (src.seeds i il)
  obtain ⟨m,z,mb,run,ans,cz,fz,iz,oz,_⟩:=native_clipped_interval_candidate_lookup.1 σ a v bounds.valid ctx lo hi
  refine ⟨_,z,?_,.seq prep (.seq collect (.seq end_ run)),ans,cz,iz.trans (iv.trans (emit.inp.trans iu)),oz.trans (ov.trans (emit.output.trans ou)),?_⟩
  · unfold NativeClippedInterval.Job.ticks;dsimp [a] at mb;(first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega))
  · intro x keep
    obtain ⟨cl,co,cu,far,range,ne,tmp⟩:=keep
    simp only [List.mem_toFinset,List.mem_cons,List.mem_singleton,not_or] at cu
    exact (fz _ cl range).trans ((fr _ cu.1 cu.2.2.2.2.2.1 cu.2.2.2.2.2.2.1 ne).trans ((emit.frame _ co cu.1 (by change x<b ∨ b+j.reserve ≤ x at far;(first | omega | (dsimp only [a,b,q,R,NativeClippedInterval.Job.base] at *;omega)))).trans (su x (by simp;tauto) tmp)))
open IndexedFragmentKeys NamedFragmentLCE ReportingIntervals AnchorRect PMEdits.Main
private theorem hasRoom : NativeClippedInterval.program.room := by
  have collect:=native_clipped_anchor_edge_coordinates.2.2.2
  have lookup:=native_clipped_interval_candidate_lookup.2.2
  dsimp only [NativeClippedInterval.program,setup,preserve,loadTree,NativeClippedInterval.finish,cmds,stores,NativeApproximateStart.put,NativeApproximateStart.get,addr,Cmd.room,Expr.need]
  repeat' first | exact collect | exact lookup | apply And.intro | trivial | decide
private theorem machineRun {σ w : ℕ} {j : NativeClippedInterval.Job} {s : NatState} (bounds:Bounds j (cap σ)) (src:NativeClippedInterval.Input j (cap σ) s)
    (wide:8*(NativeClippedInterval.program.degree+1)*Nat.clog 2 (σ+3) ≤ w)
    (machine:DynBrooks.Program) (ω:ℕ→BitVec w) (pc:ℕ) (c:DynBrooks.Config w) (entry:c.pc=pc)
    (code:At machine pc (NativeClippedInterval.program.emit.code pc)) (start:Matches s (view c)) :
    MachineResult j machine ω pc c j.query.answer := by
  obtain ⟨k,t,b,ev,bit,_,inp,out,saved⟩:=integrated σ j s bounds src
  obtain ⟨n,lim,last,state,inside,resources⟩:=native_command_link _ hasRoom σ w wide s t k ev machine ω pc c entry code start
  refine ⟨n,lim.trans (Nat.mul_le_mul_left _ b),last,(state.mem 22 (.inl (by decide))).trans bit,state.input.trans (inp.trans start.input.symm),state.output.trans (out.trans start.output.symm),?_,fun i h=>(inside i h).2.2,resources⟩
  exact fun x ext hx=>BitVec.eq_of_toNat_eq ((state.mem x ext).trans ((saved x hx).trans (start.mem x ext).symm))
private theorem observed : IndexedSpec := by
  intro P k ops layer hk hm path base fin w ww ω κ capP beta alpha reach
  obtain ⟨steps,qs,slots,v,pattern,all⟩:=indexed_seed_interval_reporting P k ops layer hk hm path base fin w ww ω κ
  refine ⟨steps,qs,slots,v,pattern,?_⟩
  intro j TL localLayer names a sameP sameK kind depth rad window TLpath TLbase TLfin pn tn keys cuts order hi localPath localBase localFin tokens σ s bounds input wide machine pc c entry code start
  have real:=((all a.T TL TLpath TLbase TLfin names pn tn).1 a.lo a.hi order hi localLayer localPath localBase localFin).1
  have pn':∀x∈symbols (build (a.P.map ParseSymbol.letter) ops),x∈names:=by rwa [sameP]
  have lookup:=native_clipped_interval_candidate_lookup.2.1 a ops names pn' tn
  have edges:a.catalog.edges=ClippedAnchor.centers (localLayer v) v alpha reach:=by rw [←tokens,←depth,←rad,←window];exact bounds.edges
  rw [sameP,sameK,kind,keys,cuts,edges] at lookup
  exact ⟨a.answer,lookup ▸ real,machineRun bounds input wide machine ω pc c entry code start⟩
theorem solution : NativeClippedInterval.Spec ∧ NativeClippedInterval.IndexedSpec ∧ NativeClippedInterval.program.room := by
  exact ⟨integrated,observed,hasRoom⟩
