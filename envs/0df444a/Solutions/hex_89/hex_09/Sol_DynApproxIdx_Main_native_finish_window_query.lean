-- Prove2me | solution 1 for DynApproxIdx.Main.native_finish_window_query
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:35:47.180125+00:00
-- url     : https://prove2.me/submissions/d75c508b-5fe1-49f3-8495-a53d0f11952b

import Definitions.hex_ac.hex_7d.Def_DynApproxIdx_Main_NativeFinishWindowQuery
import Theorems.hex_6b.hex_9e.Thm_DynApproxIdx_Main_native_fixed_scale_window_query
import Theorems.hex_ac.hex_91.Thm_DynApproxIdx_Main_native_clear_reusable_query_parse_arenas
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFinishWindowQuery
open DynApproxIdx.Main.NativeFixedScaleWindowQuery (space)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header setAll rowAddress)
open DynApproxIdx.Main.FixedScaleQueryArena (frame top limit journal tempSide companion)
open DynApproxIdx.Main.NativeLiteralSliceEqual (Directory Round RowSource)
open DynApproxIdx.Main.NativeFragmentEndpoint
open DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.TemporarySideJournal (clear cleanFoot allowed logAt pop)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
private abbrev W:=List ParseSymbol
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
private abbrev Assignment := ℕ×Expr×ℕ
private def evaluate (seq : List Assignment) (s : NatState) : NatState :=
  seq.foldl (fun u x=>u.put x.1 x.2.2) s
private def verified (R : ℕ) : List Assignment→NatState→Prop
  | [],_ => True
  | (r,e,v)::xs,s => e.eval s.mem=v ∧ e.small R s.mem ∧ verified R xs (s.put r v)
private theorem exec {R} (xs : List Assignment) (s : NatState) (ok : verified R xs s) :
    BEval R (setAll (xs.map (fun x=>(x.1,x.2.1)))) s xs.length (evaluate xs s) := by
  induction xs generalizing s with
  | nil => exact .skip _
  | cons x xs ih =>
    obtain ⟨eq,small,tail⟩:=ok
    have fst : BEval R (.set x.1 x.2.1) s 1 (s.put x.1 x.2.2) := by rw [←eq];exact .set small
    change BEval R (.seq (.set x.1 x.2.1) (setAll (xs.map (fun x=>(x.1,x.2.1))))) s (xs.length+1) (evaluate xs (s.put x.1 x.2.2))
    rw [Nat.add_comm]
    exact .seq fst (ih _ tail)
private theorem unassigned {j} (xs : List Assignment) (s : NatState) (no : j∉xs.map Prod.fst) :
    (evaluate xs s).mem j=s.mem j := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have h : j≠x.1 ∧ j∉xs.map Prod.fst := by simpa only [List.map_cons,List.mem_cons,not_or] using no
    change (evaluate xs (s.put x.1 x.2.2)).mem j=s.mem j
    rw [ih _ h.2]
    simp [NatState.put,Function.update_of_ne h.1]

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

private def Cleared (base : ℕ) (xs : List ℕ) (s d : NatState) := d.input=s.input ∧ d.output=s.output ∧ d.mem 60=base ∧
  ∀j,j≠60 → (cleanFoot base xs j → d.mem j=0) ∧ (¬cleanFoot base xs j → d.mem j=s.mem j)

private theorem clearing (base R : ℕ) (xs : List ℕ) (s : NatState) (floor : 128 ≤ base) (room : base+xs.length<R)
    (end_ : s.mem 60=base+xs.length) (start : s.mem 61=base) (data : logAt base xs s.mem) (legal : allowed R base xs) :
    ∃ d,BEval R clear s (4*xs.length+1) d ∧ Cleared base xs s d := by
  induction xs using List.reverseRecOn generalizing s with
  | nil=>
    simp only [List.length_nil,Nat.add_zero] at room end_
    refine ⟨s,.stop ⟨(regV _ _ _ (by decide) room start).1,(regV _ _ _ (by decide) room end_).1⟩ (by change s.mem 60 ≤ s.mem 61;omega),rfl,rfl,end_,?_⟩
    intro j neq;exact ⟨by simp [cleanFoot],fun _=>rfl⟩
  | append_singleton ys a ih=>
    let ix:=base+ys.length
    have length : (ys++[a]).length=ys.length+1:=by simp
    rw [length] at room end_
    have last : s.mem ix=a := by simpa [ix] using data ys.length (by simp)
    obtain ⟨ahi,afit,away⟩:=legal a (by simp)
    rw [length] at away
    have diff : a≠ix := by dsimp [ix];omega
    let u:=s.put 60 ix
    let v:=u.put a 0
    let f:=v.put ix 0
    have pointer : u.mem 60=ix := by simp [u,NatState.put]
    have atIx : u.mem ix=a := (keep s _ _ _ (by dsimp [ix];omega)).trans last
    have bp:=regV (R:=R) u 60 ix (by decide) (by dsimp [ix];omega) pointer
    have iv : v.mem 60=ix := (keep u _ _ _ (by omega)).trans pointer
    have decrement : V R s (reg 60-1) ix :=
      ⟨⟨(regV _ _ _ (by decide) room end_).1,by change 1<R;omega⟩,by change s.mem 60-1=base+ys.length;omega⟩
    have one : BEval R pop s 3 f := .seq (setV decrement) (.seq (storeV (loadV bp (by dsimp [ix];omega) afit atIx) ahi (litV _ 0 (by omega)))
      (storeV (regV _ _ _ (by decide) (by dsimp [ix];omega) iv) (by dsimp [ix];omega) (litV _ 0 (by omega))))
    have same {j : ℕ} (r : j≠60) (a' : j≠a) (i' : j≠ix) : f.mem j=s.mem j :=
      (keep v _ _ _ i').trans ((keep u _ _ _ a').trans (keep s _ _ _ r))
    have clearedA : f.mem a=0 := by simp [f,v,NatState.put,Function.update_of_ne diff]
    have clearedI : f.mem ix=0 := by simp [f,NatState.put]
    have nextEnd : f.mem 60=ix := (keep v _ _ _ (by dsimp [ix];omega)).trans iv
    have short : logAt base ys f.mem := by
      intro j hj
      rw [same (by omega) (by omega) (by dsimp [ix];omega)]
      exact (data j (by simp;omega)).trans (List.getElem_append_left hj)
    have allowed' : allowed R base ys := by
      intro j hj;obtain ⟨z,up,gap⟩:=legal j (by simp [hj]);rw [length] at gap;exact ⟨z,up,by omega⟩
    obtain ⟨d,tail_,di,doo,final_,frame⟩:=ih f (by omega) nextEnd ((same (by decide) (by omega) (by dsimp [ix];omega)).trans start) short allowed'
    have run_ : BEval R clear s (1+3+(4*ys.length+1)) d := .more ⟨(regV _ _ _ (by decide) (by omega) start).1,(regV _ _ _ (by decide) room end_).1⟩
      (by change s.mem 61 < s.mem 60;omega) one tail_
    refine ⟨d,by simpa only [clear,length,show 4*(ys.length+1)+1=1+3+(4*ys.length+1) by omega] using run_,di,doo,final_,?_⟩
    intro j ne
    have localEq : cleanFoot base (ys++[a]) j ↔ cleanFoot base ys j ∨ j=a ∨ j=ix := by
      unfold cleanFoot ix;simp only [List.mem_append,List.mem_singleton,length];
      by_cases was : j∈ys <;>by_cases eq : j=a <;>simp only [was,eq,true_or,or_true,false_or,or_false]
      omega
    obtain ⟨cl,fr⟩:=frame j ne
    constructor
    · intro hit
      by_cases was : cleanFoot base ys j
      · exact cl was
      · rw [fr was];rcases localEq.mp hit with h|rfl|rfl
        · exact False.elim (was h)
        · exact clearedA
        · exact clearedI
    · intro no
      have avoid:=mt localEq.mpr no
      exact (fr (fun h=>avoid (.inl h))).trans (same ne (fun h=>avoid (.inr (.inl h))) (fun h=>avoid (.inr (.inr h))))


private def expected (U H k hi n : ℕ) : List Assignment :=
  restoreValues.zip [U,H,limit U H,frame U H,journal U H+n,journal U H,top U H,hi,
    companion U H .runs,companion U H .pairs,space U H,space U H+scratchLen k] |>.map
      (fun z=>(z.1.1,z.1.2,z.2))

private theorem limitEq (U H : ℕ) : limit U H=(113+2*H)*U := by
  unfold limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
  ring

private theorem restoreCmd (R U H k hi : ℕ) (xs : List ℕ) (s : NatState)
    (floor : 256≤U) (room : 82*limit U H+32<R) (le : k≤U)
    (kAt : s.mem header=k) (hAt : s.mem (header+5)=H)
    (endAt : s.mem (space U H)=hi) (log : Journal U H hi xs s) :
    ∃ a,BEval R restore s 12 a ∧
      a.mem 60=journal U H+xs.length ∧ a.mem 61=journal U H ∧
      a.mem 38=space U H ∧ a.mem 39=space U H+scratchLen k ∧
      NativeClearTransientParse.Input R (top U H) hi (companion U H .runs) (companion U H .pairs) a ∧
      a.input=s.input ∧ a.output=s.output ∧ ∀j,128≤j → a.mem j=s.mem j := by
  obtain ⟨uAt,logAtF⟩:=log.fields
  obtain ⟨start,stop⟩:=log.arena
  have nFit:=log.room
  have huge : 9*U ≤ limit U H := by unfold limit;omega
  have hFit : H ≤ limit U H := by
    rw [limitEq]
    exact (by omega : H ≤ 113+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
  have topFit : top U H ≤ limit U H := by unfold limit top;omega
  have tp : 128 ≤ top U H := by unfold top;omega
  have fl : 128 ≤ frame U H := by unfold frame;omega
  have fh : frame U H+32 < R := by unfold frame;omega
  have topEq : limit U H-U=top U H := by unfold top limit;omega
  have jEq : limit U H-3*U=journal U H := by unfold journal limit;omega
  have fits : verified R (expected U H k hi xs.length) s := by
    change s.mem 128=k at kAt
    change s.mem 133=H at hAt
    change s.mem 135=U at uAt
    change s.mem (frame U H+32)=hi at endAt
    simp only [expected,restoreValues,verified,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,
      Expr.small,Expr.eval,Op.nat,NatState.put,Outside,show header=128 from rfl]
    norm_num [uAt,hAt,kAt,←limitEq,space,scratchLen,companion,show 80*limit U H=frame U H from rfl]
    simp (disch:=omega) only [Function.update_of_ne,logAtF,endAt]
    simp only [true_and]
    omega
  let a:=evaluate (expected U H k hi xs.length) s
  refine ⟨a,exec _ _ fits,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simp [a,evaluate,expected,restoreValues,NatState.put]
  · simp [a,evaluate,expected,restoreValues,NatState.put]
  · simp [a,evaluate,expected,restoreValues,NatState.put]
  · simp [a,evaluate,expected,restoreValues,NatState.put]
  · refine ⟨tp,start,by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | simp [companion,MeasuredSpliceCompanion.base];omega
      | simp [a,evaluate,expected,restoreValues,NatState.put]
  · intro j low
    apply unassigned
    simp [expected,restoreValues]
    omega

private theorem eraseCmd (R U H k hi : ℕ) (xs : List ℕ) (s : NatState)
    (floor : 256≤U) (room : 82*limit U H+32<R) (le : k≤U)
    (kAt : s.mem header=k) (hAt : s.mem (header+5)=H)
    (endAt : s.mem (space U H)=hi) (log : Journal U H hi xs s) :
    ∃ d,BEval R cleanup s (cleanupTime U H k hi xs) d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128≤j → (cleared U H k hi xs j → d.mem j=0) ∧ (¬cleared U H k hi xs j → d.mem j=s.mem j) := by
  obtain ⟨a,step1,a60,a61,a38,a39,arena,ai,ao,heapA⟩:=restoreCmd R U H k hi xs s floor room le kAt hAt endAt log
  have huge : 9*U ≤ limit U H := by unfold limit;omega
  have jLo : 128 ≤ journal U H := by unfold journal;omega
  have jHi : journal U H+xs.length<R := by
    have :=log.room
    have topFit : top U H ≤ limit U H := by unfold limit top;omega
    omega
  have qLo : 128 ≤ space U H := by unfold space frame;omega
  have qHi : space U H+scratchLen k<R := by unfold space frame scratchLen;omega
  have allowedLog : allowed R (journal U H) xs := by
    intro j hj
    obtain ⟨lower,upper⟩:=log.entries j hj
    unfold tempSide at lower
    omega
  have content : logAt (journal U H) xs a.mem := by
    intro j hj
    exact (heapA _ (by omega)).trans (log.data j hj)
  obtain ⟨b,step2,bi,bo,_,heapB⟩:=clearing (journal U H) R xs a jLo jHi a60 a61 content allowedLog
  have regs (j : ℕ) (lo : j<60) : b.mem j=a.mem j := by
    apply (heapB _ (by omega)).2
    rintro (hit|hist)
    · exact (Nat.not_le_of_lt (by omega : j<128)) (allowedLog j hit).1
    · omega
  obtain ⟨u,step3,ui,uo,zeroU,heapU⟩:=native_clear_reusable_query_parse_arenas.1 R
    (space U H) (space U H+scratchLen k) b qLo (by omega) qHi
    ((regs _ (by decide)).trans a38) ((regs _ (by decide)).trans a39)
  rw [Nat.add_sub_cancel_left] at step3
  have regs' (j : ℕ) (lo : 40≤j) (lt : j<44) : u.mem j=a.mem j :=
    (heapU _ (by omega) (by omega)).trans (regs _ (by omega))
  obtain ⟨low,valid,fit,cFit,dFit,ca,da,a40,a41,a42,a43⟩:=arena
  obtain ⟨d,step4,di,doo,zeroD,heapD⟩:=native_clear_reusable_query_parse_arenas.2.1 R
    (top U H) hi (companion U H .runs) (companion U H .pairs) u
    ⟨low,valid,fit,cFit,dFit,ca,da,(regs' _ (by decide) (by decide)).trans a40,
      (regs' _ (by decide) (by decide)).trans a41,
      (regs' _ (by decide) (by decide)).trans a42,(regs' _ (by decide) (by decide)).trans a43⟩
  refine ⟨d,.seq step1 (.seq step2 (.seq step3 step4)),di.trans (ui.trans (bi.trans ai)),
    doo.trans (uo.trans (bo.trans ao)),?_⟩
  intro j jlow
  have heap:=heapD j (by simp [NativeClearTransientParse.regs];omega)
  have miss:=heapU j (by omega)
  obtain ⟨jZero,jAway⟩:=heapB j (by omega)
  unfold cleared
  constructor
  · intro touched
    by_cases inD : NativeClearTransientParse.InRange (top U H) hi (companion U H .runs) (companion U H .pairs) j
    · exact zeroD j inD
    rw [heap inD]
    by_cases inU : space U H ≤ j ∧ j < space U H+scratchLen k
    · exact zeroU _ inU.1 inU.2
    rw [miss (by omega)]
    exact jZero (touched.resolve_right (not_or_intro inU inD))
  · intro away
    have notD:=fun h=>away (.inr (.inr h))
    have notU : ¬(space U H ≤ j ∧ j < space U H+scratchLen k):=fun h=>away (.inr (.inl h))
    exact (heap notD).trans ((miss (by omega)).trans ((jAway (fun h=>away (.inl h))).trans (heapA j jlow)))

private theorem runNatural : NativeFinishWindowQuery.Natural := by
  intro R U H k hi xs name inv P T rows κ s ready
  have window:=ready.window
  obtain ⟨floor,room⟩:=window.arena
  have le : k≤U := (Nat.le_of_lt window.sizes.1).trans window.sizes.2.1
  have huge : 9*U ≤ limit U H := by unfold limit;omega
  have fl : 128 ≤ frame U H := by unfold frame;omega
  have fh : frame U H+32<R := by unfold frame;omega
  let q:=space U H
  have qLow : 160≤q := by unfold q space;omega
  have hiFit : hi<R := by have :=ready.log.arena.2;omega
  let a:=s.put q hi
  have addr:=plusV (regV (R:=R) s 63 _ (by decide) (by omega) window.frameAt) (litV s 32 (by omega))
  have step1 : BEval R save s 1 a := storeV addr (by omega)
    (regV s 6 hi (by decide) hiFit ready.cursor)
  have below (j : ℕ) (lt : j<q) : a.mem j=s.mem j := keep _ _ _ _ (by omega)
  have saved : a.mem q=hi := by simp [a,NatState.put]
  have next : NativeFixedScaleWindowQuery.Input R U H k name inv P T rows κ a := by
    refine ⟨window.arena,window.sizes,window.paths,window.height,
      (below 63 (by omega)).trans window.frameAt,?_,?_,?_⟩
    · exact ⟨(below _ (by change 128<q;omega)).trans window.head.1,
        (below _ (by change 131<q;omega)).trans window.head.2.1,
        (below _ (by change 133<q;omega)).trans window.head.2.2⟩
    · exact ⟨(below _ (by change 155<q;omega)).trans window.saved.1,
        (below _ (by change 156<q;omega)).trans window.saved.2⟩
    · exact transDirectory (s:=s) (d:=a) _ _ _ _ _ window.parse (fun j _ small=>below j small)
  obtain ⟨cost,u,out,budget,step2,answer,ui,uo,heapU⟩:=
    native_fixed_scale_window_query.1 R U H k name inv P T rows κ a next
  have kept (j : ℕ) (lo : 128≤j) (lt : j<q) : u.mem j=s.mem j :=
    (heapU j lo (Or.inl (by change j<q+10;omega))).trans (below j lt)
  have uK := (kept header (by decide) (by change 128<q;omega)).trans window.head.1
  have uH := (kept (header+5) (by decide) (by change 133<q;omega)).trans window.head.2.2
  have uHi := (heapU q (by omega) (Or.inl (by change q<q+10;omega))).trans saved
  have uLog : Journal U H hi xs u := by
    have old:=ready.log
    refine ⟨old.arena,old.room,⟨(kept _ (by decide) (by change 135<q;omega)).trans old.fields.1,
      (kept _ (by omega) (by unfold q space;omega)).trans old.fields.2⟩,?_,old.entries⟩
    intro j hj
    have jLo : 128 ≤ journal U H := by unfold journal;omega
    have jHi : journal U H+xs.length ≤ limit U H := by
      have :=old.room
      have :=old.arena
      omega
    exact (kept _ (by omega) (by unfold q space frame;omega)).trans (old.data _ hj)
  obtain ⟨d,step3,di,doo,heapD⟩:=eraseCmd R U H k hi xs u floor room le uK uH uHi uLog
  refine ⟨1+(cost+cleanupTime U H k hi xs),d,out,by unfold work;omega,
    .seq step1 (.seq step2 step3),answer,di.trans ui,doo.trans uo,?_⟩
  intro j low
  obtain ⟨zero,other⟩:=heapD j low
  refine ⟨zero,?_⟩
  intro miss
  have outside : ¬(q≤j ∧ j<q+scratchLen k):=fun h=>miss (.inr (.inl h))
  have safe : NativeApproximateWindow.within q k j := by
    unfold scratchLen at outside
    unfold NativeApproximateWindow.within
    omega
  exact (other miss).trans ((heapU _ low safe).trans (keep s q hi j (by unfold scratchLen at outside;omega)))

private theorem enough : NativeFinishWindowQuery.program.room := by
  have logRoom : TemporarySideJournal.clear.room := by
    norm_num [clear,pop,Cmd.room,Expr.need]
    decide
  have eraseRoom : NativeClearTransientParse.clear.room := by
    norm_num [NativeClearTransientParse.clear,NativeClearTransientParse.step,Cmd.room,Expr.need]
  have loadRoom : restore.room := by
    dsimp [restore,restoreValues,setAll,Cmd.room,Expr.need]
    decide
  exact ⟨by norm_num [save,Cmd.room,Expr.need],native_fixed_scale_window_query.2.1,
    loadRoom,logRoom,eraseRoom,native_clear_reusable_query_parse_arenas.2.2⟩

theorem solution : NativeFinishWindowQuery.Spec := by
  refine ⟨runNatural,enough,?_⟩
  intro σ w U H k hi xs name inv P T rows κ s ready wide R η pc c entry code start
  obtain ⟨i,d,out,ib,trace,answer,di,doo,keep⟩:=runNatural _ U H k hi xs name inv P T rows κ s ready
  obtain ⟨cost,cb,pcEnd,matched,early,peak⟩:=native_command_link NativeFinishWindowQuery.program
    enough σ w wide s d i trace R η pc c entry code start
  refine ⟨cost,out,cb.trans (Nat.mul_le_mul_left _ ib),answer,pcEnd,
    matched.input.trans (di.trans start.input.symm),matched.output.trans ?_,?_,
    fun i hi'=>(early i hi').2.2,peak⟩
  · rw [doo,← start.output];rfl
  · intro l low
    refine ⟨?_,?_⟩
    · intro touched
      apply BitVec.eq_of_toNat_eq
      exact (matched.mem l (Or.inr low)).trans (((keep l low).1 touched).trans
        (by simp))
    · intro away
      apply BitVec.eq_of_toNat_eq
      exact (matched.mem l (Or.inr low)).trans (((keep l low).2 away).trans (start.mem l (Or.inr low)).symm)
