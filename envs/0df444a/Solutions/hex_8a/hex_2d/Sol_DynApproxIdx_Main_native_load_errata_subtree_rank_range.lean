-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_errata_subtree_rank_range
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:34:36.582739+00:00
-- url     : https://prove2.me/submissions/f2a2d435-d527-460e-b7fb-5583ef40f0b6

import Definitions.hex_2f.hex_bd.Def_DynApproxIdx_Main_NativeErrataSubtreeRanks
import Theorems.hex_69.hex_e7.Thm_DynApproxIdx_Main_native_split_errata_buckets_by_weight

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSubtreeRanks DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataRoutingNode (Task firstBoundary lastBoundary atBucket lastBucket)
open DynApproxIdx.Main.NativeErrataRoutingBuild (Job data loadTask)
open DynApproxIdx.Main.NativeErrataWeightSplit (prefixWeight)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.WeightedGroups (Item mass)
open DynApproxIdx.Main.SignatureArena (cell pointer)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]

private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩


private theorem totalMass (xs : List Item) (i : ℕ) : mass (xs.take i) ≤ mass xs := by
  have eq : mass (xs.take i++xs.drop i)=mass (xs.take i)+mass (xs.drop i) := by
    simp [mass]
  rw [List.take_append_drop] at eq
  omega

private theorem getGroup (ids : List ℕ) (off width : ℕ) (m : ℕ→ℕ) (bank : ℕ)
    (present : wordsAt m bank ids) :
    wordsAt m (bank+off) ((ids.drop off).take width) := by
  intro j hj
  let group:=(ids.drop off).take width
  have eq : ids[off+j]?=some group[j] := by
    have q := List.getElem?_eq_getElem hj
    have inside : j < width := by simp at hj;omega
    rw [List.getElem?_take_of_lt inside,List.getElem?_drop] at q
    exact q
  have ix:=(List.getElem?_eq_some_iff.mp eq).choose
  have word:=(List.getElem?_eq_some_iff.mp eq).choose_spec
  have saved := present (off+j) ix
  rw [getElem!_pos ids (off+j) ix,word,←getElem!_pos group j hj] at saved
  simpa [Nat.add_assoc] using saved

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem recordRead {R p r : ℕ} (s : NatState) (lo : 128     ≤     p) (max : p+3 < R) (rlo : r < 64) (rp : s.mem r=p)
    (j v : ℕ) (small : j < 3) (word : s.mem (p+j)=v) (fit : v < R) :
    (cell r j).small R s.mem ∧ (cell r j).eval s.mem=v := by
  have addr : (pointer r j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,rp]
  refine ⟨⟨⟨atReg s rlo (by omega) rp,by change j < R;omega⟩,?_,?_⟩,?_⟩
  · rw [addr];exact Or.inr (by omega)
  · rw [addr,word];exact fit
  · change s.mem ((pointer r j).eval s.mem)=v;rw [addr,word]

private theorem queueLen (qs : List Job) : (data qs).length=3*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => change (q.1.words++data qs).length=3*(qs.length+1);simp [Task.words,ih];omega
private theorem pull (R p : ℕ) (t : Task) (s : NatState) (pLo : 128     ≤     p) (pR : p+3 < R)
    (load : s.mem 9=p) (fits : t.low < R ∧ t.count < R ∧ t.node < R) (words : wordsAt s.mem p t.words) :
    ∃ d,BEval R loadTask s 3 d ∧ d.mem 10=t.low ∧ d.mem 11=t.count ∧ d.mem 12=t.node ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠10 → j≠11 → j≠12 → d.mem j=s.mem j := by
  let a:=s.put 10 t.low
  let b:=a.put 11 t.count
  let d:=b.put 12 t.node
  have read0 : s.mem (p+0)=t.low := words 0 (by change 0 < 3;decide)
  have read1 : a.mem (p+1)=t.count := (keep _ _ _ _ (by omega)).trans (words 1 (by change 1 < 3;decide))
  have read2 : b.mem (p+2)=t.node := (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans (words 2 (by change 2 < 3;decide)))
  have loadA : a.mem 9=p := load
  have loadB : b.mem 9=p := load
  obtain ⟨s0,v0⟩:=recordRead s pLo pR (by decide) load 0 t.low (by decide) read0 fits.1
  obtain ⟨s1,v1⟩:=recordRead a pLo pR (by decide) loadA 1 t.count (by decide) read1 fits.2.1
  obtain ⟨s2,v2⟩:=recordRead b pLo pR (by decide) loadB 2 t.node (by decide) read2 fits.2.2
  refine ⟨d,.seq (setVal s s0 v0) (.seq (setVal a s1 v1) (.seq (setVal b s2 v2) (.skip _))),?_,?_,?_,rfl,rfl,?_⟩
  · simp [d,b,a,NatState.put]
  · simp [d,b,NatState.put]
  · simp [d,NatState.put]
  · exact fun j x y z=>(keep _ _ _ _ z).trans ((keep _ _ _ _ y).trans (keep _ _ _ _ x))


private theorem dropData (xs : List Job) (i : ℕ) : (data xs).drop (3*i)=data (xs.drop i) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [data]
    | cons x xs =>
      change (x.1.words++data xs).drop (3*(i+1))=data (xs.drop i)
      rw [List.drop_append]
      have h : x.1.words.length=3 := rfl
      rw [List.drop_eq_nil_of_le (by rw [h];omega),List.nil_append,h,show 3*(i+1)-3=3*i by omega,ih]

private theorem atTask {base : ℕ} {xs : List Job} {x : Job} (s : NatState) (i : ℕ)
    (tail : xs[i]?=some x) (all : wordsAt s.mem base (data xs)) :
    wordsAt s.mem (base+3*i) x.1.words := by
  have observed := (List.getElem?_eq_some_iff.mp tail)
  have cut : xs.drop i=x::xs.drop (i+1) := by rw [List.drop_eq_getElem_cons observed.choose,observed.choose_spec]
  intro j hj
  have sub : (data xs).drop (3*i)=x.1.words++data (xs.drop (i+1)) := by rw [dropData,cut];rfl
  have t : (data xs)[3*i+j]?=some x.1.words[j] := by
    have r := congrArg (fun z : List ℕ=>z[j]?) sub
    rw [List.getElem?_drop,List.getElem?_append_left hj,List.getElem?_eq_getElem hj] at r
    exact r
  have pos := (List.getElem?_eq_some_iff.mp t).choose
  have addr := (List.getElem?_eq_some_iff.mp t).choose_spec
  have h := all (3*i+j) pos
  rw [getElem!_pos (data xs) (3*i+j) pos,addr,←getElem!_pos x.1.words j hj] at h
  simpa [Nat.add_assoc] using h

private theorem loadIt {R table start bank queue i bs ids log job s}
    (ready : Input R table start bank queue i bs ids log job s) :
    ∃ d,BEval R load s 4 d ∧ d.mem 10=job.1.low ∧ d.mem 11=job.1.count ∧ d.mem 12=job.1.node ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j≠9 → j≠10 → j≠11 → j≠12 → d.mem j=s.mem j := by
  obtain ⟨_,_,lower⟩:=ready.spans
  obtain ⟨_,_,upper⟩:=ready.finite
  obtain ⟨_,qReg,iReg,_,_⟩:=ready.registers
  obtain ⟨taskBounds,nodeFit⟩:=ready.bounds
  have cap := ready.finite.1
  have iBound := (List.getElem?_eq_some_iff.mp ready.job).choose
  let p:=queue+3*i
  let u:=s.put 9 p
  have index : val R s (3*reg 41) (3*i) := by
    refine ⟨?_,by change 3 < R;omega,(regVal s 41 i (by decide) iReg (by omega)).2⟩
    change 3*s.mem 41=3*i
    rw [iReg]
  have first : BEval R (.set 9 (reg 40+3*reg 41)) s 1 u :=
    putValue (addVal (regVal s 40 queue (by decide) qReg (by omega)) index)
  have stored : wordsAt u.mem p job.1.words := by
    intro j h
    exact (keep s 9 p (p+j) (by dsimp [p];omega)).trans (atTask s i ready.job ready.queueAt j h)
  obtain ⟨d,run,a,b,c,ip,ot,preserve⟩:=pull R p job.1 u (by dsimp [p];omega) (by dsimp [p];omega)
    (by simp [u,NatState.put]) ⟨by omega,by omega,nodeFit⟩ stored
  exact ⟨d,.seq first run,a,b,c,ip,ot,fun j ex ni nh nj=>(preserve j ni nh nj).trans (keep s 9 p j ex)⟩

private theorem pastMonotone (bs : List Item) {i j : ℕ} (h : i ≤ j) :
    mass (bs.take i) ≤ mass (bs.take j) := by
  have havele := totalMass (bs.take j) i
  rwa [List.take_take,Nat.min_eq_left h] at havele

private theorem readBoundary {R table start : ℕ} {bs : List Item} (u : NatState)
    (minI : 128 ≤ table) (maxI : table+3*bs.length < R) (size : start+mass bs < R)
    (tableReg : u.mem 3=table) (words : wordsAt u.mem table (NativeErrataBuckets.records start bs))
    {s : Expr} {i : ℕ} (index : val R u s i) (fit : i < bs.length) :
    val R u (Expr.load (atBucket s 1)) (prefixWeight start bs i) ∧
    val R u (Expr.load (atBucket s 2)) bs[i].2 := by
  obtain ⟨_,first,last,add⟩:=native_split_errata_buckets_by_weight.2.2.2 u.mem table start bs i fit words
  have le := totalMass bs i
  have step := totalMass bs (i+1)
  change start+mass (bs.take (i+1))=start+mass (bs.take i)+bs[i].2 at add
  have mult : val R u (3*s) (3*i) := by
    refine ⟨?_,by change 3 < R;omega,index.2⟩
    change 3*s.eval u.mem=3*i
    rw [index.1]
  have b := addVal (regVal u 3 table (by decide) tableReg (by omega)) mult
  refine ⟨loadVal (addVal b (literal u (by omega : 1 < R))) (by omega) first ?_,
    loadVal (addVal b (literal u (by omega : 2 < R))) (by omega) last (by omega)⟩
  unfold prefixWeight
  omega

theorem solution : NativeErrataSubtreeRanks.Spec := by
  constructor
  · intro R table start bank queue i bs ids log job s ready group
    let t:=job.1
    have ⟨tLo,bLo,qLo⟩:=ready.spans
    have ⟨tHi,bHi,qHi⟩:=ready.finite
    have ⟨endBound,nodeFit⟩:=ready.bounds
    change t.low+t.count ≤ bs.length at endBound
    have boundWord:=ready.weights
    have eqLen:=ready.massEq
    obtain ⟨sourceReg,_,_,startReg,bankReg⟩:=ready.registers
    obtain ⟨u,prep,u10,u11,u12,ip,ot,preserve⟩:=loadIt ready
    change u.mem 10=t.low at u10
    change u.mem 11=t.count at u11
    have countVal:=regVal (R:=R) u 11 t.count (by decide) u11 (by omega)
    have zero : val R u 0 0 := literal u (by omega : 0 < R)
    have preserved (j : ℕ) (no : j∉scratch) : u.mem j=s.mem j := by
      have neq (r : ℕ) (mem : r∈scratch) : j≠r := fun eq=>no (eq ▸ mem)
      exact preserve j (neq 9 (by decide)) (neq 10 (by decide)) (neq 11 (by decide)) (neq 12 (by decide))
    have arr : wordsAt u.mem table (NativeErrataBuckets.records start bs) :=
      fun j p=>(preserve _ (by omega) (by omega) (by omega) (by omega)).trans (ready.tableAt j p)
    have bankU : u.mem 43=bank := (preserved 43 (by decide)).trans bankReg
    by_cases emptyTask : t.count=0
    · let v:=u.put 9 0
      let d:=v.put 8 bank
      have one : BEval R (.set 9 0) u 1 v := putValue zero
      have two : BEval R (.set 8 (reg 43)) v 1 d := putValue (regVal v 43 bank (by decide) bankU (by omega))
      have test : BEval R select u 3 d := .no ⟨zero.2,countVal.2⟩
        (by rw [zero.1,countVal.1,emptyTask]) (.seq one (.seq two (.skip _)))
      have eq : group=[] := by simp [group,width,offset,show job.1.count=0 from emptyTask]
      have noSpan : width bs job.1=0 := by simp [width,show job.1.count=0 from emptyTask]
      have o : offset bs job.1=0 := by simp [offset,show job.1.count=0 from emptyTask]
      refine ⟨7,d,by decide,.seq prep test,?_,?_,by simp [eq,noSpan],by simp [d,v,NatState.put,u10,t],
        by simp [d,v,NatState.put,u11,t],by simp [d,v,NatState.put,u12],by simp [eq,wordsAt],ip,ot,?_⟩
      · simp [d,NatState.put,o]
      · simp [d,v,NatState.put,eq]
      · intro j no
        have h8 : j≠8 := by rintro rfl;exact no (by decide)
        have h9 : j≠9 := by rintro rfl;exact no (by decide)
        simpa [d,v,NatState.put,Function.update_of_ne h8,Function.update_of_ne h9] using preserved j no
    · let first:=prefixWeight start bs t.low
      let last:=prefixWeight start bs (t.low+t.count)
      let n:=width bs t
      let jump:=offset bs t
      have offsetEq : jump=mass (bs.take t.low) := if_neg emptyTask
      have spanEq : n=last-first := by unfold n width last first prefixWeight;omega
      have firstEq : first=start+jump := by rw [offsetEq];rfl
      have massLo:=pastMonotone bs (show t.low ≤ t.low+t.count by omega)
      have massHi:=totalMass bs (t.low+t.count)
      have len : jump+n ≤ ids.length := by unfold n width;rw [offsetEq];omega
      have groupLen : group.length=n := by
        change ((ids.drop jump).take n).length=n
        rw [List.length_take,List.length_drop]
        omega
      let a:=u.put 7 first
      let b:=a.put 8 last
      let c:=b.put 9 n
      let d:=c.put 8 (bank+jump)
      have readZero : val R u firstBoundary first :=
        (readBoundary u tLo tHi boundWord ((preserved 3 (by decide)).trans sourceReg) arr
          (regVal u 10 t.low (by decide) u10 (by omega)) (by omega : t.low < bs.length)).1
      have one : BEval R (.set 7 firstBoundary) u 1 a := putValue readZero
      let finalRank:=t.low+t.count-1
      have index : val R a lastBucket finalRank := by
        refine ⟨?_,⟨(regVal u 10 t.low (by decide) u10 (by omega)).2,countVal.2⟩,by change 1 < R;omega⟩
        change a.mem 10+a.mem 11-1=_
        rw [show a.mem 10=t.low from u10,show a.mem 11=t.count from u11]
      have tableA : a.mem 3=table := (preserved 3 (by decide)).trans sourceReg
      have arrA : wordsAt a.mem table (NativeErrataBuckets.records start bs) :=
        fun j p=>(keep u 7 first _ (by omega)).trans (arr j p)
      obtain ⟨firstEnd,added⟩:=readBoundary a tLo tHi boundWord tableA arrA index (by dsimp [finalRank];omega)
      have next : prefixWeight start bs (finalRank+1)=prefixWeight start bs finalRank+bs[finalRank].2 :=
        (native_split_errata_buckets_by_weight.2.2.2 a.mem table start bs finalRank (by dsimp [finalRank];omega) arrA).2.2.2
      have rewriteRank : finalRank+1=t.low+t.count := by dsimp [finalRank];omega
      have endVal : val R a lastBoundary last := by
        have both:=addVal firstEnd added
        rw [rewriteRank] at next
        change val R a lastBoundary (prefixWeight start bs (t.low+t.count))
        rw [next]
        exact both
      have two : BEval R (.set 8 lastBoundary) a 1 b := putValue endVal
      have nArg : val R b (reg 8-reg 7) n := by
        have x : b.mem 8=last := by simp [b,NatState.put]
        have y : b.mem 7=first := by simp [b,a,NatState.put]
        have low := totalMass bs t.low
        have hi := totalMass bs (t.low+t.count)
        refine ⟨?_,(regVal b 8 last (by decide) x (by dsimp [last,prefixWeight];omega)).2,
          (regVal b 7 first (by decide) y (by dsimp [first,prefixWeight];omega)).2⟩
        change b.mem 8-b.mem 7=n
        rw [x,y,spanEq]
      have three : BEval R (.set 9 (reg 8-reg 7)) b 1 c := putValue nArg
      have startC : c.mem 42=start := (preserved 42 (by decide)).trans startReg
      have bankC : c.mem 43=bank := bankU
      have shift : val R c (reg 7-reg 42) jump := by
        have c7 : c.mem 7=first := by simp [c,b,a,NatState.put]
        have min := totalMass bs t.low
        refine ⟨?_,(regVal c 7 first (by decide) c7 (by dsimp [first,prefixWeight];omega)).2,
          (regVal c 42 start (by decide) startC (by omega)).2⟩
        change c.mem 7-c.mem 42=jump
        rw [c7,startC,firstEq,Nat.add_sub_cancel_left]
      have four : BEval R (.set 8 (reg 43+(reg 7-reg 42))) c 1 d :=
        putValue (addVal (regVal c 43 bank (by decide) bankC (by omega)) shift)
      have test : BEval R select u 5 d := .yes ⟨zero.2,countVal.2⟩
        (by rw [zero.1,countVal.1];omega) (.seq one (.seq two (.seq three (.seq four (.skip _)))))
      have carry (j : ℕ) (no : j∉scratch) : d.mem j=s.mem j := by
        have neq (r : ℕ) (mem : r∈scratch) : j≠r := fun eq=>no (eq ▸ mem)
        simpa [d,c,b,a,NatState.put,Function.update_of_ne (neq 8 (by decide)),Function.update_of_ne (neq 7 (by decide)),
          Function.update_of_ne (neq 9 (by decide))] using preserved j no
      refine ⟨9,d,by decide,.seq prep test,by simp [d,NatState.put,t,jump],by simp [d,c,NatState.put,groupLen],
        groupLen,by simp [d,c,b,a,NatState.put,u10,t],by simp [d,c,b,a,NatState.put,u11,t],
        by simp [d,c,b,a,NatState.put,u12],?_,ip,ot,carry⟩
      intro j jb
      have safe : bank+jump+j∉scratch := by simp [scratch];omega
      exact (carry _ safe).trans (getGroup ids jump n s.mem bank ready.bankAt j jb)
  · dsimp [program,load,loadTask,select,live,empty,cmds,firstBoundary,lastBoundary,atBucket,lastBucket,cell,pointer,Cmd.room,Expr.need]
    decide
