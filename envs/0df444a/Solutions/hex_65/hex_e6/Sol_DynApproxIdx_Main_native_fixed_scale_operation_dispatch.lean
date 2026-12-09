-- Prove2me | solution 1 for DynApproxIdx.Main.native_fixed_scale_operation_dispatch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:50:36.733002+00:00
-- url     : https://prove2.me/submissions/103c7e35-7bd2-4a08-859a-ce69d46496cc

import Definitions.hex_d9.hex_6e.Def_DynApproxIdx_Main_FixedScaleOperationDispatch
import Theorems.hex_fd.hex_85.Thm_DynApproxIdx_Main_direct_query_front
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_32.hex_57.Thm_DynApproxIdx_Main_native_fixed_scale_initialization
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.FixedScaleDispatch
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
private abbrev TextOp:=DynApproxIdx.Main.Op
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private theorem putSet {R r v : ℕ} {s : NatState} {e : Expr} (fit : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by subst v;exact .set fit
private theorem regFit {R i : ℕ} {m : ℕ→ℕ} (tiny : i < 64) (bound : m i < R) : (reg i).small R m := ⟨Or.inl tiny,bound⟩
private theorem coded (op : TextOp) : op.words=tag op::payload op := by cases op <;>rfl
private theorem testTag (op : TextOp) : tag op ≤ 5 := by cases op with
  | ins i x=>exact Nat.zero_le _
  | del i=>exact (by decide : 1 ≤ 5)
  | qry k p=>cases k <;> norm_num [tag,QKind.code]

private theorem readOp (R k n : ℕ) (op : TextOp) (s : NatState) (tail : List ℕ) (words : s.input=op.words++tail)
    (alloc : 132 < R) (getk : s.mem header=k) (getn : s.mem (header+3)=n) (smallk : k < R) (smalln : n < R) (small : ∀v∈op.words,v < R) :
    ∃ t d,BEval R FixedScaleDispatch.decode s t d ∧ t≤12 ∧ DecodeResult op n k s d tail := by
  let rest:=payload op++tail
  let a : NatState := {s.put 0 (tag op) with input:=rest}
  let b:=a.put 4 (tag op)
  let c:=b.put 5 n
  let d:=c.put 6 k
  let u:=d.put 1 1
  have htag:=testTag op
  have word0 : s.input=tag op::rest := by rw [words,coded];rfl
  have r1 : BEval R (.read 0) s 1 a := .read word0 (by omega)
  have get0 : a.mem 0=tag op := by simp [a,NatState.put]
  have r2 : BEval R (.set 4 (reg 0)) a 1 b := putSet (regFit (by decide) (by omega)) get0
  have btxt : b.mem (header+3)=n := by simpa [b,a,NatState.put,header] using getn
  have r3 : BEval R (.set 5 (.load (.lit (header+3)))) b 1 c := putSet ⟨by change 131<R;omega,Or.inr (by change 128 ≤ 131;decide),by change b.mem (header+3)<R;omega⟩ btxt
  have cK : c.mem header=k := by simpa [c,b,a,NatState.put,header] using getk
  have r4 : BEval R (.set 6 (.load (.lit header))) c 1 d := putSet ⟨by change 128<R;omega,Or.inr (by change 128 ≤ 128;omega),by change c.mem header<R;omega⟩ cK
  have r5 : BEval R (.set 1 1) d 1 u := .set (by change 1<R;omega)
  have uTag : u.mem 4=tag op := by simp [u,d,c,b,NatState.put]
  have txt : u.mem 5=n := by simp [u,d,c,NatState.put]
  have kk : u.mem 6=k := by simp [u,d,NatState.put]
  have one : u.mem 1=1 := by simp [u,NatState.put]
  have same (i : ℕ) (big : 128 ≤ i) : u.mem i=s.mem i := by
    change ((((s.put 0 (tag op)).put 4 (tag op)).put 5 n).put 6 k |>.put 1 1).mem i=s.mem i
    repeat rw [keep _ _ _ _ (by omega)]
  have tt (q : ℕ) (qfit : q < R) : (reg 4).small R u.mem ∧ (Expr.lit q).small R u.mem := ⟨regFit (by decide) (by omega),qfit⟩
  let branch:=Cmd.ifLt (reg 4) 2 editInput (.set 2 1)
  have preludeRun {m : ℕ} {z : NatState} (action : BEval R branch u m z) : BEval R FixedScaleDispatch.decode s (1+(1+(1+(1+(1+m))))) z :=
    .seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 action))))
  cases op with
  | ins pos x=>
    have hp : pos < R := small pos (by simp [DynApproxIdx.Main.Op.words]);have hx : x < R := small x (by simp [DynApproxIdx.Main.Op.words])
    let v : NatState := {u.put 45 pos with input:=x::tail};let y : NatState := {v.put 46 x with input:=tail};let z:=y.put 2 0
    have readP : BEval R (.read 45) u 1 v := .read rfl hp
    have readX : BEval R (.read 46) v 1 y := .read rfl hx
    have mid : BEval R (.ifLt (reg 4) 1 (.read 46) .skip) v 2 y := by
      have z4 : v.mem 4=0 := by simpa [v,NatState.put,tag] using uTag
      exact .yes ⟨regFit (by decide) (by omega),by change 1<R;omega⟩ (by change v.mem 4 < 1;omega) readX
    have last : BEval R (.set 2 0) y 1 z := .set (by change 0<R;omega)
    have code : BEval R branch u 5 z := .yes (tt 2 (by omega)) (by change u.mem 4<2;rw [uTag];norm_num [tag]) (.seq readP (.seq mid last))
    refine ⟨10,z,preludeRun code,by decide,?_,?_,?_,?_,rfl,?_,?_,?_,?_,rfl⟩
    · simpa [z,y,v,NatState.put] using uTag
    · simpa [z,y,v,NatState.put] using txt
    · simpa [z,y,v,NatState.put] using kk
    · simpa [z,y,v,NatState.put] using one
    · intro i big;exact (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans (same i big)))
    · simp [z,NatState.put]
    · simp [z,y,v,NatState.put]
    · simp [z,y,NatState.put]
  | del pos=>
    have hp : pos < R := small pos (by simp [DynApproxIdx.Main.Op.words])
    let v : NatState := {u.put 45 pos with input:=tail};let z:=v.put 2 0
    have readP : BEval R (.read 45) u 1 v := .read rfl hp
    have mid : BEval R (.ifLt (reg 4) 1 (.read 46) .skip) v 1 v := by
      have z4 : v.mem 4=1 := by simpa [v,NatState.put,tag] using uTag
      exact .no ⟨regFit (by decide) (by omega),by change 1<R;omega⟩ (by change 1 ≤ v.mem 4;omega) (.skip _)
    have last : BEval R (.set 2 0) v 1 z := .set (by change 0<R;omega)
    have code : BEval R branch u 4 z := .yes (tt 2 (by omega)) (by change u.mem 4<2;rw [uTag];norm_num [tag]) (.seq readP (.seq mid last))
    refine ⟨9,z,preludeRun code,by decide,?_,?_,?_,?_,rfl,?_,?_,?_,rfl⟩
    · simpa [z,v,NatState.put] using uTag
    · simpa [z,v,NatState.put] using txt
    · simpa [z,v,NatState.put] using kk
    · simpa [z,v,NatState.put] using one
    · intro i big;exact (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans (same i big))
    · simp [z,NatState.put]
    · simp [z,v,NatState.put]
  | qry κ P=>
    let z:=u.put 2 1
    have code : BEval R branch u 2 z := .no (tt 2 (by omega)) (by change 2 ≤ u.mem 4;rw [uTag];change 2 ≤ 2+_;omega) (.set (by change 1<R;omega))
    refine ⟨7,z,preludeRun code,by decide,?_,?_,?_,?_,rfl,?_,?_,rfl⟩
    · simpa [z,NatState.put] using uTag
    · simpa [z,NatState.put] using txt
    · simpa [z,NatState.put] using kk
    · simpa [z,NatState.put] using one
    · intro i big;exact (keep _ _ _ _ (by omega)).trans (same i big)
    · simp [z,NatState.put]

private structure Trace {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (ticks space : ℕ) (d : Config w) : Prop where
  done_ : run P ω c ticks=d
  open_ : ∀j<ticks,¬IsCompleted P (run P ω c j)
  limits : ∀j ≤ ticks,let x:=run P ω c j;x.coinPos=c.coinPos ∧ usedCells x≤usedCells c+space
private theorem runPlus {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) : run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem combine {w : ℕ} {P : Program} {ω : ℕ→BitVec w} {c d z : Config w} {n m s a : ℕ}
    (left : Trace P ω c n s d) (right : Trace P ω d m a z) : Trace P ω c (n+m) (s+a) z := by
  refine ⟨by rw [runPlus,left.done_,right.done_],?_,?_⟩
  · intro j before;by_cases first : j<n
    · exact left.open_ j first
    · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (by omega : n ≤ j)
      rw [runPlus,left.done_];exact right.open_ _ (by omega)
  · intro j bound;by_cases first : j≤n
    · obtain ⟨coins,memory⟩:=left.limits j first
      exact ⟨coins,memory.trans (add_le_add (le_rfl (a:=usedCells c)) (ENat.natCast_le_natCast.mpr (by omega : s ≤ s+a)))⟩
    · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (by omega : n ≤ j)
      have mid:=left.limits n le_rfl;rw [left.done_] at mid
      rw [runPlus,left.done_];obtain ⟨coins,memory⟩:=right.limits l (by omega)
      exact ⟨coins.trans mid.1,memory.trans ((add_le_add mid.2 (le_rfl (a:=(a:ℕ∞)))).trans_eq (by push_cast;ac_rfl))⟩
private theorem oneTick {w : ℕ} {P : Program} {ω : ℕ→BitVec w} {c d : Config w} {space : ℕ}
    (move : step P ω c=d) (ok : ¬IsCompleted P c) (coins : d.coinPos=c.coinPos) (mem : usedCells d≤usedCells c+space) : Trace P ω c 1 space d := by
  refine ⟨move,?_,?_⟩
  · intro j hj;interval_cases j;exact ok
  · intro j hj;interval_cases j
    · exact ⟨rfl,le_self_add⟩
    · change (step P ω c).coinPos=c.coinPos ∧ usedCells (step P ω c) ≤ _;rw [move];exact ⟨coins,mem⟩
private theorem cellAssign {w : ℕ} (c : Config w) (r : ℕ) (v : BitVec w) : usedCells (c.assign r v) ≤ usedCells c+1 := by
  let S:={i : ℕ | c.mem i≠0}
  have sub : {i : ℕ | (c.assign r v).mem i≠0}⊆S∪{r} := by
    intro j h;by_cases e : j=r
    · exact Or.inr e
    · exact Or.inl (by simpa [S,Config.assign,Function.update_of_ne e] using h)
  exact (Set.encard_mono sub).trans ((Set.encard_union_le _ _).trans_eq (by simp [S,usedCells]))
private theorem cmdTrace {R w n : ℕ} (cmd : Cmd) (room : cmd.room) (bound : 8*(cmd.degree+1)*Nat.clog 2 (R+3) ≤ w)
    {P : Program} {ω : ℕ→BitVec w} (e : ℕ) (c : Config w) (pc : c.pc=e) (at_ : At P e (cmd.emit.code e)) (s : NatState) (work : BEval (cap R) cmd (FixedScaleController.observe c) n s) :
    ∃ m d, m ≤ (cmd.emit.size+2)*n ∧ Trace P ω c m ((cmd.emit.size+2)*n) d ∧ d.pc=e+cmd.emit.size ∧ Matches s (view d) := by
  obtain ⟨m,hm,last,out,middle,limits⟩:=native_command_link cmd room _ w bound _ s n work P ω e c pc at_ ⟨fun _ _=>rfl,rfl,rfl⟩
  refine ⟨m,run P ω c m,hm,⟨rfl,fun j h=>(middle j h).2.2,?_⟩,last,out⟩
  intro j hj;obtain ⟨coins,mem⟩:=limits j hj
  exact ⟨coins,mem.trans (add_le_add (le_rfl (a:=usedCells c)) (ENat.natCast_le_natCast.mpr (hj.trans hm)))⟩
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem rightAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem geometry {P : Program} {e u q : ℕ} (h : At P e (routine e u q)) :
    At P e (FixedScaleDispatch.decode.emit.code e) ∧
    P[e+FixedScaleDispatch.decode.emit.size]?=some (.sub 7 2 1) ∧ P[e+FixedScaleDispatch.decode.emit.size+1]?=some (.bltz 7 u) ∧
    At P (frontPc e) (directQueryFront (frontPc e) q) ∧ At P (commitPc e) (increment.emit.code (commitPc e)) ∧
    P[commitPc e+increment.emit.size]?=some (.jmp e) := by
  unfold routine at h
  simp only [List.append_assoc] at h
  have x:=rightAt h
  rw [blen] at x
  have sub:=x 0 (by simp);have branch:=x 1 (by simp)
  have rest:=rightAt (A:=[Instr.sub 7 2 1,Instr.bltz 7 u]) x
  change At P (frontPc e) _ at rest
  have front:=leftAt rest;have finish:=rightAt rest
  have qsize : (directQueryFront (frontPc e) q).length=34 := by rfl
  rw [qsize] at finish
  change At P (commitPc e) _ at finish
  have last:=rightAt finish;rw [blen] at last
  exact ⟨leftAt h,by simpa using sub,by simpa using branch,front,leftAt finish,by simpa using last 0 (by simp)⟩

private theorem word {w x : ℕ} {a : BitVec w} (eq : a.toNat=x) : a=BitVec.ofNat w x := by rw [←eq];simp
private def hopPC (e u : ℕ) (isQuery : Bool) := if isQuery then e+2 else u
private theorem hop {w : ℕ} (W : 0 < w) (P : Program) (ω : ℕ→BitVec w) (c : Config w) (e u : ℕ) (isQuery : Bool) (atPC : c.pc=e)
    (fst : P[e]?=some (.sub 7 2 1)) (snd : P[e+1]?=some (.bltz 7 u)) (one : (c.mem 1).toNat=1)
    (mode : (c.mem 2).toNat=(if isQuery then 1 else 0)) :
    ∃ z,Trace P ω c 2 1 z ∧ z.pc=hopPC e u isQuery ∧ z.input=c.input ∧ z.output=c.output ∧ ∀i,i≠7 → z.mem i=c.mem i := by
  let d:=c.assign 7 (c.mem 2-c.mem 1)
  let z:={d with pc:=hopPC e u isQuery}
  have fetch1 : P[c.pc]?=some (.sub 7 2 1) := atPC ▸ fst
  have fetch2 : P[d.pc]?=some (.bltz 7 u) := by change P[c.pc+1]?=_;rw [atPC];exact snd
  have first : Trace P ω c 1 1 d := oneTick (by simp [step,fetch1,d]) (by simp [IsCompleted,fetch1]) rfl (cellAssign c _ _)
  have flag : (d.mem 7).msb=(!isQuery) := by
    change (Function.update c.mem 7 (c.mem 2-c.mem 1) 7).msb=_
    rw [Function.update_self,word one,word mode]
    cases isQuery with
    | false=>change ((0:BitVec w)-1).msb=true;exact (congrArg BitVec.msb ((zero_sub _).trans (BitVec.neg_one_eq_allOnes (w:=w)))).trans (BitVec.msb_allOnes W)
    | true=>change ((1:BitVec w)-1).msb=false;simp
  have move : step P ω d=z := by
    simp only [step,fetch2,flag];cases isQuery <;> simp [z,hopPC,d,Config.assign,atPC,Nat.add_assoc]
  have second : Trace P ω d 1 0 z := oneTick move (by simp [IsCompleted,fetch2]) rfl (by simp [z,usedCells])
  exact ⟨z,by simpa using combine first second,rfl,rfl,rfl,fun i hi=>by simp [z,d,Config.assign,Function.update_of_ne hi]⟩

private theorem finish {R w : ℕ} (P : Program) (ω : ℕ→BitVec w) (e : ℕ) (c : Config w) (atPC : c.pc=commitPc e)
    (at_ : At P (commitPc e) (increment.emit.code (commitPc e))) (back : P[commitPc e+increment.emit.size]?=some (.jmp e)) (j : ℕ)
    (counter : (c.mem (header+2)).toNat=j) (alloc : 132<cap R) (nextSmall : j+1 < cap R)
    (width : 8*(increment.degree+1)*Nat.clog 2 (R+3) ≤ w) :
    ∃ ticks z,ticks ≤ increment.emit.size+3 ∧ Trace P ω c ticks (increment.emit.size+2) z ∧
      z.pc=e ∧ z.input=c.input ∧ z.output=c.output ∧ (z.mem (header+2)).toNat=j+1 ∧
      ∀i,Outside 64 i → i ≠ header+2 → z.mem i=c.mem i := by
  let s:=FixedScaleController.observe c;let q:=s.put (header+2) (j+1)
  have addr : (Expr.lit (header+2)).small (cap R) s.mem := by change 130 < _;omega
  have ext : Outside 64 (header+2) := Or.inr (by decide)
  have v : (Expr.load (.lit (header+2))+1).small (cap R) s.mem :=
    ⟨⟨addr,ext,by change (c.mem (header+2)).toNat < _;omega⟩,by change 1 < _;omega⟩
  have action : BEval (cap R) increment s 1 q := by
    unfold increment
    have ok : BEval (cap R) (Cmd.store (.lit (header+2)) (.load (.lit (header+2))+1)) s 1 (s.put (header+2) ((Expr.load (.lit (header+2))+1).eval s.mem)) := .store addr ext v
    convert ok using 1
    change s.put (header+2) (j+1)=s.put (header+2) ((c.mem (header+2)).toNat+1)
    rw [counter]
  obtain ⟨t,d,time,trace,pc,out⟩:=cmdTrace increment (by norm_num [increment,Cmd.room,Expr.need]) width _ c atPC at_ q action
  let z:={d with pc:=e}
  have fetch : P[d.pc]?=some (.jmp e) := pc ▸ back
  have step_ : Trace P ω d 1 0 z := oneTick (by simp [step,fetch,z]) (by simp [IsCompleted,fetch]) rfl (by simp [z,usedCells])
  refine ⟨t+1,z,by omega,by simpa using combine trace step_,rfl,out.input,out.output,?_,?_⟩
  · exact (out.mem _ ext).trans (by simp [q,NatState.put])
  · intro i outside ne;apply BitVec.toNat_inj.mp;exact (out.mem i outside).trans (keep s _ _ i ne)

private def queryFlag : TextOp→Bool | .qry ..=>true | _=>false
private theorem slack {w : ℕ} {P : Program} {ω : ℕ→BitVec w} {c d : Config w} {t a b : ℕ}
    (h : Trace P ω c t a d) (width : a ≤ b) : Trace P ω c t b d := by
  refine ⟨h.done_,h.open_,?_⟩;intro i hi;have x:=h.limits i hi;exact ⟨x.1,x.2.trans (add_le_add (le_rfl (a:=usedCells c)) (ENat.natCast_le_natCast.mpr width))⟩

private theorem route (P : Program) (e u q R w : ℕ) (ω : ℕ→BitVec w) (c : Config w) (o : TextOp) (T tail : List ℕ) (k j : ℕ)
    (at_ : At P e (routine e u q)) (pc : c.pc=e) (input : c.input=o.words++tail) (header_ : Header c k T.length j)
    (alloc : 132<cap R) (kn : k<cap R) (tn : T.length<cap R) (jn : j+1<cap R) (words : ∀v∈o.words,v<cap R)
    (wide : widthD*Nat.clog 2 (R+3) ≤ w) (signed : 6<2^(w-1)) (bound : T.length+k+1<2^(w-1))
    (pm : ∀κ pat,o=DynApproxIdx.Main.Op.qry κ pat → pat.length<2^(w-1)) :
    ∃ t d,t ≤ overhead+4*charge k T.length o ∧ Trace P ω c t overhead d ∧ Result e u q o k j T tail c d := by
  obtain ⟨dec,sub,branch,front,incr,back⟩:=geometry at_
  obtain ⟨t,z,trace,cost,zdata⟩:=readOp (cap R) k T.length o (FixedScaleController.observe c) tail input alloc header_.1 header_.2.1 kn tn words
  have decroom : FixedScaleDispatch.decode.room := by norm_num [FixedScaleDispatch.decode,afterTag,editInput,Cmd.room,Expr.need]
  have width (v : ℕ) (le : v ≤ max FixedScaleDispatch.decode.degree increment.degree) : 8*(v+1)*Nat.clog 2 (R+3) ≤ w :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (by omega))).trans wide
  obtain ⟨nt,d,ntCost,ntTrace,dpc,matchD⟩:=cmdTrace (ω:=ω) _ decroom (width _ (le_max_left ..)) _ c pc dec z trace
  obtain ⟨ztag,zlen,zk,zone,zout,zheap,zres⟩:=zdata
  have tiny (r : ℕ) (lim : r<64) : (d.mem r).toNat=z.mem r := matchD.mem _ (Or.inl lim)
  have flag : (d.mem 2).toNat=(if queryFlag o then 1 else 0) := by
    rw [tiny 2 (by decide)];cases o <;> exact zres.1
  have W : 0<w := by cases w with | zero=>norm_num at signed | succ x=>omega
  obtain ⟨g,hopT,whereG,inG,outG,regsG⟩:=hop W P ω d _ u (queryFlag o) dpc sub branch ((tiny 1 (by decide)).trans zone) flag
  have pre:=combine ntTrace hopT
  let nd:=(FixedScaleDispatch.decode.emit.size+2)*t
  let C:=(FixedScaleDispatch.decode.emit.size+2)*12
  have timePre : nt+2 ≤ C+2 := Nat.add_le_add_right (ntCost.trans (Nat.mul_le_mul_left _ cost)) _
  have spacePre : nd+1 ≤ C+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _
  have localG (r : ℕ) (lim : r<64) (ne : r≠7) : (g.mem r).toNat=z.mem r := (congrArg BitVec.toNat (regsG r ne)).trans (tiny r lim)
  have g4 := (localG 4 (by decide) (by decide)).trans ztag
  have g5 := (localG 5 (by decide) (by decide)).trans zlen
  have g6 := (localG 6 (by decide) (by decide)).trans zk
  have heapG (r : ℕ) (big : 128 ≤ r) : g.mem r=c.mem r := (regsG r (by omega)).trans (BitVec.toNat_inj.mp ((matchD.mem r (Or.inr big)).trans (zheap r big)))
  have gout:=outG.trans (matchD.output.trans zout)
  have ginp:=inG.trans matchD.input
  have ndPre : Trace P ω c (nt+2) (nd+1) g := pre
  have total : overhead=C+increment.emit.size+40 := rfl
  cases o with
  | ins i a=>
    refine ⟨nt+2,g,by change nt+2 ≤ overhead+4*0;omega,slack ndPre (by omega),g4,g5,g6,whereG,?_,?_,ginp.trans zres.2.2.2,gout,heapG⟩
    · exact (localG 45 (by decide) (by decide)).trans zres.2.1
    · exact (localG 46 (by decide) (by decide)).trans zres.2.2.1
  | del i=>
    exact ⟨nt+2,g,by change nt+2 ≤ overhead+4*0;omega,slack ndPre (by omega),g4,g5,g6,whereG,
      (localG 45 (by decide) (by decide)).trans zres.2.1,ginp.trans zres.2.2,gout,heapG⟩
  | qry κ pat=>
    have located : g.pc=frontPc e := whereG
    obtain ⟨nq,qcost,qresult,openQ,limitsQ⟩:=direct_query_front P (frontPc e) q (fun i hi=>front i (by exact hi)) w ω g k T pat tail κ signed (pm κ pat rfl) bound located (word g4) (word g5) (word g6) (ginp.trans zres.2)
    let h:=run P ω g nq
    have qtrace : Trace P ω g nq 10 h := ⟨rfl,openQ,fun l hl=>⟨(limitsQ l hl).1,(limitsQ l hl).2.2⟩⟩
    have protected_:= (limitsQ nq le_rfl).2.1
    have h4 : (h.mem 4).toNat=tag (.qry κ pat) := (congrArg BitVec.toNat (protected_ 4 (Or.inl rfl))).trans g4
    have h5 : (h.mem 5).toNat=T.length := (congrArg BitVec.toNat (protected_ 5 (by simp))).trans g5
    have h6 : (h.mem 6).toNat=k := (congrArg BitVec.toNat (protected_ 6 (by simp))).trans g6
    have hkeep (i : ℕ) (big : 128 ≤ i) : h.mem i=c.mem i := (protected_ i (Or.inr (Or.inr (Or.inr (by omega))))).trans (heapG _ big)
    have both:=combine ndPre qtrace
    let L:=charge k T.length (.qry κ pat)
    have timeQ : nq ≤ 30+4*L := qcost
    have spaceQ : nd+1+10 ≤ C+11 := by omega
    change (match directCount k T.length pat.length κ with | none=>_ | some a=>_) at qresult
    cases counted : directCount k T.length pat.length κ with
    | none=>
      rw [counted] at qresult
      obtain ⟨loc,pmem,letters,ans⟩:=qresult
      have patWord : pat.length<2^w := (pm κ pat rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have exactM : (h.mem 0).toNat=pat.length := (congrArg BitVec.toNat pmem).trans (Nat.mod_eq_of_lt patWord)
      refine ⟨nt+2+nq,h,by change _ ≤ overhead+4*L;omega,slack both (by omega),h4,h5,h6,?_⟩
      simp only [counted];exact ⟨loc,exactM,letters,ans.trans gout,hkeep⟩
    | some count=>
      rw [counted] at qresult
      obtain ⟨atC,readEnd,written,correct⟩:=qresult
      have hj : (h.mem (header+2)).toNat=j := (congrArg BitVec.toNat (hkeep _ (by decide))).trans header_.2.2
      obtain ⟨nf,f,fcost,ftrace,whereF,fIn,fOut,countF,frame⟩:=finish P ω e h atC incr back j hj alloc jn (width _ (le_max_right ..))
      have totalTrace:=combine both ftrace
      have f4 := (congrArg BitVec.toNat (frame 4 (Or.inl (by decide)) (by decide))).trans h4
      have f5 := (congrArg BitVec.toNat (frame 5 (Or.inl (by decide)) (by decide))).trans h5
      have f6 := (congrArg BitVec.toNat (frame 6 (Or.inl (by decide)) (by decide))).trans h6
      refine ⟨nt+2+nq+nf,f,by change _ ≤ overhead+4*L;omega,slack totalTrace (by omega),f4,f5,f6,?_⟩
      simp only [counted];refine ⟨whereF,fIn.trans readEnd,fOut.trans (written.trans ?_),correct,countF,fun r big ne=>(frame r (Or.inr big) ne).trans (hkeep r big)⟩
      rw [gout];rfl

private theorem mach (b p : ℕ) (u q : ℕ→Program) : let e:=startPc b p;let a:=endPc e;let h:=a+(u a).length;let P:=machine b p u q
    At P e (routine e a h) ∧ P[e]?=some (.read 0) ∧ ∃ more,P=assemble b p more := by
  let e:=startPc b p;let a:=endPc e;let h:=a+(u a).length
  let F:=(initProgram b p).emit.code 0;let G:=routine e a h;let rest:=G++(u a++q h)
  have fsize : F.length=e := blen _ _
  have shape : machine b p u q=F++rest := by simp only [machine,F,rest,G,h,a,e,List.append_assoc]
  have start : rest=.read 0::rest.tail := rfl
  have at_ : At (machine b p u q) e G := by
    intro j small;rw [shape,←fsize,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact List.getElem?_append_left small
  refine ⟨at_,?_,rest.tail,?_⟩
  · exact (at_ 0 (by unfold G routine;rw [List.length_append];simp)).trans (by rfl)
  · change machine b p u q=F++(.read 0)::rest.tail;exact shape.trans (congrArg (F++·) start)
private theorem finished_time {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n : ℕ)
    (last : IsCompleted P (run P ω c n)) (first : ∀j,j < n → ¬IsCompleted P (run P ω c j)) :
    DynBrooks.time P ω c=n ∧ complete P ω c=some (run P ω c n) := by
  classical
  have found : ∃j,IsCompleted P (run P ω c j) := ⟨n,last⟩
  have equal : Nat.find found=n := (Nat.find_eq_iff found).mpr ⟨last,first⟩
  constructor
  · apply le_antisymm
    · exact (iInf_le_of_le n (iInf_le_of_le last le_rfl))
    · apply le_iInf;intro j;apply le_iInf;intro ended
      exact ENat.natCast_le_natCast.mpr (by by_contra h;exact first j (by omega) ended)
  · simp [complete,found,equal]

private theorem sureQuery {w : ℕ} (P : Program) (e u q R : ℕ) (ω : ℕ→BitVec w) (c : Config w) (T pat : List ℕ) (κ : QKind) (k j count cells : ℕ)
    (inp : List ℕ) (ops : List (List ℕ)) (idx : ℕ) (read0 : P[e]?=some (.read 0))
    (at_ : At P e (routine e u q)) (start : opStart P ω inp ops idx=some c) (initialSpace : usedCells c=(cells:ℕ∞)) (pc : c.pc=e)
    (input : c.input=(DynApproxIdx.Main.Op.qry κ pat).words) (header_ : Header c k T.length j) (counted : directCount k T.length pat.length κ=some count)
    (alloc : 132<cap R) (kn : k<cap R) (tn : T.length<cap R) (jn : j+1<cap R) (words : ∀v∈(DynApproxIdx.Main.Op.qry κ pat).words,v<cap R)
    (wide : widthD*Nat.clog 2 (R+3) ≤ w) (signed : 6<2^(w-1)) (bound : T.length+k+1<2^(w-1)) (pm : pat.length<2^(w-1)) :
    opOutput P ω inp ops idx=some (List.range count).reverse ∧ AnswerOK k pat T (List.range count).reverse κ ∧
    WithinBounds P ω inp ops idx (overhead+4*(pat.length+count):ℕ) (cells+overhead:ℕ) ∧
    ∃ d,complete P ω c=some d ∧ d.pc=e ∧ d.coinPos=c.coinPos ∧ Header d k T.length (j+1) ∧
      ∀i,128 ≤ i → i ≠ header+2 → d.mem i=c.mem i := by
  obtain ⟨n,d,tm,trace,res⟩:=route P e u q R w ω c (.qry κ pat) T [] k j at_ pc (by simpa using input) header_ alloc kn tn jn words wide signed bound
    (fun κ' pat' eq=>by cases eq;exact pm)
  obtain ⟨_,_,_,out⟩:=res
  simp only [counted] at out
  obtain ⟨loc,drained,ans,ok,ctr,frame⟩:=out
  have done_ : IsCompleted P d := ⟨⟨0,loc ▸ read0⟩,drained⟩
  have timed:=finished_time P ω c n (trace.done_ ▸ done_) trace.open_
  rw [trace.done_] at timed
  have cost : n ≤ overhead+4*(pat.length+count) := by simpa [charge,counted] using tm
  have limit_:=trace.limits n le_rfl;rw [trace.done_] at limit_
  refine ⟨?_,ok,?_,d,timed.2,loc,limit_.1,⟨?_,?_,ctr⟩,frame⟩
  · simp [opOutput,start,timed.2,ans]
  · refine ⟨c,start,⟨n,timed.1,by exact_mod_cast cost⟩,?_⟩
    intro t ht;rw [timed.1] at ht
    have bound_:=(trace.limits t (ENat.natCast_le_natCast.mp ht)).2
    rw [initialSpace,←Nat.cast_add] at bound_
    obtain ⟨z,eq,sz⟩:=ENat.le_natCast_iff.mp bound_;exact ⟨z,eq,by exact_mod_cast sz⟩
  · exact (congrArg BitVec.toNat (frame _ (by decide) (by decide))).trans header_.1
  · exact (congrArg BitVec.toNat (frame _ (by decide) (by decide))).trans header_.2.1

private theorem maxList (xs : List ℕ) (start : ℕ) : start ≤ xs.foldl max start ∧ ∀v∈xs,v ≤ xs.foldl max start := by
  induction xs generalizing start with
  | nil=>simp
  | cons a xs ih=>
    obtain ⟨stem,others⟩:=ih (max start a)
    exact ⟨(le_max_left ..).trans stem,fun v mem=>by rcases List.mem_cons.mp mem with rfl|tail;exact (le_max_right ..).trans stem;exact others _ tail⟩

private theorem naturalDomain (s k : ℕ) (ops : List TextOp) (j w : ℕ) (o : TextOp) (hk : 1 ≤ k)
    (bounded : RestrictedSeq k s ops) (get : ops[j]?=some o)
    (wide : 8*(widthD+1)*Nat.clog 2 (s+maxLen k ops+maxWord ops+3) ≤ w) :
    Domain (8*(s+maxLen k ops+maxWord ops+3)+132) w k (textAt ops j).length j o := by
  let X:=s+maxLen k ops+maxWord ops+3;let L:=Nat.clog 2 X;let R:=8*X+132
  obtain ⟨_,kpow,count,_,_⟩:=bounded
  obtain ⟨jm,which⟩:=List.getElem?_eq_some_iff.mp get
  have tmem : (textAt ops j).length∈(List.range (ops.length+1)).map (fun i=>(textAt ops i).length) := List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  have tbound : (textAt ops j).length ≤ maxLen k ops := (maxList _ _).2 _ tmem
  have omem : o∈ops := which ▸ List.getElem_mem jm
  have values : ∀v∈o.words,v ≤ maxWord ops := fun v member=>(maxList _ _).2 _ (List.mem_flatMap.mpr ⟨o,omem,member⟩)
  have Xmin : 3 ≤ X := by dsimp [X];omega
  have low : 1 ≤ L := Nat.clog_pos (b:=2) (by decide) (by omega : 1<X)
  have xpow : X ≤ 2^L := Nat.le_pow_clog (by decide) X
  have Radd : R+3 ≤ 64*X := by dsimp [R];omega
  have logR : Nat.clog 2 (R+3) ≤ 7*L := (Nat.clog_le_iff_le_pow (by decide)).mpr (calc
    R+3 ≤ 64*X := Radd
    _ ≤ 64*2^L := Nat.mul_le_mul_left _ xpow
    _ = 2^(6+L) := by rw [pow_add];norm_num
    _ ≤ 2^(7*L) := Nat.pow_le_pow_right (by decide) (by omega))
  have ww : widthD*Nat.clog 2 (R+3) ≤ w := (Nat.mul_le_mul_left _ logR).trans (by change _ ≤ 8*(widthD+1)*L at *;nlinarith only [Nat.zero_le (widthD*L),Nat.zero_le L]) |>.trans wide
  have W8 : 8*L ≤ w := calc
    _ ≤ 8*(widthD+1)*L := Nat.mul_le_mul_right _ (by omega)
    _ ≤ w := wide
  have high : 8*X ≤ 2^(w-1) := calc
    _ ≤ 8*2^L := Nat.mul_le_mul_left _ xpow
    _ = 2^(3+L) := by rw [pow_add];norm_num
    _ ≤ 2^(w-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have capR : R+3 ≤ cap R := by unfold cap;exact Nat.le_self_pow (by decide) _
  have kp : k ≤ s := (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k))).trans kpow
  have nx : (textAt ops j).length ≤ X := by dsimp [X];omega
  have sx : s ≤ X := by dsimp [X];omega
  have vx : maxWord ops ≤ X := by dsimp [X];omega
  have Rval : R=8*X+132 := rfl
  change Domain R w k (textAt ops j).length j o
  refine ⟨by omega,by omega,by omega,by omega,?_,ww,by omega,by omega,?_⟩
  · intro v mem;have vr:=values v mem;omega
  · intro κ pat eq;have len:=values pat.length (by rw [eq];simp [DynApproxIdx.Main.Op.words]);omega

theorem solution (b power : ℕ) (updates hardQueries : ℕ→Program) :
    let P:=machine b power updates hardQueries;let e:=startPc b power;let update:=endPc e;let hard:=update+(updates update).length
    (∀ (scale k : ℕ) (ops : List DynApproxIdx.Main.Op) (i w : ℕ) (op : DynApproxIdx.Main.Op),1 ≤ k → RestrictedSeq k scale ops →
      ops[i]?=some op → 8*(widthD+1)*Nat.clog 2 (scale+maxLen k ops+maxWord ops+3) ≤ w →
      Domain (8*(scale+maxLen k ops+maxWord ops+3)+132) w k (textAt ops i).length i op) ∧
    (∃ (d C : ℕ),0 < C ∧ ∀ (k scale w : ℕ),2 ≤ scale → k ≤ scale → d*Nat.clog 2 (scale+3) ≤ w →
      ∀ (ω : ℕ→BitVec w) (ops : List (List ℕ)),WithinBounds P ω [k,scale] ops 0 ((C:ℝ)*scale) ((C:ℝ)*scale)) ∧
    (∀ (R w k j : ℕ) (T tail : List ℕ) (op : DynApproxIdx.Main.Op),Domain R w k T.length j op →
      ∀ (ω : ℕ→BitVec w) (c : Config w),c.pc=e → c.input=op.words++tail → Header c k T.length j →
      ∃ ticks,ticks ≤ overhead+4*charge k T.length op ∧ Result e update hard op k j T tail c (run P ω c ticks) ∧
        (∀ l<ticks,¬IsCompleted P (run P ω c l)) ∧
        ∀ l ≤ ticks,(run P ω c l).coinPos=c.coinPos ∧ usedCells (run P ω c l) ≤ usedCells c+overhead) ∧
    (∀ (R w k j idx count cells : ℕ) (T pat inp : List ℕ) (ops : List (List ℕ)) (κ : QKind),Domain R w k T.length j (.qry κ pat) →
      directCount k T.length pat.length κ=some count → ∀ (ω : ℕ→BitVec w) (c : Config w),opStart P ω inp ops idx=some c →
      c.pc=e → c.input=(DynApproxIdx.Main.Op.qry κ pat).words → Header c k T.length j → usedCells c=(cells:ℕ∞) →
      opOutput P ω inp ops idx=some (List.range count).reverse ∧ AnswerOK k pat T (List.range count).reverse κ ∧
      WithinBounds P ω inp ops idx (overhead+4*(pat.length+count):ℕ) (cells+overhead:ℕ) ∧
      ∃ d,complete P ω c=some d ∧ d.pc=e ∧ d.coinPos=c.coinPos ∧ Header d k T.length (j+1) ∧
        ∀i,128 ≤ i → i ≠ header+2 → d.mem i=c.mem i) := by
  let P:=machine b power updates hardQueries;let e:=startPc b power;let a:=endPc e;let h:=a+(updates a).length
  obtain ⟨at_,read0,more,eq⟩:=mach b power updates hardQueries
  obtain ⟨d,C,cpos,init⟩:=(native_fixed_scale_initialization b power).2.2
  refine ⟨naturalDomain,⟨d,C,cpos,?_⟩,?_,?_⟩
  · intro k scale w lo fit wide ω ops;rw [eq];exact (init k scale w lo fit wide more ω ops).1
  · intro R w k j T tail op dom ω c pc input header_
    obtain ⟨n,f,cost,trace,out⟩:=route P e a h R w ω c op T tail k j at_ pc input header_ dom.heap dom.threshold dom.text dom.count dom.input dom.width dom.tags dom.sum dom.pattern
    refine ⟨n,cost,trace.done_ ▸ out,trace.open_,trace.limits⟩
  · intro R w k j idx cnt cells T pat inp ops κ dom counted ω c start pc input header_ space
    exact sureQuery P e a h R ω c T pat κ k j cnt cells inp ops idx read0 at_ start space pc input header_ counted dom.heap dom.threshold dom.text dom.count dom.input dom.width dom.tags dom.sum (dom.pattern κ pat rfl)
