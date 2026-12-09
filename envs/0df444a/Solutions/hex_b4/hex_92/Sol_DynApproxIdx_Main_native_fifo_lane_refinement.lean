-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_lane_refinement
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:36:31.345913+00:00
-- url     : https://prove2.me/submissions/d108f749-5789-49fa-abc1-742c08281a16
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f5.hex_a6.Thm_DynApproxIdx_Main_native_fifo_lane_boot
import Theorems.hex_b8.hex_0c.Thm_DynApproxIdx_Main_native_fifo_lane_round
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary
import Theorems.hex_31.hex_96.Thm_DynApproxIdx_Main_native_fifo_matched_job_coins
import Theorems.hex_4b.hex_a1.Thm_DynApproxIdx_Main_native_fifo_live_query_output
import Theorems.hex_2e.hex_c5.Thm_DynApproxIdx_Main_native_fifo_host_input_timeline
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
import Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
import Theorems.hex_e2.hex_bf.Thm_DynBrooks_banked_source_coroutine
import Theorems.hex_c2.hex_e2.Thm_DynBrooks_banked_source_instruction_step
import Theorems.hex_2f.hex_f8.Thm_DynBrooks_banked_source_data_correct

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def put {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) : BankConfig w :=
  {c with cpu:={c.cpu.assign i v with pc:=loc}}

private def go {w : ℕ} (c : BankConfig w) (loc : ℕ) : BankConfig w :=
  {c with cpu:={c.cpu with pc:=loc}}

@[simp] private theorem readPut {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).cpu.mem a = if a=i then v else c.cpu.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]

@[simp] private theorem readGo {w : ℕ} (c : BankConfig w) (loc a : ℕ) :
    (go c loc).cpu.mem a = c.cpu.mem a := rfl

private theorem next {w t : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c x y : BankConfig w}
    (h : bankRun L ω c t=x) (g : bankStep L ω x=y) : bankRun L ω c (t+1)=y := by
  change (bankStep L ω)^[t+1] c=_
  rw [Function.iterate_succ_apply']
  change bankStep L ω (bankRun L ω c t)=y
  rw [h]; exact g

private theorem addAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.add i j k))) (v : BitVec w) (hv : c.cpu.mem j+c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]

private theorem subAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.sub i j k))) (v : BitVec w) (hv : c.cpu.mem j-c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]


private theorem branchAt {w i ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.bltz i label))) (v : Bool)
    (hv : (c.cpu.mem i).msb=v) : bankStep L ω c = go c (if v then label else ep+1) := by
  cases v <;> simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go,hv]

private theorem jumpAt {w ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.jmp label))) : bankStep L ω c = go c label := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go]

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b<2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a<b) := by
  cases w with
  | zero =>
    have ha' : a=0 := by simpa using ha
    have hb' : b=0 := by simpa using hb
    simp [ha',hb']
  | succ w =>
    have ha' : (BitVec.ofNat (w+1) a).toNat = a := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at ha
      rw [pow_succ]; omega
    have hb' : (BitVec.ofNat (w+1) b).toNat=b := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at hb
      rw [pow_succ]; omega
    rw [BitVec.msb_eq_decide,decide_eq_decide]
    by_cases h : a<b
    · have h' : BitVec.ofNat (w+1) a < BitVec.ofNat (w+1) b := by change (BitVec.ofNat (w+1) a).toNat < (BitVec.ofNat (w+1) b).toNat; simpa only [ha',hb'] using h
      rw [BitVec.toNat_sub_of_lt h',ha',hb']
      simp only [Nat.succ_sub_one,pow_succ] at *
      omega
    · have h' : BitVec.ofNat (w+1) b ≤ BitVec.ofNat (w+1) a := by
        change (BitVec.ofNat (w+1) b).toNat ≤ (BitVec.ofNat (w+1) a).toNat
        rw [ha',hb']; omega
      rw [BitVec.toNat_sub_of_le h',ha',hb']
      simp only [Nat.succ_sub_one] at *
      omega


private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem firstComplete {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c d : BankConfig w) :
    bankComplete L ω c=some d ↔ ∃ n, d=bankRun L ω c n ∧ BankCompleted L d ∧ ∀ i<n,¬BankCompleted L (bankRun L ω c i) := by
  classical
  by_cases existsN:∃n,BankCompleted L (bankRun L ω c n)
  · rw [bankComplete,dif_pos existsN,Option.some.injEq]
    constructor
    · intro hd;subst d;exact ⟨_,rfl,Nat.find_spec existsN,fun _ h=>Nat.find_min existsN h⟩
    · rintro ⟨n,hd,done,no⟩
      have hn:Nat.find existsN=n:=by
        have a:=Nat.find_min' existsN (hd▸done)
        have b:¬Nat.find existsN<n:=fun h=>no _ h (Nat.find_spec existsN)
        omega
      rw [hn,hd]
  · rw [bankComplete,dif_neg existsN]
    constructor
    · intro h;cases h
    · rintro ⟨n,h,done,_⟩;exact (existsN ⟨n,h▸done⟩).elim


private theorem selectLive {w : ℕ} (L : BankProgram) (loc : Label→ℕ) (b : Fin 3)
    (linked : ∀ i<5,L[loc .runLive+i]?=(choose Reg.live loc Label.liveImage)[i]?)
    (ω : ℕ→BitVec w) (c : BankConfig w) (pc:c.cpu.pc=loc .runLive) (role:c.cpu.mem Reg.live=BitVec.ofNat w b.val)
    (one:c.cpu.mem Reg.one=1) (wide:6<2^(w-1)) :
    ∃ t,2 ≤ t ∧ t ≤ 5 ∧ let d:=bankRun L ω c t;d.cpu.pc=loc (.liveImage b) ∧ d.cpu.input=c.cpu.input ∧
      d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧ d.cells=c.cells ∧
      ∀ i,i≠Reg.tmp → d.cpu.mem i=c.cpu.mem i := by
  have p0:L[loc .runLive]?=some (.core (.sub Reg.tmp Reg.live Reg.one)):=linked 0 (by decide)
  have p1:L[loc .runLive+1]?=some (.core (.bltz Reg.tmp (loc (.liveImage 0)))):=linked 1 (by decide)
  have p2:L[loc .runLive+2]?=some (.core (.sub Reg.tmp Reg.tmp Reg.one)):=linked 2 (by decide)
  have p3:L[loc .runLive+3]?=some (.core (.bltz Reg.tmp (loc (.liveImage 1)))):=linked 3 (by decide)
  have p4:L[loc .runLive+4]?=some (.core (.jmp (loc (.liveImage 2)))):=linked 4 (by decide)
  have sign0:((0:BitVec w)-1).msb=true:=by change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true;rw [smallDiff _ _ (by omega) (by omega)];decide
  have sign1:((1:BitVec w)-1).msb=false:=by simp
  have sign2:((BitVec.ofNat w 2)-1).msb=false:=by change (BitVec.ofNat w 2-BitVec.ofNat w 1).msb=false;rw [smallDiff _ _ (by omega) (by omega)];decide
  have minus2:BitVec.ofNat w 2-1=1:=by change BitVec.ofNat w (1+1)-1=1;rw [BitVec.ofNat_add];simp
  fin_cases b
  · change c.cpu.mem Reg.live=BitVec.ofNat w 0 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 0-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 0-1:=rfl
    let x2:=go x1 (loc (.liveImage 0))
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 true (by rw [w1];exact sign0))
    refine ⟨2,by decide,by decide,?_⟩
    dsimp only;rw [h2];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x2,x1,hi]
  · change c.cpu.mem Reg.live=BitVec.ofNat w 1 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 1-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 1-1:=rfl
    let x2:=go x1 (loc .runLive+2)
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 false (by rw [w1];exact sign1))
    let x3:=put x2 (loc .runLive+3) Reg.tmp ((0:BitVec w)-1)
    have hv:x2.cpu.mem Reg.tmp-x2.cpu.mem Reg.one=(0:BitVec w)-1:=by change (BitVec.ofNat w 1-1)-c.cpu.mem Reg.one=_;rw [one];simp
    have h3:bankRun L ω c 3=x3:=next h2 (subAt (ep:=loc .runLive+2) rfl p2 _ hv)
    have w3:x3.cpu.mem Reg.tmp=(0:BitVec w)-1:=rfl
    let x4:=go x3 (loc (.liveImage 1))
    have h4:bankRun L ω c 4=x4:=next h3 (branchAt (ep:=loc .runLive+3) rfl p3 true (by rw [w3];exact sign0))
    refine ⟨4,by decide,by decide,?_⟩
    dsimp only;rw [h4];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x4,x3,x2,x1,hi]
  · change c.cpu.mem Reg.live=BitVec.ofNat w 2 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 2-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 2-1:=rfl
    let x2:=go x1 (loc .runLive+2)
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 false (by rw [w1];exact sign2))
    let x3:=put x2 (loc .runLive+3) Reg.tmp ((1:BitVec w)-1)
    have hv:x2.cpu.mem Reg.tmp-x2.cpu.mem Reg.one=(1:BitVec w)-1:=by change (BitVec.ofNat w 2-1)-c.cpu.mem Reg.one=_;rw [one];rw [minus2]
    have h3:bankRun L ω c 3=x3:=next h2 (subAt (ep:=loc .runLive+2) rfl p2 _ hv)
    have w3:x3.cpu.mem Reg.tmp=(1:BitVec w)-1:=rfl
    let x4:=go x3 (loc .runLive+4)
    have h4:bankRun L ω c 4=x4:=next h3 (branchAt (ep:=loc .runLive+3) rfl p3 false (by rw [w3];exact sign1))
    let x5:=go x4 (loc (.liveImage 2))
    have h5:bankRun L ω c 5=x5:=next h4 (jumpAt (ep:=loc .runLive+4) rfl p4)
    refine ⟨5,by decide,by decide,?_⟩
    dsimp only;rw [h5];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x5,x4,x3,x2,x1,hi]

private theorem queryHeader {w : ℕ} (L :BankProgram) (loc:Label→ℕ)
    (linked:∀ i<3,L[loc .query+i]?=(block [] 0 0 loc .query)[i]?)
    (ω : ℕ→BitVec w) (c : BankConfig w) (κ : QKind) (pat : List ℕ)
    (parsed:IngressParsed c (.qry κ pat) (loc .edit) (loc .query)) (zero:c.cpu.mem Reg.zero=0) (two:c.cpu.mem Reg.two=BitVec.ofNat w 2) :
    let d:=bankRun L ω c 3;d.cpu.pc=loc .runLive ∧ d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧
      d.cpu.coinPos=c.cpu.coinPos ∧ d.cells=c.cells ∧ (∀ i,i≠Reg.rawLeft → i≠Reg.headerLeft → d.cpu.mem i=c.cpu.mem i) ∧
      ∀ s : Config w,s.input=(.qry κ pat : Op).words → JobInput d s [2+κ.code,pat.length] := by
  obtain ⟨pc,input,tag,count⟩:=parsed
  have p0:L[loc .query]?=some (.core (.add Reg.rawLeft Reg.position Reg.zero)):=linked 0 (by decide)
  have p1:L[loc .query+1]?=some (.core (.add Reg.headerLeft Reg.two Reg.zero)):=linked 1 (by decide)
  have p2:L[loc .query+2]?=some (.core (.jmp (loc .runLive))):=linked 2 (by decide)
  let x:=put c (loc .query+1) Reg.rawLeft (BitVec.ofNat w pat.length)
  let y:=put x (loc .query+2) Reg.headerLeft (BitVec.ofNat w 2)
  let z:=go y (loc .runLive)
  have h1:bankRun L ω c 1=x:=next (show bankRun L ω c 0=c by rfl) (addAt pc p0 _ (by change c.cpu.mem 17+c.cpu.mem 5=_;rw [count,zero];simp))
  have h2:bankRun L ω c 2=y:=next h1 (addAt (ep:=loc .query+1) rfl p1 _ (by change c.cpu.mem Reg.two+c.cpu.mem Reg.zero=_;rw [two,zero];simp))
  have h3:bankRun L ω c 3=z:=next h2 (jumpAt (ep:=loc .query+2) rfl p2)
  dsimp only;rw [h3];refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i hi hj;simp [z,y,x,hi,hj]
  · intro s hs;refine ⟨by change 2 ≤ 3;decide,rfl,?_,?_,?_⟩
    · change BitVec.ofNat w pat.length=BitVec.ofNat w c.cpu.input.length;rw [input]
    · intro i hi;change i<2 at hi;interval_cases i
      · exact tag
      · exact count
    · change s.input=[2+κ.code,pat.length]++c.cpu.input;rw [hs,input];rfl
private theorem inputFrame {w : ℕ} (a b : BankConfig w) (s : Config w) (h : List ℕ)
    (inp:b.cpu.input=a.cpu.input) (file:∀ i<22,b.cpu.mem i=a.cpu.mem i) (ok:JobInput a s h):JobInput b s h:=by
  obtain ⟨bound,count,raw,data,words⟩:=ok
  refine ⟨bound,(file _ (by decide)).trans count,?_,?_,?_⟩
  · rw [inp,file _ (by decide)];exact raw
  · intro j hj;rw [file _ (by omega)];exact data j hj
  · rw [inp];exact words
private theorem prepareQuery (ingress : ReplayIngressSpec) (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram)
    (linked : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?)
    {w : ℕ} (ω : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (b : Fin 3) (κ : QKind) (pat : List ℕ)
    (wide : 6<2^(w-1)) (pc:c.cpu.pc=loc .waitInput) (input:c.cpu.input=(.qry κ pat : Op).words)
    (virtual:s.input=(.qry κ pat : Op).words) (role:c.cpu.mem Reg.live=BitVec.ofNat w b.val) (one:c.cpu.mem Reg.one=1)
    (zero:c.cpu.mem Reg.zero=0) (two:c.cpu.mem Reg.two=BitVec.ofNat w 2) :
    ∃ t,t ≤ 17 ∧ let d:=bankRun L ω c t;d.cpu.pc=loc (.liveImage b) ∧ d.cpu.input=pat ∧ d.cpu.output=c.cpu.output ∧
      d.cpu.coinPos=c.cpu.coinPos ∧ d.cells=c.cells ∧ (∀ (i : ℕ), i=4 ∨ i=5 ∨ 25 ≤ i → d.cpu.mem i=c.cpu.mem i) ∧
      JobInput d s [2+κ.code,pat.length] := by
  obtain ⟨a,ma,parsed,_,fr1,io1,_⟩:=ingress.1 L (loc .waitInput) (loc .edit) (loc .query) (linked .waitInput)
    w ω c (c.cpu.mem 3).toNat (.qry κ pat) pc input (by simp) one zero wide (by intro i h;cases h)
  let x:=bankRun L ω c a
  have keep1 (i : ℕ) (ok:i=4 ∨ i=5 ∨ 25 ≤ i) :x.cpu.mem i=c.cpu.mem i:=fr1 i (by omega) (by omega)
  obtain ⟨cells1,out1,coin1⟩:=io1 a le_rfl
  have zero1:x.cpu.mem Reg.zero=0:=(keep1 5 (by omega)).trans zero
  have two1:x.cpu.mem Reg.two=BitVec.ofNat w 2:=(keep1 84 (by omega)).trans two
  obtain ⟨run2,inp2,out2,coin2,cells2,fr2,head⟩:=queryHeader L loc (linked .query) ω x κ pat parsed zero1 two1
  let y:=bankRun L ω x 3
  have keep2 (i : ℕ) (ok:i=4 ∨ i=5 ∨ 25 ≤ i) :y.cpu.mem i=c.cpu.mem i:=
    (fr2 i (by change i≠20;omega) (by change i≠21;omega)).trans (keep1 i ok)
  obtain ⟨u,_,mu,pc3,inp3,out3,coin3,cells3,fr3⟩:=selectLive L loc b (linked .runLive) ω y run2
    ((keep2 41 (by omega)).trans role) ((keep2 4 (by omega)).trans one) wide
  let z:=bankRun L ω y u
  have joined:bankRun L ω c (a+3+u)=z:=by rw [runAdd L ω c (a+3),runAdd L ω c a]
  refine ⟨a+3+u,by omega,?_⟩;dsimp only;rw [joined]
  refine ⟨pc3,inp3.trans (inp2.trans parsed.2.1),out3.trans (out2.trans out1),coin3.trans (coin2.trans coin1),
    cells3.trans (cells2.trans cells1),?_,?_⟩
  · intro i ok;exact (fr3 i (by change i≠24;omega)).trans (keep2 i ok)
  · exact inputFrame y z s _ inp3 (fun i hi=>fr3 _ (by change i≠24;omega)) (head s virtual)

private theorem feedsAppend {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (start : Option (BankConfig w))
    (xs ys : List (List ℕ)) :
    bankStateFrom L ω start (xs++ys)=bankStateFrom L ω (bankStateFrom L ω start xs) ys := by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (bankComplete L ω (bankFeed c x))

private theorem finishedPrefix {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (hi : i ≤ ops.length) : (bankStart L ω inp ops i).bind (bankComplete L ω)=
      bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) := by
  cases i with
  | zero=>cases h:bankComplete L ω (bankInit w inp) <;>simp [bankStart,h,bankStateFrom]
  | succ i=>
    have inRange:i<ops.length:=by omega
    rw [List.take_succ_eq_append_getElem inRange,feedsAppend]
    simp only [bankStart,List.getElem?_eq_getElem inRange]
    cases h:bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) with
    | none=>rfl
    | some c=>cases h':bankComplete L ω (bankFeed c ops[i]) <;>simp [bankStateFrom,h']

private theorem incrementStart {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (hi:i<ops.length) : bankStart L ω inp ops (i+1)=
    ((bankStart L ω inp ops i).bind (bankComplete L ω)).map (fun d=>bankFeed d ops[i]) := by
  rw [finishedPrefix L ω inp ops i hi.le]
  simp only [bankStart,List.getElem?_eq_getElem hi]
  cases bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) <;>rfl


private theorem hostUntil {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops : List (List ℕ)) (last i : ℕ)
    (c : BankConfig w) (n : ℕ) (early : ∀ a<n,¬BankCompleted L (bankRun L ω c a)) :
    (hostTick L ops last ω)^[n] (⟨i,c⟩:HostCursor w)=⟨i,bankRun L ω c n⟩ := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih (fun a ha=>early _ (by omega))]
    have openNow:=early n (by omega)
    simp only [hostTick,openNow,if_false]
    change (⟨i,bankStep L ω (bankRun L ω c n)⟩:HostCursor w)=⟨i,_⟩
    rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]


private theorem imageOpen (R : Program) (cap slice : ℕ) (b : Fin 3) (loc : Label→ℕ) (L : BankProgram)
    (linked:∀ i,i<(block R cap slice loc (.liveImage b)).length → L[loc (.liveImage b)+i]?=(block R cap slice loc (.liveImage b))[i]?) :
    ∀ j,L[loc (.liveImage b)]?≠some (.core (.read j)) := by
  let θ:=sourceLayout R b (loc (.liveImage b)) (loc (.liveImage b)) (loc .liveDone) (loc .trap) true
  have head:(θ.code R)[0]?=some (.core (.sub 19 21 4)):=rfl
  have p:=linked 0 (List.getElem?_eq_some_iff.mp head).choose
  change L[loc (.liveImage b)+0]?=(θ.code R)[0]? at p;rw [Nat.add_zero,head] at p
  intro j bad;rw [p] at bad;cases bad

private theorem pairedQuery (linked : LinkedProgramSpec) (ingress : ReplayIngressSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (scan : OracleScanSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last op : ℕ)
    {w : ℕ} (ω v : ℕ→BitVec w) (b : Fin 3) (c : BankConfig w) (s : Config w) (κ : QKind) (pat : List ℕ)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v)
    (reached:∃ t,(hostTick (program R cap slice) (σ.map Op.words) last ω)^[t] (initialCursor w k)=⟨op,c⟩)
    (wide:6 < 2^(w-1)) (fits:pat.length+1 < 2^(w-1)) (pc:c.cpu.pc=address R cap slice .waitInput)
    (input:c.cpu.input=(.qry κ pat : Op).words) (virtual:s.input=(.qry κ pat : Op).words)
    (role:c.cpu.mem Reg.live=BitVec.ofNat w b.val) (boot:c.cpu.mem Reg.booting=0)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (two:c.cpu.mem Reg.two=BitVec.ofNat w 2)
    (bankRep:LaneBank R b (fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen) (liveScript k σ op).tag c s) :
    ∀ done,bankComplete (program R cap slice) ω c=some done → ∃ y,complete R (laneWords (liveScript k σ op).tag v) s=some y ∧
      done.cpu.output=c.cpu.output++y.output.drop s.output.length := by
  let L:=program R cap slice;let loc:=address R cap slice
  let id:=(liveScript k σ op).tag;let η:=laneWords id v
  let init:=initialCursor w k;let tick:=hostTick L (σ.map Op.words) last ω
  have atLabel:∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]? := (linked R cap slice).2
  obtain ⟨marks,cells,counter⟩:=bankRep
  obtain ⟨a,ma,entry,raw,_,cursor,bank,frame,header⟩:=prepareQuery ingress R cap slice loc L atLabel ω c s b κ pat wide pc input virtual role one zero two
  let x:=bankRun L ω c a
  have whereX:x.cpu.pc=loc (.liveImage b):=entry
  have pos:x.cpu.coinPos=c.cpu.coinPos:=cursor
  have oneX:x.cpu.mem 4=1:=(frame 4 (by omega)).trans one
  have zeroX:x.cpu.mem 5=0:=(frame 5 (by omega)).trans zero
  have base:128 ≤ sourceMarks R b:=by simp [sourceMarks]
  have mx:SourcePCMarks x (sourceMarks R b) R.length s.pc:=fun i hi=>(frame _ (by omega)).trans (marks i hi)
  have bx:∀ i,x.cells (b.val,i)=s.mem i:=by intro i;change (bankRun L ω c a).cells (b.val,i)=_;rw [bank];exact cells i
  have fitX:x.cpu.input.length+1 < 2^(w-1):=by change (bankRun L ω c a).cpu.input.length + 1 < _;rw [raw];exact fits
  have onX:¬BankCompleted L x:=by rintro ⟨⟨j,h⟩,_⟩;rw [whereX] at h;exact imageOpen R cap slice b loc L (atLabel (.liveImage b)) j h
  have hx:∃ t,tick^[t] init=⟨op,x⟩:=by
    obtain ⟨r,rr⟩:=reached;refine ⟨a+r,?_⟩;rw [Function.iterate_add_apply,rr]
    exact hostUntil L ω _ last op c a (fun j hj=>noEarly L ω c a onX j hj.le)
  have matched:=native_fifo_matched_job_coins linked scan oneStep R cap slice k σ last op 0 b w ω v paired x s [2+κ.code,pat.length] hx (by omega) fitX whereX oneX zeroX mx header bx (pos▸counter)
  have draws (i z : ℕ) (coin:R[(run R η s i).pc]?=some (.coin z)):ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos:=by
    rw [←pos];exact (matched.2 (by decide)).1 i z coin
  intro done finished
  obtain ⟨y,hy,out,_⟩:=native_fifo_live_query_output linked ingress oneStep jobs R cap slice b w ω η c s κ pat wide fits pc input virtual role boot one zero two marks cells draws done finished
  exact ⟨y,hy,out⟩

private theorem lastSource {w : ℕ} (R : Program) (η : ℕ→BitVec w) (input : List ℕ) (ops : List (List ℕ))
    (x : List ℕ) (c : Config w) (hc:stateAt R η input ops ops.length=some c) : opStart R η input (ops++[x]) (ops.length+1)=some (feed c x) :=by
  have past:stateAt R η input (ops++[x]) ops.length=some c:=by simpa [stateAt] using hc
  simp [opStart,past,List.getElem?_append_right]

private theorem maxBounds (xs : List ℕ) (init : ℕ) (b : ℕ) : xs.foldl max init ≤ b ↔ init ≤ b ∧ ∀ x∈xs,x ≤ b :=by
  induction xs generalizing init with
  | nil=>simp
  | cons a xs ih=>simp [ih,max_le_iff,and_assoc]
private theorem querySize (k : ℕ) (σ : List Op) (w i : ℕ) (κ : QKind) (pat : List ℕ)
    (fit:4*widthReq k σ ≤ w) (used:σ[i]?=some (.qry κ pat)) : 6 < 2^(w-1) ∧ pat.length+1 < 2^(w-1) :=by
  have usedOp:.qry κ pat∈σ:=List.mem_of_getElem? used
  have member:pat.length∈σ.flatMap Op.words:=List.mem_flatMap.mpr ⟨.qry κ pat,usedOp,by simp [Op.words]⟩
  have limit:pat.length ≤ maxWord σ:=(maxBounds _ 0 (maxWord σ)).1 le_rfl |>.2 _ member
  let m:=maxLen k σ+maxWord σ+3;let width:=widthReq k σ
  have maxWordFits:m ≤ 2^width:=Nat.le_pow_clog (by decide : 1 < 2) m
  have three:3 ≤ m:=by dsimp [m];omega
  have minWidth:2 ≤ width:=by
    by_contra hf;interval_cases width <;>norm_num at maxWordFits <;>omega
  change 4*width ≤ w at fit
  have monotone:2^width ≤ 2^(w-1):=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have eight:(8:ℕ) ≤ 2^(w-1):=by change 2^3 ≤ 2^(w-1);exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor <;> dsimp only [m] at maxWordFits <;>omega

private noncomputable def boundaryState {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (i : ℕ) :=
  bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i)
private theorem stateZero {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) :
    boundaryState L ω k σ 0=bankComplete L ω (bankInit w [k]) :=by
  unfold boundaryState;simp only [List.take_zero];cases bankComplete L ω (bankInit w [k]) <;>rfl
private theorem stateSucc {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (i : ℕ) (o : Op) (ho:σ[i]?=some o) :
    boundaryState L ω k σ (i+1)=(boundaryState L ω k σ i).bind (fun c=>bankComplete L ω (bankFeed c o.words)) :=by
  have atOp:(σ.map Op.words)[i]?=some o.words:=by simp [List.getElem?_map,ho]
  have inRange:i < (σ.map Op.words).length:=(List.getElem?_eq_some_iff.mp atOp).choose
  have same:(σ.map Op.words)[i]=o.words:=(List.getElem?_eq_some_iff.mp atOp).choose_spec
  unfold boundaryState;rw [List.take_succ_eq_append_getElem inRange,feedsAppend,same]
  cases bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i) with
  | none=>rfl
  | some d=>simp only [Option.bind_some,bankStateFrom];cases bankComplete L ω (bankFeed d o.words) <;>rfl

private theorem inductionAll {w : ℕ} (R : Program) (cap slice k d : ℕ) (σ : List Op) (last : ℕ) (ω v : ℕ→BitVec w)
    (upto:last ≤ σ.length) (boot:LaneBoot R cap slice k d σ last ω v) (round:LaneRound R cap slice k d σ last ω v)
    (i : ℕ) (hi:i ≤ last) : let L:=program R cap slice;
    (∀ x,boundaryState L ω k σ i=some x → LaneBoundary R cap slice k σ last i v x) ∧
      (lanesFinish R k d w v → ∃ x,boundaryState L ω k σ i=some x) :=by
  let L:=program R cap slice
  change (∀ x,boundaryState L ω k σ i=some x → LaneBoundary R cap slice k σ last i v x) ∧ _
  induction i with
  | zero=>rw [stateZero];exact boot
  | succ i ih=>
    have bound:i < σ.length:=by omega
    obtain ⟨pred,progress⟩:=ih (by omega)
    let o:=σ[i]
    have got:σ[i]?=some o:=List.getElem?_eq_getElem bound
    have after:=stateSucc L ω k σ i o got
    constructor
    · intro x hx
      change boundaryState L ω k σ (i+1)=some x at hx;rw [after] at hx
      cases before:boundaryState L ω k σ i with
      | none=>simp [before] at hx
      | some p=>
        simp only [before,Option.bind_some] at hx
        exact (round i (by omega) p before (pred p before) o got).1 x hx
    · intro finite
      obtain ⟨p,hp⟩:=progress finite
      obtain ⟨x,hx⟩:=(round i (by omega) p hp (pred p hp) o got).2 finite
      exact ⟨x,by change boundaryState L ω k σ (i+1)=some x;rw [after,hp,Option.bind_some,hx]⟩

private theorem withOutput {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (i : ℕ)
    (bound:i ≤ σ.length) (d : BankConfig w) (done:boundaryState L ω k σ i=some d) : ∃ out,bankOutput L ω [k] (σ.map Op.words) i=some out:=by
  have count:i ≤ (σ.map Op.words).length:=by simpa using bound
  have ins: (bankStart L ω [k] (σ.map Op.words) i).bind (bankComplete L ω)=some d:=(finishedPrefix L ω _ _ _ count).trans done
  cases hc:bankStart L ω [k] (σ.map Op.words) i with
  | none=>simp [hc] at ins
  | some st=>simp only [hc,Option.bind_some] at ins;exact ⟨d.cpu.output.drop st.cpu.output.length,by simp [bankOutput,hc,ins]⟩

private theorem actualQuery {w : ℕ} (linked : LinkedProgramSpec) (ingress : ReplayIngressSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (scan : OracleScanSpec) (R : Program) (cap slice k : ℕ) (σ : List Op)
    (i : ℕ) (ω v : ℕ→BitVec w) (paired:DemandMatches (demand R cap slice k σ (i+1) w) ω v)
    (κ : QKind) (pat out : List ℕ) (isQuery:σ[i]?=some (.qry κ pat)) (fit:4*widthReq k σ ≤ w)
    (represent:∀ c,boundaryState (program R cap slice) ω k σ i=some c → LaneBoundary R cap slice k σ (i+1) i v c)
    (correct:(onlineReplay k cap σ i).2.live++[.qry κ pat]=(liveScript k σ (i+1)).history)
    (output:bankOutput (program R cap slice) ω [k] (σ.map Op.words) (i+1)=some out) :
    let A:=liveScript k σ (i+1);let size:=prefixSize k σ A.start;
    opOutput R (laneWords A.tag v) [k,size] (A.history.map Op.words) A.history.length=some out :=by
  let L:=program R cap slice;let A:=liveScript k σ (i+1);let p:=onlineReplay k cap σ i;let q:=Op.qry κ pat
  let size:=prefixSize k σ A.start;let η:=laneWords A.tag v
  have bound:i < σ.length:=(List.getElem?_eq_some_iff.mp isQuery).choose
  have hL:(i+1) ≤ (σ.map Op.words).length:=by simpa using bound
  have parsed:(σ.map Op.words)[i]?=some q.words:=by simp [List.getElem?_map,isQuery,q]
  have startEq:bankStart L ω [k] (σ.map Op.words) (i+1)=(boundaryState L ω k σ i).map (fun c=>bankFeed c q.words):=by
    simp only [bankStart,parsed];change (match boundaryState L ω k σ i,some q.words with | some c,some x=>some (bankFeed c x) | _,_=>none)=_;cases boundaryState L ω k σ i <;>rfl
  change bankOutput L ω [k] (σ.map Op.words) (i+1)=some out at output
  cases prev:boundaryState L ω k σ i with
  | none=>simp [bankOutput,startEq,prev] at output
  | some c=>
    have start:bankStart L ω [k] (σ.map Op.words) (i+1)=some (bankFeed c q.words):=by simp [startEq,prev]
    cases closed:bankComplete L ω (bankFeed c q.words) with
    | none=>simp [bankOutput,start,closed] at output
    | some done=>
      have wrote:done.cpu.output.drop c.cpu.output.length=out:=by
        unfold bankOutput at output;rw [start] at output
        change (bankComplete L ω (bankFeed c q.words)).bind (fun d=>some (d.cpu.output.drop c.cpu.output.length))=some out at output
        rw [closed] at output;exact Option.some.inj output
      have fields:=represent c prev
      obtain ⟨pc,_,boot,one,zero,two,clock,_,_,_,_,_,⟨src,sd,_,srcBank⟩,_⟩:=fields
      have role:c.cpu.mem Reg.live=BitVec.ofNat w p.1.roles.live.val:=clock.2.2.1
      have reached:∃ t,(hostTick L (σ.map Op.words) (i+1) ω)^[t] (initialCursor w k)=⟨i+1,bankFeed c q.words⟩:=
        (native_fifo_host_input_timeline L ω [k] (σ.map Op.words) (i+1) hL).2.1 (i+1) le_rfl _ start
      obtain ⟨width,space⟩:=querySize k σ w i κ pat fit isQuery
      have fed:LaneBank R p.1.roles.live (fun r=>(virtualLanes (oracle R cap slice k σ (i+1) w) (initialCursor w k) v r).seen) A.tag (bankFeed c q.words) (feed src q.words):=srcBank
      obtain ⟨y,finish,addOut⟩:=pairedQuery linked ingress oneStep jobs scan R cap slice k σ (i+1) (i+1) ω v p.1.roles.live (bankFeed c q.words) (feed src q.words) κ pat paired reached width space pc rfl rfl role boot one zero two fed done closed
      have same:y.output.drop src.output.length=out:=by
        change done.cpu.output=c.cpu.output++y.output.drop src.output.length at addOut;rw [addOut,List.drop_left] at wrote;exact wrote
      change stateAt R η [k,size] (p.2.live.map Op.words) p.2.live.length=some src at sd
      have earlier:=lastSource R η [k,size] (p.2.live.map Op.words) q.words src (by simpa using sd)
      change p.2.live++[q]=A.history at correct
      have srcStart:opStart R η [k,size] (A.history.map Op.words) A.history.length=some (feed src q.words):=by
        rw [←correct];simpa using earlier
      change opOutput R η [k,size] (A.history.map Op.words) A.history.length=some out
      change complete R η (feed src q.words)=some y at finish
      simp only [opOutput,srcStart,finish,Option.map_some,Option.some.injEq];exact same

private theorem ofBoundaries (c : ℝ) (e cap : ℕ) (flush : Flushes cap) (linked : LinkedProgramSpec)
    (scan : OracleScanSpec) (source : StreamingJobStepSpec) (ingress : ReplayIngressSpec)
    (boot : LaneKernels c e cap @LaneBoot) (round : LaneKernels c e cap @LaneRound) : LaneRefinement c e cap :=by
  intro K d R positive limit
  obtain ⟨cb,base⟩:=boot K d R positive limit
  obtain ⟨cr,step⟩:=round K d R positive limit
  let width:=max 4 (max cb cr)
  refine ⟨width,?_⟩
  intro k hk σ valid w fit last hlast copies A s ask start L ω v paired
  have bw:cb*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_trans (le_max_left cb cr) (le_max_right 4 _))).trans fit
  have rwid:cr*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_trans (le_max_right cb cr) (le_max_right 4 _))).trans fit
  have four:4*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_max_left 4 (max cb cr))).trans fit
  let slice:=initialSteps K
  have matchNow:DemandMatches (demand R cap slice k σ last w) ω v:=paired
  have hbase:=base k hk σ valid w bw last hlast copies ω v matchNow
  have hround:=step k hk σ valid w rwid last hlast copies ω v matchNow
  have atI:=inductionAll R cap slice k d σ last ω v hlast hbase hround
  have jobs:StreamingJobRunSpec:=(bank_streaming_source_job (banked_source_coroutine (banked_source_instruction_step banked_source_data_correct).1)).2
  constructor
  · intro i κ pat out hlast' op returned
    subst last
    change opOutput R (laneWords (liveScript k σ (i+1)).tag v) [k,prefixSize k σ (liveScript k σ (i+1)).start] ((liveScript k σ (i+1)).history.map Op.words) (liveScript k σ (i+1)).history.length=some out
    have correct:=((online_fifo_controller k cap σ (flush k hk σ valid) i (by omega)).2 _ op).1
    exact actualQuery linked ingress source jobs scan R cap slice k σ i ω v matchNow κ pat out op four (atI i (by omega)).1 correct returned
  · intro finite
    obtain ⟨st,hst⟩:=(atI last le_rfl).2 finite
    obtain ⟨out,hout⟩:=withOutput L ω k σ last hlast st hst
    have validOps:last ≤ (σ.map Op.words).length:=by simpa using hlast
    obtain ⟨t,_,_,_,_,stopped⟩:=(native_fifo_host_input_timeline L ω [k] (σ.map Op.words) last validOps).2.2.2 scan (laneAt R cap slice k σ) v paired out hout
    exact ⟨_,stopped⟩

theorem solution (c : ℝ) (e cap : ℕ) (hc : 1<c) (flush : Flushes cap)
    (linked : LinkedProgramSpec) (scan : OracleScanSpec) (source : StreamingJobStepSpec)
    (ingress : ReplayIngressSpec) (clock : PhaseClockSpec) (queue : QueueBankKernelSpec)
    (frozen : FrozenSnapshotSpec) (sweep : RetirementBankSpec) : LaneRefinement c e cap := by
  exact ofBoundaries c e cap flush linked scan source ingress
    (native_fifo_lane_boot c e cap linked scan source)
    (native_fifo_lane_round c e cap hc flush linked scan source ingress clock queue frozen sweep)
