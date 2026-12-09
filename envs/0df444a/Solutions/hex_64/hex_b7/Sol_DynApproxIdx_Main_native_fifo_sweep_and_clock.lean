-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_sweep_and_clock
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:27.42813+00:00
-- url     : https://prove2.me/submissions/88d9ea6b-10bb-4272-b885-c850f8c83169

import Definitions.hex_d6.hex_dc.Def_DynApproxIdx_Main_NativePhaseClockImage

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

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
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a< b) := by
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
    by_cases h : a< b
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
  | zero=> rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤ n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private def Linked (L : BankProgram) (entry : ℕ) (frag : BankProgram) := ∀ j< frag.length,L[entry+j]?=frag[j]?
private theorem prefixLink {L x y : BankProgram} {e : ℕ} (h:Linked L e (x++y)) : Linked L e x := by
  intro i hi;exact (h i (by simp;omega)).trans (List.getElem?_append_left hi)
private theorem suffixLink {L x y : BankProgram} {e : ℕ} (h:Linked L e (x++y)) : Linked L (e+x.length) y := by
  intro i hi
  have t:=h (x.length+i) (by simp;omega)
  rw [List.getElem?_append_right (by omega)] at t
  simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using t

open LaunchImage (Image)
private abbrev vi {w} (c : BankConfig w) := LaunchImage.view c
private structure Travel {w} (L : BankProgram) (ω : ℕ → BitVec w) (s d : BankConfig w) (t extra : ℕ) : Prop where
  reached : bankRun L ω s t=d
  input : d.cpu.input=s.cpu.input
  output : d.cpu.output=s.cpu.output
  coins : d.cpu.coinPos=s.cpu.coinPos
  space : ∀j≤ t,(bankRun L ω s j).cells.support.card≤ s.cells.support.card+extra
private theorem Travel.then {w L} {ω : ℕ → BitVec w} {s d v : BankConfig w} {t u x y} (a : Travel L ω s d t x)
    (b : Travel L ω d v u y) : Travel L ω s v (t+u) (x+y) := by
  refine ⟨by rw [runAdd,a.reached,b.reached],b.input.trans a.input,b.output.trans a.output,b.coins.trans a.coins,?_⟩
  intro j hj;by_cases early : j≤ t
  · have := a.space j early;omega
  · have eq : j=t+(j-t) := by omega
    rw [eq,runAdd,a.reached]
    have hb := b.space (j-t) (by omega)
    have ha := a.space t le_rfl;rw [a.reached] at ha;omega
private theorem Travel.cast {w L} {ω : ℕ → BitVec w} {s d : BankConfig w} {t x t' x'} (a : Travel L ω s d t x)
    (et:t=t') (ex:x≤ x') : Travel L ω s d t' x' := by
  subst t';exact ⟨a.reached,a.input,a.output,a.coins,fun j h => le_trans (a.space j h) (by omega)⟩
private theorem jumpTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (e leave : ℕ)
    (pc : s.cpu.pc=e) (ins : L[e]?=some (jump leave)) : Travel L ω s (go s leave) 1 0 := by
  have one : bankRun L ω s 1=go s leave := jumpAt pc ins
  exact ⟨one,rfl,rfl,rfl,fun j hj => by interval_cases j <;> first | exact Nat.le_refl _ | rw [one];exact Nat.le_refl _⟩
private def legal : BankInstr → Bool
  | .core (.one _) | .core (.add ..) | .core (.sub ..) | .core (.mul ..) | .core (.udiv ..) | .put _ (.lit _) _ | .count .. => true
  | _ => false
private def puts : BankProgram → ℕ
  | [] => 0
  | .put .. :: xs => 1+puts xs
  | _ :: xs => puts xs
private theorem exec_one {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (op : BankInstr)
    (link : L[s.cpu.pc]?=some op) (valid : legal op=true) :
    let d:=bankStep L ω s
    d.cpu.pc=s.cpu.pc+1 ∧ vi d=LaunchImage.execLine (vi s) op ∧
    Travel L ω s d 1 (puts [op]) := by
  have card (b x a : ℕ) : (s.cells.update (b,x) (s.cpu.mem a)).support.card≤ s.cells.support.card+1 :=
    (Finset.card_le_card (Finsupp.support_update_subset ..)).trans (Finset.card_insert_le _ _)
  have ex : bankRun L ω s 1=bankStep L ω s := rfl
  cases op with
  | core ins =>
    cases ins <;> simp [legal] at valid <;>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,step,link,List.getElem?_map,BankInstr.coreOpcode,Config.assign]
      | simp [bankStep,step,link,List.getElem?_map,BankInstr.coreOpcode,vi,LaunchImage.view,LaunchImage.execLine,LaunchImage.Image.write,Config.assign]
  | put b key a =>
    cases key with
    | reg => simp [legal] at valid
    | lit x =>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,BankKey.eval,card]
      | simp [bankStep,link,vi,LaunchImage.view,LaunchImage.execLine,BankKey.eval]
  | count b r =>
    refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
    | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,Config.assign]
    | simp [bankStep,link,vi,LaunchImage.view,LaunchImage.execLine,LaunchImage.Image.write,LaunchImage.Image.bankCount,bankKeys,Config.assign]
  | _ => simp [legal] at valid
private theorem straightTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (ops : BankProgram) (e : ℕ) (s : BankConfig w)
    (pc : s.cpu.pc=e) (link : Linked L e ops) (valid : ∀ op∈ops,legal op=true) :
    ∃ d, Travel L ω s d ops.length (puts ops) ∧ d.cpu.pc=e+ops.length ∧ vi d=LaunchImage.execute (vi s) ops := by
  induction ops generalizing s e with
  | nil =>
    refine ⟨s,⟨rfl,rfl,rfl,rfl,?_⟩,by simpa using pc,rfl⟩
    intro j hj
    have hz : j=0 := by simpa using hj
    subst j
    exact Nat.le_refl _
  | cons op ops ih =>
    let d := bankStep L ω s
    have code : L[s.cpu.pc]?=some op := pc ▸ link 0 (by simp)
    obtain ⟨dp,di,dt⟩ := exec_one L ω s op code (valid _ (by simp))
    have tl : Linked L (e+1) ops := by
      intro j hj;have t:=link (j+1) (by simp;omega)
      simpa only [List.getElem?_cons_succ,show e+(j+1)=e+1+j by omega] using t
    obtain ⟨v,vt,vp,vm⟩ := ih (e+1) d (dp.trans (congrArg (·+1) pc)) tl (fun x hx=> valid x (by simp [hx]))
    refine ⟨v,(dt.then vt).cast (by simp;omega) (by cases op <;> simp [puts]),by simp;omega,?_⟩
    change vi v=LaunchImage.execute (LaunchImage.execLine (vi s) op) ops
    exact vm.trans (congrArg (fun z => LaunchImage.execute z ops) di)
private theorem blockTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (ops : BankProgram) (e leave : ℕ) (s : BankConfig w)
    (pc : s.cpu.pc=e) (link : Linked L e (ops++[jump leave])) (valid : ∀ op∈ops,legal op=true) :
    ∃ d, Travel L ω s d (ops.length+1) (puts ops) ∧ d.cpu.pc=leave ∧ vi d=LaunchImage.execute (vi s) ops := by
  obtain ⟨d,tr,dp,im⟩ := straightTrip L ω ops e s pc (prefixLink link) valid
  have ji := suffixLink link 0 (by simp)
  have jt := jumpTrip L ω d _ leave dp (by simpa using ji)
  exact ⟨go d leave,(tr.then jt).cast rfl (by omega),rfl,im⟩
private theorem chooseTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (e r : ℕ) (loc : Label→ℕ)
    (label : Fin 3→Label) (b : Fin 3) (pc : s.cpu.pc=e) (link : Linked L e (choose r loc label))
    (fit : 2<2^(w-1)) (reg : s.cpu.mem r=BitVec.ofNat w b.val) (one : s.cpu.mem Reg.one=1) :
    ∃ d t z, t≤5 ∧ Travel L ω s d t 0 ∧ d.cpu.pc=loc (label b) ∧ vi d=(vi s).write Reg.tmp z := by
  have op0:=link 0 (by simp [choose]);have op1:=link 1 (by simp [choose]);have op2:=link 2 (by simp [choose]);have op3:=link 3 (by simp [choose]);have op4:=link 4 (by simp [choose])
  simp [choose] at op0 op1 op2 op3 op4
  let v:=BitVec.ofNat w b.val-1
  let a:=put s (e+1) Reg.tmp v
  have t1 : bankRun L ω s 1=a := subAt pc op0 _ (by rw [reg,one])
  have sg : (a.cpu.mem Reg.tmp).msb=decide (b.val<1) := by simpa [a,v] using smallDiff (w:=w) b.val 1 (by omega) (by omega)
  have t2 := next t1 (branchAt (c:=a) (ω:=ω) rfl op1 _ sg)
  by_cases bz : b.val=0
  · have eq : b=0 := Fin.ext bz
    subst b;simp at t2
    refine ⟨_,2,v,by decide,⟨t2,rfl,rfl,rfl,?_⟩,rfl,rfl⟩
    intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [t2];exact Nat.le_refl _
  · have f : ¬b.val<1 := by omega
    simp only [decide_eq_false f,Bool.false_eq_true,if_false] at t2
    let c:=go a (e+2)
    have tc : bankRun L ω s 2=c := t2
    let d:=put c (e+3) Reg.tmp (v-1)
    have td : bankRun L ω s 3=d := next tc (subAt (c:=c) (ω:=ω) rfl op2 _ (by simp [c,a,one,Reg.one,Reg.tmp]))
    have hv : v=BitVec.ofNat w (b.val-1) := by
      change BitVec.ofNat w b.val-BitVec.ofNat w 1=_
      conv_lhs => lhs;rw [show b.val=b.val-1+1 by omega,←BitVec.ofNat_add_ofNat]
      simp
    have sg2 : (d.cpu.mem Reg.tmp).msb=decide (b.val<2) := by
      calc
        _ = decide (b.val-1<1) := by simpa [d,hv] using smallDiff (w:=w) (b.val-1) 1 (by omega) (by omega)
        _ = _ := by rw [decide_eq_decide];omega
    have te := next td (branchAt (c:=d) (ω:=ω) rfl op3 _ sg2)
    have im : vi d=(vi s).write Reg.tmp (v-1) := by simp [vi,d,c,a,go,put,Config.assign,LaunchImage.view,LaunchImage.Image.write,Function.update_idem]
    by_cases bo : b.val=1
    · have eq : b=1 := Fin.ext bo
      subst b;simp at te
      refine ⟨_,4,v-1,by decide,⟨te,rfl,rfl,rfl,?_⟩,rfl,im⟩
      intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [tc];exact Nat.le_refl _ | rw [td];exact Nat.le_refl _ | rw [te];exact Nat.le_refl _
    · have eq : b=2 := Fin.ext (by change b.val=2;omega)
      subst b;simp at te
      have tf := next te (jumpAt (ω:=ω) (show (go d ((e+3)+1)).cpu.pc=e+4 from rfl) op4)
      refine ⟨_,5,v-1,by decide,⟨tf,rfl,rfl,rfl,?_⟩,rfl,im⟩
      intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [tc];exact Nat.le_refl _ | rw [td];exact Nat.le_refl _ | rw [te];exact Nat.le_refl _ | rw [tf];exact Nat.le_refl _
private def isolate (e : ℕ) (xs : BankProgram) : BankProgram := List.replicate e (.core .halt)++xs
private theorem isoLink (e : ℕ) (xs : BankProgram) : Linked (isolate e xs) e xs := by
  intro i hi;simp [isolate,List.getElem?_append_right]
private theorem outside {w} {ω : ℕ→BitVec w} (e : ℕ) (xs : BankProgram) (z : BankConfig w)
    (out : ¬(e≤z.cpu.pc ∧ z.cpu.pc<e+xs.length)) : bankStep (isolate e xs) ω z=z := by
  by_cases lo : z.cpu.pc<e
  · have code : (isolate e xs)[z.cpu.pc]?=some (.core .halt) := by
      rw [isolate,List.getElem?_append_left (by simpa using lo)];simp [lo,List.getElem?_replicate]
    simp [bankStep,step,code,List.getElem?_map,BankInstr.coreOpcode]
  · have code : (isolate e xs)[z.cpu.pc]?=none := List.getElem?_eq_none (by simp [isolate];omega)
    simp [bankStep,code]
private def low {w} (b : ℕ) (d : BankConfig w) : BankConfig w := {d with cpu:={d.cpu with mem:=fun i=>d.cpu.mem (b+i)}}
private theorem lowView {w} (b : ℕ) (d : BankConfig w) : BankRegView b (low b d) d := ⟨rfl,fun _=>rfl,rfl,rfl,rfl,rfl⟩
/-- Use a direct macro specification proved at its original register numbers on
the actual register-offset program. Trim the isolated trace after its first
arrival at its full final state, so that every earlier instruction is linked. -/
private theorem relocate {w} (rel : BankRegLinkSpec) (H : BankProgram) (ω : ℕ→BitVec w) (b e : ℕ) (xs : BankProgram)
    (d : BankConfig w) (t : ℕ) (link : Linked H e (xs.map (BankInstr.offsetRegs b))) (direct : ∀ i∈xs,i.direct) :
    let L:=isolate e xs;let c:=low b d;let dest:=bankRun L ω c t
    ∃ n≤t,bankRun L ω c n=dest ∧ ∀ j≤n,BankRegView b (bankRun L ω c j) (bankRun H ω d j) ∧
      ∀ a<b,(bankRun H ω d j).cpu.mem a=d.cpu.mem a := by
  intro L c dest;classical
  have existsN : ∃ n,bankRun L ω c n=dest := ⟨t,rfl⟩
  let n:=Nat.find existsN
  have nt:n≤t := Nat.find_min' existsN rfl
  have endN:bankRun L ω c n=dest := Nat.find_spec existsN
  refine ⟨n,nt,endN,rel L H b w ω c d n (lowView _ _) ?_⟩
  intro j hj;let z:=bankRun L ω c j
  have inside : e≤z.cpu.pc ∧ z.cpu.pc<e+xs.length := by
    by_contra out
    have frozen : bankStep L ω z=z := outside e xs z out
    have eq : bankRun L ω c n=z := by
      rw [show n=j+(n-j) by omega,runAdd];exact bankFixed L ω z frozen _
    exact Nat.find_min existsN hj (eq.symm.trans endN)
  let i:=z.cpu.pc-e
  have ix:i<xs.length := by dsimp [i];omega
  have pc:z.cpu.pc=e+i := by dsimp [i];omega
  have code : L[z.cpu.pc]?=xs[i]? := pc ▸ isoLink e xs i ix
  have actual : H[z.cpu.pc]?=(xs[i]?).map (BankInstr.offsetRegs b) := by
    rw [pc,link i (by simpa using ix),List.getElem?_map]
  change (∀ op∈L[z.cpu.pc]?,op.direct) ∧ H[z.cpu.pc]?=(L[z.cpu.pc]?).map _
  rw [code];refine ⟨?_,actual⟩
  intro op mem;apply direct op;exact List.mem_of_getElem? (by simpa using mem)
private def clockHeader {w} (d : BankConfig w) (s : ReplayController) := PhaseClockHeader (low Reg.clockBase d) s
private theorem sweepBody {w} (spec : RetirementBankSpec) (rel : BankRegLinkSpec) (L : BankProgram) (ω : ℕ→BitVec w)
    (u : BankConfig w) (bank e leave m q r : ℕ) (pc : u.cpu.pc=e)
    (link : Linked L e ((retirementBankCode bank e).map (BankInstr.offsetRegs Reg.retireBase)++[jump leave]))
    (wide : 0<w) (fit : m+1<2^(w-1)) (quota : u.cpu.mem (Reg.retireBase+2)=BitVec.ofNat w (sweepQuota m q))
    (zero : u.cpu.mem (Reg.retireBase+3)=0) (one : u.cpu.mem (Reg.retireBase+4)=1) (cnt : (bankKeys u bank).card=m-sweptSlots m q r) :
    let work:=sweptSlots m q (r+1)-sweptSlots m q r
    ∃ d n,n≤6*work+7 ∧ Travel L ω u d n 0 ∧ d.cpu.pc=leave ∧ (bankKeys d bank).card=m-sweptSlots m q (r+1) ∧
      d.cells.support.card+work=u.cells.support.card ∧ (∀ b≠bank,∀ a,d.cells (b,a)=u.cells (b,a)) ∧
      ∀ a,a≠Reg.retireBase → a≠Reg.retireBase+1 → d.cpu.mem a=u.cpu.mem a := by
  intro work;let xs:=retirementBankCode bank e;let iso:=isolate e xs;let c:=low Reg.retireBase u
  have base : ∀j<8,iso[e+j]?=xs[j]? := isoLink e xs
  obtain ⟨t,_,ht,p,k,sp,other,frame,inp,out,coin,pfx⟩:=spec iso bank e base w ω c m q r wide fit pc quota zero one cnt
  obtain ⟨n,nt,exactN,ref⟩:=relocate rel L ω Reg.retireBase e xs u t (prefixLink link) (by intro op h;simp [xs,retirementBankCode] at h;rcases h with h|h|h|h|h|h|h|h <;> subst op <;> trivial)
  let d:=bankRun L ω u n
  have endV : BankRegView Reg.retireBase (bankRun iso ω c t) d := by rw [←exactN];exact (ref n le_rfl).1
  have dp : d.cpu.pc=e+8 := endV.pc.trans p
  have cmd:=suffixLink link 0 (by simp)
  have jt:=jumpTrip L ω d _ leave dp (by exact cmd)
  have tr : Travel L ω u d n 0 := by
    refine ⟨rfl,endV.input.trans inp,endV.output.trans out,endV.coins.trans coin,?_⟩
    intro j hj;rw [(ref j hj).1.cells];exact pfx j (by omega)
  refine ⟨_,n+1,by omega,tr.then jt,rfl,?_,?_,?_,?_⟩
  · change (bankKeys d bank).card=_;unfold bankKeys;rw [endV.cells];exact k
  · change d.cells.support.card+work=_;rw [endV.cells];exact sp
  · intro b hb a;change d.cells (b,a)=_;rw [endV.cells];exact other b hb a
  · intro a h0 h1;change d.cpu.mem a=_;by_cases before : a<Reg.retireBase
    · exact (ref n le_rfl).2 a before
    · let i:=a-Reg.retireBase
      have hi:2 ≤ i := by dsimp [i];omega
      have ai:Reg.retireBase+i=a := by dsimp [i];omega
      rw [←ai,endV.regs i,frame i hi];rfl
private theorem sweepActual {w} (spec : RetirementBankSpec) (rel : BankRegLinkSpec) (L : BankProgram) (ω : ℕ→BitVec w)
    (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (link : ∀ l,Linked L (loc l) (block R cap slice loc l))
    (u : BankConfig w) (b : Fin 3) (m q r : ℕ) (pc : u.cpu.pc=loc .sweep)
    (rf : 2<2^(w-1)) (fit : m+1<2^(w-1)) (retired : u.cpu.mem Reg.retired=BitVec.ofNat w b.val)
    (quota : u.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m q)) (zero : u.cpu.mem Reg.zero=0) (one : u.cpu.mem Reg.one=1)
    (rz : u.cpu.mem (Reg.retireBase+3)=0) (ro : u.cpu.mem (Reg.retireBase+4)=1) (cnt : (bankKeys u b.val).card=m-sweptSlots m q r) :
    let work:=sweptSlots m q (r+1)-sweptSlots m q r
    ∃ d n,n≤6*work+13 ∧ Travel L ω u d n 0 ∧ d.cpu.pc=loc .clock ∧ (bankKeys d b.val).card=m-sweptSlots m q (r+1) ∧
      d.cells.support.card+work=u.cells.support.card ∧ (∀ j≠b.val,∀ a,d.cells (j,a)=u.cells (j,a)) ∧
      ∀ a,a∉([24,48,49,50]:List ℕ) → d.cpu.mem a=u.cpu.mem a := by
  intro work
  let first : BankProgram := [copy (Reg.retireBase+2) Reg.sweepQuota]
  have lk : Linked L (loc .sweep) (first++choose Reg.retired loc Label.sweepImage) := link .sweep
  obtain ⟨d1,t1,p1,i1⟩:=straightTrip L ω first _ u pc (prefixLink lk) (by decide)
  have rd1 (a : ℕ) : d1.cpu.mem a=(if a=Reg.retireBase+2 then u.cpu.mem Reg.sweepQuota else u.cpu.mem a) := by
    change (vi d1).mem a=_;rw [i1];by_cases eq:a=Reg.retireBase+2 <;> simp [first,LaunchImage.execute,LaunchImage.execLine,LaunchImage.Image.write,vi,LaunchImage.view,copy,eq,zero]
  obtain ⟨d2,b2,z2,h2,t2,p2,i2⟩:=chooseTrip L ω d1 _ Reg.retired loc Label.sweepImage b p1 (suffixLink lk) rf ((rd1 _).trans (by simpa [Reg.retired,Reg.retireBase] using retired)) ((rd1 _).trans (by simpa [Reg.one,Reg.retireBase] using one))
  have c2 : d2.cells=u.cells := by exact (congrArg LaunchImage.Image.cells i2).trans (congrArg LaunchImage.Image.cells i1)
  have rd2 (a : ℕ) (ne:a≠Reg.tmp) : d2.cpu.mem a=(if a=Reg.retireBase+2 then u.cpu.mem Reg.sweepQuota else u.cpu.mem a) := by
    change (vi d2).mem a=_;rw [i2];simpa [LaunchImage.Image.write,ne,vi,LaunchImage.view] using rd1 a
  obtain ⟨d3,b3,h3,t3,p3,k3,sp3,ot3,fr3⟩:=sweepBody spec rel L ω d2 b.val _ (loc .clock) m q r p2 (link (.sweepImage b)) (by cases w <;> simp_all) fit ((rd2 _ (by decide)).trans (by simpa using quota)) ((rd2 _ (by decide)).trans (by simpa [Reg.retireBase] using rz)) ((rd2 _ (by decide)).trans (by simpa [Reg.retireBase] using ro)) (by unfold bankKeys;rw [c2];exact cnt)
  refine ⟨_,_,by change 1+b2+b3≤_;omega,(t1.then t2).then t3,p3,k3,by rwa [c2] at sp3,fun j hj a => (ot3 j hj a).trans (congrArg (fun c=>c (j,a)) c2),?_⟩
  intro a ha;simp at ha;rw [fr3 a (by exact ha.2.1) (by exact ha.2.2.1),rd2 a ha.1,if_neg ha.2.2.2]
private def clockDst : BankInstr → Option ℕ
  | .core (.add r ..) | .core (.sub r ..) | .core (.udiv r ..) => some r
  | _ => none
private theorem isoClockFrame {w} (ω : ℕ→BitVec w) (e normal rotate : ℕ) (u : BankConfig w) (r : ℕ)
    (nr : r∉([0,1,7,8,9,10,11,12,15]:List ℕ)) (n : ℕ) :
    (bankRun (isolate e (phaseClockCode e normal rotate)) ω u n).cpu.mem r=u.cpu.mem r := by
  let xs:=phaseClockCode e normal rotate;let L:=isolate e xs
  have stepFrame (z : BankConfig w) : (bankStep L ω z).cpu.mem r=z.cpu.mem r := by
    by_cases inside : e≤z.cpu.pc ∧ z.cpu.pc<e+xs.length
    · let i:=z.cpu.pc-e
      have ix:i<20 := by change e≤z.cpu.pc ∧ z.cpu.pc<e+20 at inside;dsimp [i];omega
      have same:z.cpu.pc=e+i := by dsimp [i];omega
      have op : L[z.cpu.pc]?=xs[i]? := same ▸ isoLink e xs i ix
      simp at nr
      interval_cases i <;> simp [xs,phaseClockCode] at op <;>
        simp [bankStep,step,op,List.getElem?_map,BankInstr.coreOpcode,Config.assign,nr] <;> split <;> rfl
    · rw [outside e xs z inside]
  change (bankRun L ω u n).cpu.mem r=_
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd];exact (stepFrame _).trans ih
private theorem clockActual {w} (spec : PhaseClockSpec) (rel : BankRegLinkSpec) (L : BankProgram) (ω : ℕ→BitVec w)
    (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (link : ∀ l,Linked L (loc l) (block R cap slice loc l))
    (u : BankConfig w) (s : ReplayController) (k : ℕ) (o : Op) (pc : u.cpu.pc=loc .clock) (header : clockHeader u s)
    (min : u.cpu.mem (Reg.clockBase+2)=BitVec.ofNat w (2^k)) (len : u.cpu.mem (Reg.clockBase+3)=BitVec.ofNat w (TextScan.nextLength s.textLength o))
    (one : u.cpu.mem (Reg.clockBase+4)=1) (zero : u.cpu.mem (Reg.clockBase+5)=0) (capacity : u.cpu.mem (Reg.clockBase+6)=BitVec.ofNat w cap)
    (seven : u.cpu.mem (Reg.clockBase+13)=BitVec.ofNat w 7) (eight : u.cpu.mem (Reg.clockBase+14)=BitVec.ofNat w 8)
    (age : 2*(s.age+1)+8<2^(w-1)) (size : s.baseSize+8<2^(w-1)) (nextSize : max (TextScan.nextLength s.textLength o) (2^k)+8<2^(w-1)) :
    ∃ d n,n≤20 ∧ Travel L ω u d n 0 ∧ d.cpu.pc=(if s.switches then loc .rotate else loc .waitInput) ∧
      clockHeader d (s.advance k cap o) ∧ d.cpu.mem (Reg.clockBase+8)=BitVec.ofNat w (s.quota cap) ∧
      (∀ a,a∉([32,33,39,40,41,42,43,44,47]:List ℕ) → d.cpu.mem a=u.cpu.mem a) ∧ ∀ j≤n,(bankRun L ω u j).cells=u.cells := by
  let e:=loc .clock;let xs:=phaseClockCode e (loc .waitInput) (loc .rotate);let iso:=isolate e xs;let c:=low Reg.clockBase u
  obtain ⟨t,_,ht,p,hd,quota,_,trace⟩:=spec iso e (loc .waitInput) (loc .rotate) (isoLink e xs) w ω c s k cap o pc header min len one zero capacity seven eight age size nextSize
  have dir : ∀op∈xs,op.direct := by
    intro op h;simp [xs,phaseClockCode] at h;rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst op <;> trivial
  obtain ⟨n,nt,exactN,ref⟩:=relocate rel L ω Reg.clockBase e xs u t (link .clock) dir
  let d:=bankRun L ω u n
  have v:BankRegView Reg.clockBase (bankRun iso ω c t) d := by rw [←exactN];exact (ref n le_rfl).1
  obtain ⟨_,i,o',k'⟩:=trace t le_rfl
  have cells (j : ℕ) (hj : j≤n) : (bankRun L ω u j).cells=u.cells := ((ref j hj).1.cells).trans (trace j (by omega)).1
  refine ⟨d,n,by omega,⟨rfl,v.input.trans i,v.output.trans o',v.coins.trans k',fun j hj => by rw [cells j hj];omega⟩,v.pc.trans p,?_,(v.regs 8).trans quota,?_,cells⟩
  · unfold clockHeader PhaseClockHeader;change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hd
    refine ⟨(v.regs 0).trans hd.1,(v.regs 1).trans hd.2.1,(v.regs 9).trans hd.2.2.1,(v.regs 10).trans hd.2.2.2.1,(v.regs 11).trans hd.2.2.2.2.1,(v.regs 15).trans hd.2.2.2.2.2⟩
  · intro a ha;by_cases before : a<Reg.clockBase
    · exact (ref n le_rfl).2 a before
    · let i:=a-Reg.clockBase
      have ix:Reg.clockBase+i=a := by dsimp [i];omega
      have nr:i∉([0,1,7,8,9,10,11,12,15]:List ℕ) := by simp at ha ⊢;dsimp [i,Reg.clockBase] at *;omega
      rw [←ix,v.regs i,isoClockFrame ω e (loc .waitInput) (loc .rotate) c i nr];rfl

theorem solution (linked : LinkedProgramSpec) (rel : BankRegLinkSpec) (retire : RetirementBankSpec) (clk : PhaseClockSpec)
    (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w) (s : ReplayController) (k : ℕ) (o : Op)
    (m q r : ℕ) (pc : u.cpu.pc=address R cap slice .sweep) (header : NativeClockHeader u s)
    (sp : u.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m q)) (zero : u.cpu.mem Reg.zero=0) (one : u.cpu.mem Reg.one=1)
    (rz : u.cpu.mem (Reg.retireBase+3)=0) (ro : u.cpu.mem (Reg.retireBase+4)=1) (cnt : (bankKeys u s.roles.retired.val).card=m-sweptSlots m q r)
    (min : u.cpu.mem Reg.minimum=BitVec.ofNat w (2^k)) (len : u.cpu.mem Reg.newLength=BitVec.ofNat w (TextScan.nextLength s.textLength o))
    (co : u.cpu.mem (Reg.clockBase+4)=1) (cz : u.cpu.mem (Reg.clockBase+5)=0) (capacity : u.cpu.mem (Reg.clockBase+6)=BitVec.ofNat w cap)
    (seven : u.cpu.mem (Reg.clockBase+13)=BitVec.ofNat w 7) (eight : u.cpu.mem (Reg.clockBase+14)=BitVec.ofNat w 8)
    (mf : m+1<2^(w-1)) (age : 2*(s.age+1)+8<2^(w-1)) (size : s.baseSize+8<2^(w-1)) (nextSize : max (TextScan.nextLength s.textLength o) (2^k)+8<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice;let work:=sweptSlots m q (r+1)-sweptSlots m q r
    ∃ t≤6*work+33,let d:=bankRun L ω u t
      d.cpu.pc=(if s.switches then loc .rotate else loc .waitInput) ∧ NativeClockHeader d (s.advance k cap o) ∧
      d.cpu.mem (Reg.clockBase+8)=BitVec.ofNat w (s.quota cap) ∧ (bankKeys d s.roles.retired.val).card=m-sweptSlots m q (r+1) ∧
      d.cells.support.card+work=u.cells.support.card ∧ (∀ b≠s.roles.retired.val,∀ a,d.cells (b,a)=u.cells (b,a)) ∧
      (∀ a,a∉([24,32,33,39,40,41,42,43,44,47,48,49,50]:List ℕ) → d.cpu.mem a=u.cpu.mem a) ∧
      d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧ ∀ j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card := by
  intro L loc work
  have link: ∀ l,Linked L (loc l) (block R cap slice loc l) := (linked R cap slice).2
  obtain ⟨d1,b1,h1,t1,p1,k1,sp1,ot1,fr1⟩:=sweepActual retire rel L ω R cap slice loc link u s.roles.retired m q r pc (by omega) mf header.2.2.2.2.1 sp zero one rz ro cnt
  have h2: clockHeader d1 s := by
    obtain ⟨a,b,c,d,e,f⟩:=header
    exact ⟨(fr1 _ (by decide)).trans a,(fr1 _ (by decide)).trans b,(fr1 _ (by decide)).trans c,(fr1 _ (by decide)).trans d,(fr1 _ (by decide)).trans e,(fr1 _ (by decide)).trans f⟩
  obtain ⟨d2,b2,hb,t2,p2,header2,quota2,fr2,cl2⟩:=clockActual clk rel L ω R cap slice loc link d1 s k o p1 h2 ((fr1 _ (by decide)).trans min) ((fr1 _ (by decide)).trans len) ((fr1 _ (by decide)).trans co) ((fr1 _ (by decide)).trans cz) ((fr1 _ (by decide)).trans capacity) ((fr1 _ (by decide)).trans seven) ((fr1 _ (by decide)).trans eight) age size nextSize
  have t:=t1.then t2
  have c2:=cl2 b2 le_rfl;rw [t2.reached] at c2
  refine ⟨b1+b2,by omega,?_⟩;dsimp only;rw [t.reached]
  refine ⟨p2,header2,quota2,?_,by rw [c2];exact sp1,fun b hb a=> by rw [c2];exact ot1 b hb a,?_,t.input,t.output,t.coins,fun j hj => t.space j hj⟩
  · unfold bankKeys;rw [c2];exact k1
  · intro a ha;simp at ha;exact (fr2 a (by simp;tauto)).trans (fr1 a (by simp;tauto))
