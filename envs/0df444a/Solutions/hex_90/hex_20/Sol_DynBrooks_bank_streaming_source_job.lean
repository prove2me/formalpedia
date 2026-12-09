-- Prove2me | solution 1 for DynBrooks.bank_streaming_source_job
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:41:56.65658+00:00
-- url     : https://prove2.me/submissions/746dfc9e-cb91-4135-b306-5ab4c8eaab6a

import Definitions.hex_e0.hex_dc.Def_DynBrooks_StreamingSourceJob

open DynApproxIdx.Main DynBrooks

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

private theorem divAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.udiv i j k))) (v : BitVec w)
    (hv : BitVec.udiv (c.cpu.mem j) (c.cpu.mem k)=v) : bankStep L ω c = put c (ep+1) i v := by
  change c.cpu.mem j / c.cpu.mem k = v at hv
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]

private theorem branchAt {w i ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.bltz i label))) (v : Bool)
    (hv : (c.cpu.mem i).msb=v) : bankStep L ω c = go c (if v then label else ep+1) := by
  cases v <;> simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go,hv]

private theorem jumpAt {w ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.jmp label))) : bankStep L ω c = go c label := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go]

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b < 2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a < b) := by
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
    by_cases h : a < b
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


private def readWord {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (xs : List ℕ) : BankConfig w :=
  {c with cpu := {c.cpu.assign i v with pc := loc, input := xs}}

@[simp] private theorem readWordReg {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (xs : List ℕ) (a : ℕ) :
    (readWord c loc i v xs).cpu.mem a = if a=i then v else c.cpu.mem a := by
  by_cases h : a=i <;> simp [h,readWord,Config.assign,Function.update]

private theorem readAt {w i ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.read i))) (x : ℕ) (xs : List ℕ) (hi : c.cpu.input=x::xs) :
    bankStep L ω c = readWord c (ep+1) i (BitVec.ofNat w x) xs := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,readWord,Config.assign,hi]

private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl

private theorem appDirect {X Y : BankProgram} (hx : X.direct) (hy : Y.direct) : (X++Y).direct := by
  intro i j
  obtain ⟨hl,hs⟩:=hx i j
  obtain ⟨hl',hs'⟩:=hy i j
  simp [hl,hs,hl',hs']

private theorem coded (h : SourceCoroutineSpec) (θ : JobLayout) (R : Program) : (θ.code R).direct := by
  refine appDirect (appDirect ?_ (h _ _).1) (h _ _).1
  intro i j
  simp [JobLayout.pre,replayPayload]

private theorem preAt {θ : JobLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]?)
    (i : ℕ) (hi : i < 16) : L[θ.entry+i]?=(θ.pre R.length)[i]? := by
  have hlen : (θ.pre R.length).length=16 := rfl
  have h := link i (by simp only [JobLayout.code,List.length_append,hlen]; omega)
  rw [h,JobLayout.code,List.getElem?_append_left (by simp only [List.length_append,hlen]; omega)]
  exact List.getElem?_append_left (by omega)

private theorem imageAt {θ : JobLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]?)
    (ready : Bool) (i : ℕ) (hi : i < ((θ.image R.length ready).code R).length) :
    L[(θ.image R.length ready).entry+i]?=((θ.image R.length ready).code R)[i]? := by
  let n:=R.length+1+16*R.length
  have hpre : (θ.pre R.length).length=16 := rfl
  have hs (b : Bool) : ((θ.image R.length b).code R).length=n := by simp [CoroutineLayout.code,n]
  rw [hs] at hi
  cases ready with
  | false =>
    have he : (θ.image R.length false).entry+i=θ.entry+(16+i) := by simp [JobLayout.image]; omega
    rw [he,link _ (by simp only [JobLayout.code,List.length_append,hpre,hs]; omega),JobLayout.code]
    rw [List.getElem?_append_left (by simp only [List.length_append,hpre,hs]; omega)]
    rw [List.getElem?_append_right (by rw [hpre]; omega)]
    simp [hpre]
  | true =>
    have he : (θ.image R.length true).entry+i=θ.entry+(16+n+i) := by simp [JobLayout.image,n]; omega
    rw [he,link _ (by simp only [JobLayout.code,List.length_append,hpre,hs]; omega),JobLayout.code]
    rw [List.getElem?_append_right (by simp only [List.length_append,hpre,hs]; omega)]
    simp [List.length_append,hpre,hs]

private def ControllerReg (i : ℕ) := 2 ≤ i ∧ (i < 16 ∨ 22 ≤ i)

private structure Prepared {w : ℕ} (θ : JobLayout) (R : Program) (L : BankProgram) (ω : ℕ → BitVec w)
    (c : BankConfig w) (s : Config w) (t : ℕ) (h : List ℕ) : Prop where
  target : (bankRun L ω c t).cpu.pc=(θ.image R.length (!s.input.isEmpty)).entry
  words : JobInput (bankRun L ω c t) s h
  nonempty : h=[] → s.input=[]
  headWord : ∀ x xs, s.input=x::xs → (bankRun L ω c t).cpu.mem 1=BitVec.ofNat w x
  shortRaw : (bankRun L ω c t).cpu.input.length ≤ c.cpu.input.length
  regs : ∀ i, ControllerReg i → (bankRun L ω c t).cpu.mem i=c.cpu.mem i
  quiet : ∀ a ≤ t, let d:=bankRun L ω c a; d.cells=c.cells ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos


set_option linter.unusedSimpArgs false in
private theorem prepare {θ : JobLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]?)
    {w : ℕ} (ω : ℕ → BitVec w) (c : BankConfig w) (s : Config w) (h : List ℕ)
    (hp : c.cpu.pc=θ.entry) (h4 : c.cpu.mem 4=1) (h5 : c.cpu.mem 5=0)
    (hwidth : 5 < 2^(w-1)) (hraw : c.cpu.input.length+1 < 2^(w-1)) (input : JobInput c s h) :
    ∃ t ≤ 12, ∃ d, Prepared θ R L ω c s t d := by
  obtain ⟨hl,hh,hr,hslots,hs⟩:=input
  have bound : 1 < 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-1 ≤ w by omega)
    omega
  have r0 : bankRun L ω c 0=c := rfl
  cases h with
  | cons x ys =>
    have hx : c.cpu.mem 16 = BitVec.ofNat w x := by simpa using hslots 0 (by simp)
    simp only [List.length_cons] at hl hh
    have plen : s.input=x::(ys++c.cpu.input) := hs
    let c1:=put c (θ.entry+1) 19 (BitVec.ofNat w (ys.length))
    have r1 : bankRun L ω c 1=c1 := next r0 (subAt (ep:=θ.entry+0) hp (preAt link 0 (by decide)) (BitVec.ofNat w (ys.length)) (by rw [hh,h4]; simpa using BitVec.ofNat_sub_ofNat_of_le (ys.length+1) 1 bound (by omega)))
    let c2:=go c1 (θ.entry+2)
    have r2 : bankRun L ω c 2=c2 := next r1 (branchAt (ep:=θ.entry+1) rfl (preAt link 1 (by decide)) false (by rw [(show c1.cpu.mem 19=BitVec.ofNat w (ys.length) by simp [c1])]; rw [show BitVec.ofNat w ys.length=BitVec.ofNat w (ys.length+1)-1 by simpa using (BitVec.ofNat_sub_ofNat_of_le (ys.length+1) 1 bound (by omega)).symm]; exact (smallDiff (w:=w) (ys.length+1) 1 (by omega) (by omega)).trans (by simp)))
    let c3:=put c2 (θ.entry+3) 1 (BitVec.ofNat w (x))
    have r3 : bankRun L ω c 3=c3 := next r2 (addAt (ep:=θ.entry+2) rfl (preAt link 2 (by decide)) (BitVec.ofNat w (x)) (by rw [(show c2.cpu.mem 16=BitVec.ofNat w (x) by simp [c2,c1,hx]),(show c2.cpu.mem 5=0 by simp [c2,c1,h5])]; simp))
    let c4:=go c3 (θ.image R.length true).entry
    have r4 : bankRun L ω c 4=c4 := next r3 (jumpAt (ep:=θ.entry+3) rfl (preAt link 3 (by decide)) )
    refine ⟨4,by decide,(x::ys),?_⟩
    constructor
    · rw [r4]; simp [plen,c4,go]
    · rw [r4]
      refine ⟨?_,?_,?_,?_,?_⟩
      · exact hl
      · simp [c4,c3,c2,c1,hh]
      · simp [c4,c3,c2,c1,put,readWord,go,Config.assign,Function.update,hr]
      · intro j hj
        have h19t : 16+j ≠ 19 := by simp only [List.length_cons] at hj; omega
        simp [c4,c3,c2,c1,h19t,show 16+j ≠ 1 by omega,hslots j hj]
      · simp [c4,c3,c2,c1,go,put,readWord,Config.assign,plen]
    · simp
    · intro y ys2 hy
      rw [plen] at hy
      have hxy := (List.cons.inj hy).1
      rw [r4]; simp [c4,c3,c2,c1,hxy]
    · rw [r4]; simp [c4,c3,c2,c1,go,put,readWord,Config.assign]
    · intro i hreg
      obtain ⟨hi,hj⟩:=hreg
      have h1t : i ≠ 1 := by omega
      have h16t : i ≠ 16 := by omega
      have h19t : i ≠ 19 := by omega
      have h20t : i ≠ 20 := by omega
      have h21t : i ≠ 21 := by omega
      rw [r4]; simp [c4,c3,c2,c1,h1t,h16t,h19t,h20t,h21t]
    · intro j hj
      interval_cases j
      · exact ⟨rfl,rfl,rfl⟩
      · rw [r1]; exact ⟨rfl,rfl,rfl⟩
      · rw [r2]; exact ⟨rfl,rfl,rfl⟩
      · rw [r3]; exact ⟨rfl,rfl,rfl⟩
      · rw [r4]; exact ⟨rfl,rfl,rfl⟩
  | nil =>
    simp only [List.length_nil] at hh
    cases rawin : c.cpu.input with
    | nil =>
      have plen : s.input=[] := by simpa [rawin] using hs
      simp only [rawin,List.length_nil] at hraw hr
      let c1:=put c (θ.entry+1) 19 ((BitVec.ofNat w (0)-1))
      have r1 : bankRun L ω c 1=c1 := next r0 (subAt (ep:=θ.entry+0) hp (preAt link 0 (by decide)) ((BitVec.ofNat w (0)-1)) (by rw [hh,h4]))
      let c2:=go c1 (θ.entry+4)
      have r2 : bankRun L ω c 2=c2 := next r1 (branchAt (ep:=θ.entry+1) rfl (preAt link 1 (by decide)) true (by rw [(show c1.cpu.mem 19=(BitVec.ofNat w (0)-1) by simp [c1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
      let c3:=put c2 (θ.entry+5) 19 ((BitVec.ofNat w (0)-1))
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=θ.entry+4) rfl (preAt link 4 (by decide)) ((BitVec.ofNat w (0)-1)) (by rw [(show c2.cpu.mem 20=BitVec.ofNat w (0) by simp [c2,c1,hr]),(show c2.cpu.mem 4=1 by simp [c2,c1,h4])]))
      let c4:=go c3 (θ.image R.length false).entry
      have r4 : bankRun L ω c 4=c4 := next r3 (branchAt (ep:=θ.entry+5) rfl (preAt link 5 (by decide)) true (by rw [(show c3.cpu.mem 19=(BitVec.ofNat w (0)-1) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
      refine ⟨4,by decide,[],?_⟩
      constructor
      · rw [r4]; simp [plen,c4,go]
      · rw [r4]
        refine ⟨?_,?_,?_,?_,?_⟩
        · simp
        · simp [c4,c3,c2,c1,hh]
        · simp [c4,c3,c2,c1,put,readWord,go,Config.assign,Function.update,hr,rawin]
        · intro j hj
          simp at hj
        · simp [c4,c3,c2,c1,go,put,readWord,Config.assign,plen,rawin]
      · intro _; exact plen
      · intro y ys2 hy
        rw [plen] at hy
        contradiction
      · rw [r4]; simp [c4,c3,c2,c1,go,put,readWord,Config.assign,rawin]
      · intro i hreg
        obtain ⟨hi,hj⟩:=hreg
        have h1t : i ≠ 1 := by omega
        have h16t : i ≠ 16 := by omega
        have h19t : i ≠ 19 := by omega
        have h20t : i ≠ 20 := by omega
        have h21t : i ≠ 21 := by omega
        rw [r4]; simp [c4,c3,c2,c1,h1t,h16t,h19t,h20t,h21t]
      · intro j hj
        interval_cases j
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl⟩
    | cons x xs =>
      have plen : s.input=x::xs := by simpa [rawin] using hs
      simp only [rawin,List.length_cons] at hraw hr
      let c1:=put c (θ.entry+1) 19 ((BitVec.ofNat w (0)-1))
      have r1 : bankRun L ω c 1=c1 := next r0 (subAt (ep:=θ.entry+0) hp (preAt link 0 (by decide)) ((BitVec.ofNat w (0)-1)) (by rw [hh,h4]))
      let c2:=go c1 (θ.entry+4)
      have r2 : bankRun L ω c 2=c2 := next r1 (branchAt (ep:=θ.entry+1) rfl (preAt link 1 (by decide)) true (by rw [(show c1.cpu.mem 19=(BitVec.ofNat w (0)-1) by simp [c1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
      let c3:=put c2 (θ.entry+5) 19 (BitVec.ofNat w (xs.length))
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=θ.entry+4) rfl (preAt link 4 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [(show c2.cpu.mem 20=BitVec.ofNat w (xs.length+1) by simp [c2,c1,hr]),(show c2.cpu.mem 4=1 by simp [c2,c1,h4])]; simpa using BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 bound (by omega)))
      let c4:=go c3 (θ.entry+6)
      have r4 : bankRun L ω c 4=c4 := next r3 (branchAt (ep:=θ.entry+5) rfl (preAt link 5 (by decide)) false (by rw [(show c3.cpu.mem 19=BitVec.ofNat w (xs.length) by simp [c3,c2,c1])]; rw [show BitVec.ofNat w xs.length=BitVec.ofNat w (xs.length+1)-1 by simpa using (BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 bound (by omega)).symm]; exact (smallDiff (w:=w) (xs.length+1) 1 (by omega) (by omega)).trans (by simp)))
      let c5:=readWord c4 (θ.entry+7) 1 (BitVec.ofNat w (x)) xs
      have r5 : bankRun L ω c 5=c5 := next r4 (readAt (ep:=θ.entry+6) rfl (preAt link 6 (by decide)) x xs (by simp [c4,c3,c2,c1,readWord,put,go,Config.assign,rawin]))
      let c6:=put c5 (θ.entry+8) 20 (BitVec.ofNat w (xs.length))
      have r6 : bankRun L ω c 6=c6 := next r5 (addAt (ep:=θ.entry+7) rfl (preAt link 7 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [(show c5.cpu.mem 19=BitVec.ofNat w (xs.length) by simp [c5,c4,c3,c2,c1]),(show c5.cpu.mem 5=0 by simp [c5,c4,c3,c2,c1,h5])]; simp))
      let c7:=go c6 (θ.entry+9)
      have r7 : bankRun L ω c 7=c7 := next r6 (jumpAt (ep:=θ.entry+8) rfl (preAt link 8 (by decide)) )
      let c8:=put c7 (θ.entry+10) 16 (BitVec.ofNat w (x))
      have r8 : bankRun L ω c 8=c8 := next r7 (addAt (ep:=θ.entry+9) rfl (preAt link 9 (by decide)) (BitVec.ofNat w (x)) (by rw [(show c7.cpu.mem 1=BitVec.ofNat w (x) by simp [c7,c6,c5,c4,c3,c2,c1]),(show c7.cpu.mem 5=0 by simp [c7,c6,c5,c4,c3,c2,c1,h5])]; simp))
      let c9:=put c8 (θ.entry+11) 21 (1)
      have r9 : bankRun L ω c 9=c9 := next r8 (addAt (ep:=θ.entry+10) rfl (preAt link 10 (by decide)) (1) (by rw [(show c8.cpu.mem 4=1 by simp [c8,c7,c6,c5,c4,c3,c2,c1,h4]),(show c8.cpu.mem 5=0 by simp [c8,c7,c6,c5,c4,c3,c2,c1,h5])]; simp))
      let c10:=go c9 (θ.image R.length true).entry
      have r10 : bankRun L ω c 10=c10 := next r9 (jumpAt (ep:=θ.entry+11) rfl (preAt link 11 (by decide)) )
      refine ⟨10,by decide,[x],?_⟩
      constructor
      · rw [r10]; simp [plen,c10,go]
      · rw [r10]
        refine ⟨?_,?_,?_,?_,?_⟩
        · simp
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hh]
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,readWord,go,Config.assign,Function.update,hr,rawin]
        · intro j hj
          have hj0 : j=0 := by simpa using hj
          subst j
          simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1]
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,go,put,readWord,Config.assign,plen,rawin]
      · simp
      · intro y ys2 hy
        rw [plen] at hy
        have hxy := (List.cons.inj hy).1
        rw [r10]; simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hxy]
      · rw [r10]; simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,go,put,readWord,Config.assign,rawin]
      · intro i hreg
        obtain ⟨hi,hj⟩:=hreg
        have h1t : i ≠ 1 := by omega
        have h16t : i ≠ 16 := by omega
        have h19t : i ≠ 19 := by omega
        have h20t : i ≠ 20 := by omega
        have h21t : i ≠ 21 := by omega
        rw [r10]; simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h1t,h16t,h19t,h20t,h21t]
      · intro j hj
        interval_cases j
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl⟩
        · rw [r5]; exact ⟨rfl,rfl,rfl⟩
        · rw [r6]; exact ⟨rfl,rfl,rfl⟩
        · rw [r7]; exact ⟨rfl,rfl,rfl⟩
        · rw [r8]; exact ⟨rfl,rfl,rfl⟩
        · rw [r9]; exact ⟨rfl,rfl,rfl⟩
        · rw [r10]; exact ⟨rfl,rfl,rfl⟩

private def consumes (q : VirtualStep) (xs : List ℕ) : Bool := q.isInput && !xs.isEmpty

private theorem returnAt (θ : JobLayout) (n : ℕ) (xs : List ℕ) (o : VirtualStep) :
    (θ.image n (!xs.isEmpty)).exit o = if consumes o xs then θ.entry+12 else θ.exit xs o := by
  cases o <;> cases xs <;> rfl

private theorem sourceInput {w : ℕ} (R : Program) (η : ℕ → BitVec w) (s : Config w) :
    (step R η s).input = if consumes (VirtualStep.decode R[s.pc]?) s.input then s.input.drop 1 else s.input := by
  cases hr : R[s.pc]? with
  | none => simp [step,hr,VirtualStep.decode,consumes,VirtualStep.isInput]
  | some op => cases op <;> first | rfl | simp [step,hr,VirtualStep.decode,consumes,VirtualStep.isInput,Config.assign] <;> split <;> simp_all

private structure Finished {w : ℕ} (θ : JobLayout) (R : Program) (L : BankProgram) (ω : ℕ → BitVec w)
    (c : BankConfig w) (s v : Config w) (t : ℕ) (h : List ℕ) : Prop where
  target : (bankRun L ω c t).cpu.pc=θ.exit s.input (VirtualStep.decode R[s.pc]?)
  words : JobInput (bankRun L ω c t) v h
  input : (bankRun L ω c t).cpu.input=c.cpu.input
  regs : ∀ i, (i < 16 ∨ 22 ≤ i) → (bankRun L ω c t).cpu.mem i=c.cpu.mem i
  quiet : ∀ a ≤ t, let d:=bankRun L ω c a; d.cells=c.cells ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos

set_option linter.unusedSimpArgs false in
private theorem finish {θ : JobLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]?)
    {w : ℕ} (ω η : ℕ → BitVec w) (c : BankConfig w) (s : Config w) (h : List ℕ)
    (pos : c.cpu.pc=if consumes (VirtualStep.decode R[s.pc]?) s.input then θ.entry+12 else θ.exit s.input (VirtualStep.decode R[s.pc]?))
    (h4 : c.cpu.mem 4=1) (h5 : c.cpu.mem 5=0) (bound : 1 < 2^w) (invariant : JobInput c s h)
    (held : h=[] → s.input=[]) : ∃ t ≤ 4, ∃ d, Finished θ R L ω c s (step R η s) t d := by
  let o:=VirtualStep.decode R[s.pc]?
  let v:=step R η s
  have vin := sourceInput R η s
  by_cases took : consumes o s.input=true
  · change c.cpu.pc=if consumes o s.input then _ else _ at pos
    rw [if_pos took] at pos
    change v.input=if consumes o s.input then _ else _ at vin
    rw [if_pos took] at vin
    cases h with
    | nil =>
      have hx:=held rfl
      simp [consumes,hx] at took
    | cons word rest =>
      obtain ⟨hl,hh,raw,slots,sim⟩:=invariant
      have hx : s.input=word::(rest++c.cpu.input) := sim
      have out : θ.exit s.input o=θ.consumed := by
        cases hcode : o <;> simp [consumes,VirtualStep.isInput,hcode,hx] at took
        simp [JobLayout.exit,hx]
      have r0 : bankRun L ω c 0=c := rfl
      let c1:=put c (θ.entry+13) 16 (c.cpu.mem 17)
      have r1 : bankRun L ω c 1=c1 := next r0 (addAt pos (preAt link 12 (by decide)) _ (by simp [h5]))
      let c2:=put c1 (θ.entry+14) 17 (c.cpu.mem 18)
      have r2 : bankRun L ω c 2=c2 := next r1 (addAt (ep:=θ.entry+13) rfl (preAt link 13 (by decide)) _ (by simp [c1,h5]))
      let c3:=put c2 (θ.entry+15) 21 (BitVec.ofNat w rest.length)
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=θ.entry+14) rfl (preAt link 14 (by decide)) _ (by
        simp only [c2,c1,readPut,reduceCtorEq,if_false,hh,h4,List.length_cons]
        simpa using BitVec.ofNat_sub_ofNat_of_le (rest.length+1) 1 bound (by omega)))
      let c4:=go c3 θ.consumed
      have r4 : bankRun L ω c 4=c4 := next r3 (jumpAt (ep:=θ.entry+15) rfl (preAt link 15 (by decide)))
      refine ⟨4,le_rfl,rest,?_⟩
      constructor
      · rw [r4]; exact out.symm
      · rw [r4]
        refine ⟨by simp only [List.length_cons] at hl; omega,?_,?_,?_,?_⟩
        · simp [c4,c3,c2,c1]
        · simpa [c4,c3,c2,c1,put,go,Config.assign,Function.update] using raw
        · intro i hi
          simp only [List.length_cons] at hl
          have ii : i=0 ∨ i=1 := by omega
          cases ii with
          | inl he => subst i; simpa [c4,c3,c2,c1] using slots 1 (by simp; omega)
          | inr he => subst i; simpa [c4,c3,c2,c1] using slots 2 (by simp; omega)
        · change v.input = rest++c.cpu.input
          simpa [hx] using vin
      · rw [r4]; rfl
      · intro i hi
        rw [r4]; simp [c4,c3,c2,c1,show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 21 by omega]
      · intro a ha
        interval_cases a
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl⟩
  · change c.cpu.pc=if consumes o s.input then _ else _ at pos
    rw [if_neg took] at pos
    change v.input = if consumes o s.input then _ else _ at vin
    rw [if_neg took] at vin
    refine ⟨0,by decide,h,?_⟩
    obtain ⟨hl,hh,hr,hs,hi⟩:=invariant
    refine ⟨pos,⟨hl,hh,hr,hs,vin.trans hi⟩,rfl,fun _ _ => rfl,?_⟩
    intro a ha
    rw [show a=0 by omega]
    exact ⟨rfl,rfl,rfl⟩

set_option linter.unusedSimpArgs false in
private theorem single (cor : SourceCoroutineSpec) : StreamingJobStepSpec := by
  intro θ R
  refine ⟨coded cor θ R,?_⟩
  intro L link w ω η c s header base hwidth hraw hp h4 h5 marks inmap cells coin
  let v:=step R η s
  let α:=θ.image R.length (!s.input.isEmpty)
  obtain ⟨a,amax,buffer,P⟩:=prepare link ω c s header hp h4 h5 hwidth hraw inmap
  let pre:=bankRun L ω c a
  obtain ⟨pcells,pout,pcoins⟩:=P.quiet a le_rfl
  have hw : 0 < w := by cases w <;> simp_all
  have bound : 1 < 2^w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-1 ≤ w by omega)
    omega
  have pmarks : SourcePCMarks pre α.base R.length s.pc := by
    intro i hi
    change pre.cpu.mem (θ.base+i)=_
    rw [P.regs _ (by constructor <;> omega),marks i hi]
  have p4 : pre.cpu.mem 4=1 := (P.regs 4 (by unfold ControllerReg; decide)).trans h4
  have p5 : pre.cpu.mem 5=0 := (P.regs 5 (by unfold ControllerReg; decide)).trans h5
  have scells (i : ℕ) : pre.cells (α.bank,i)=s.mem i := by
    change (bankRun L ω c a).cells (θ.bank,i)=_
    rw [pcells]; exact cells i
  have coin' (i : ℕ) (h : R[s.pc]?=some (.coin i)) : ω pre.cpu.coinPos=η s.coinPos := by
    change ω (bankRun L ω c a).cpu.coinPos=_
    rw [pcoins]; exact coin i h
  obtain ⟨b,bpos,bmax,hbpc,hmark,hbmem,hbbank,hreg,hrawmid,houtmid,hcoinmid,peak⟩:=
    (cor α R).2 L (imageAt link _) w ω η pre s hw (by change 6 ≤ θ.base; omega) P.target p4 p5 pmarks rfl
      scells (fun _ x xs _ hx => P.headWord x xs hx) coin'
  let mid:=bankRun L ω pre b
  have low (i : ℕ) (hi : 2 ≤ i) (hj : i < 22) : mid.cpu.mem i=pre.cpu.mem i :=
    hreg i hi (Or.inl (by change i < θ.base; omega))
  have m4 : mid.cpu.mem 4=1 := (low 4 (by decide) (by decide)).trans p4
  have m5 : mid.cpu.mem 5=0 := (low 5 (by decide) (by decide)).trans p5
  have inputMid : JobInput mid s buffer := by
    obtain ⟨hs,hh,hr,hslots,hsim⟩:=P.words
    change mid.cpu.input=pre.cpu.input at hrawmid
    refine ⟨hs,(low 21 (by decide) (by decide)).trans hh,?_,?_,?_⟩
    · rw [low 20 (by decide) (by decide),hrawmid]; exact hr
    · intro i hi; rw [low _ (by omega) (by omega),hslots i hi]
    · rw [hrawmid]; exact hsim
  have position : mid.cpu.pc=if consumes (VirtualStep.decode R[s.pc]?) s.input then θ.entry+12 else θ.exit s.input (VirtualStep.decode R[s.pc]?) :=
    hbpc.trans (returnAt θ _ _ _)
  obtain ⟨f,fmax,newh,F⟩:=finish link ω η mid s buffer position m4 m5 bound inputMid P.nonempty
  let done:=bankRun L ω mid f
  obtain ⟨fcells,fout,fcoins⟩:=F.quiet f le_rfl
  have rmid : bankRun L ω c (a+b)=mid := runAdd ..
  have rdone : bankRun L ω c (a+b+f)=done := by rw [runAdd,rmid]
  refine ⟨a+b+f,by omega,by omega,?_⟩
  dsimp only
  rw [rdone]
  refine ⟨F.target,?_,⟨newh,F.words⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    change (bankRun L ω mid f).cpu.mem (θ.base+j)=_
    rw [F.regs _ (Or.inr (by omega))]; exact hmark j hj
  · change (bankRun L ω mid f).cpu.input.length ≤ _
    rw [F.input,hrawmid]; exact P.shortRaw
  · intro j; change (bankRun L ω mid f).cells (θ.bank,j)=_
    rw [fcells]; exact hbmem j
  · intro z hz j; change (bankRun L ω mid f).cells (z,j)=_
    rw [fcells,hbbank z hz j,pcells]
  · intro i hi hheader houtside
    change (bankRun L ω mid f).cpu.mem i=_
    rw [F.regs i hheader,hreg i hi houtside,P.regs _ ⟨hi,hheader⟩]
  · change (bankRun L ω mid f).cpu.output=_
    rw [fout,houtmid,pout]; rfl
  · change (bankRun L ω mid f).cpu.coinPos=_
    rw [fcoins,hcoinmid,pcoins]
  · intro j hj
    by_cases start : j ≤ a
    · rw [(P.quiet j start).1]; exact Nat.le_succ _
    by_cases source : j ≤ a+b
    · rw [show j=a+(j-a) by omega,runAdd]
      have h := peak (j-a) (by omega)
      rw [pcells] at h; exact h
    · rw [show j=a+b+(j-(a+b)) by omega,runAdd,rmid,(F.quiet _ (by omega)).1]
      have h:=peak b le_rfl
      rw [pcells] at h; exact h

private theorem selectMem {w : ℕ} (d : BankConfig w) (b i : ℕ) : i∈bankKeys d b ↔ d.cells (b,i) ≠ 0 := by
  constructor
  · intro hm
    obtain ⟨⟨j,a⟩,hmem,hkey⟩:=Finset.mem_image.mp hm
    obtain ⟨hcell,hb⟩:=Finset.mem_filter.mp hmem
    change j=b at hb
    change a=i at hkey
    subst j; subst a
    exact Finsupp.mem_support_iff.mp hcell
  · intro hm
    exact Finset.mem_image.mpr ⟨(b,i),Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hm,rfl⟩,rfl⟩

private theorem currentSpace {w : ℕ} (b : ℕ) (c d : BankConfig w) (s : Config w)
    (hc : ∀ i,d.cells (b,i)=s.mem i) (other : ∀ k ≠ b, ∀ i,d.cells (k,i)=c.cells (k,i)) :
    (d.cells.support.card : ℕ∞) = (otherBankCells c b : ℕ∞)+usedCells s := by
  have aux : ∀ (k : ℕ×ℕ), k.1 ≠ b → d.cells k=c.cells k := fun k h => other k.1 h k.2
  have same : d.cells.support.filter (fun k => k.1 ≠ b)=c.cells.support.filter (fun k => k.1 ≠ b) := by
    ext k
    by_cases h : k.1=b
    · simp [h]
    · simp [h,Finsupp.mem_support_iff,aux k h]
  have inj : Set.InjOn (Prod.snd : ℕ×ℕ → ℕ) (↑(d.cells.support.filter (fun k => k.1=b)) : Set (ℕ×ℕ)) := by
    intro x hx y hy he
    apply Prod.ext _ he
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have setEq : {i : ℕ | s.mem i ≠ 0}=(bankKeys d b : Set ℕ) := by
    ext i; simp only [Set.mem_ofPred_eq,Finset.mem_coe,selectMem,hc]
  have total:=Finset.card_filter_add_card_filter_not (s:=d.cells.support) (fun k => k.1=b)
  unfold otherBankCells usedCells
  rw [setEq,Set.encard_coe_eq_coe_finsetCard,bankKeys,Finset.card_image_of_injOn inj,←Nat.cast_add,←same]
  exact congrArg (fun z : ℕ => (z:ℕ∞)) (total.symm.trans (Nat.add_comm _ _))

private theorem sourceNext {w : ℕ} (R : Program) (η : ℕ → BitVec w) (s : Config w) (r : ℕ) :
    run R η s (r+1)=step R η (run R η s r) := Function.iterate_succ_apply' _ _ _

private theorem stepProgress {w : ℕ} (R : Program) (η : ℕ → BitVec w) (s : Config w) :
    s.output <+: (step R η s).output ∧ s.coinPos ≤ (step R η s).coinPos := by
  cases h : R[s.pc]? with
  | none => simp [step,h]
  | some ins =>
    cases ins <;> simp [step,h,Config.assign]
    all_goals split <;> simp

private theorem runProgress {w : ℕ} (R : Program) (η : ℕ → BitVec w) (s : Config w) (r : ℕ) :
    s.output <+: (run R η s r).output ∧ s.coinPos ≤ (run R η s r).coinPos := by
  induction r with
  | zero => exact ⟨List.prefix_refl _,le_rfl⟩
  | succ r ih =>
    rw [sourceNext]
    obtain ⟨hout,hcoin⟩:=stepProgress R η (run R η s r)
    exact ⟨ih.1.trans hout,ih.2.trans hcoin⟩

private theorem suffixes {x y z : List ℕ} (xy : x <+: y) (yz : y <+: z) :
    y.drop x.length ++ z.drop y.length = z.drop x.length := by
  obtain ⟨u,rfl⟩:=xy
  obtain ⟨v,rfl⟩:=yz
  rw [List.drop_left,List.drop_left,List.append_assoc,List.drop_left]

private theorem runningExit {w : ℕ} (θ : JobLayout) (R : Program) (s : Config w)
    (adv : θ.advanced=θ.entry) (cons : θ.consumed=θ.entry) (h : jobRunning R s) :
    θ.exit s.input (VirtualStep.decode R[s.pc]?)=θ.entry := by
  cases hr : R[s.pc]? with
  | none => simp [jobRunning,hr] at h
  | some i => cases i <;> simp_all [jobRunning,VirtualStep.decode,JobLayout.exit]

private structure Simulated {w : ℕ} (θ : JobLayout) (R : Program) (L : BankProgram) (ω η : ℕ → BitVec w)
    (c : BankConfig w) (s : Config w) (n t label : ℕ) : Prop where
  target : (bankRun L ω c t).cpu.pc=label
  marks : SourcePCMarks (bankRun L ω c t) θ.base R.length (run R η s n).pc
  words : ∃ h, JobInput (bankRun L ω c t) (run R η s n) h
  raw : (bankRun L ω c t).cpu.input.length ≤ c.cpu.input.length
  mem : ∀ a,(bankRun L ω c t).cells (θ.bank,a)=(run R η s n).mem a
  others : ∀ b ≠ θ.bank, ∀ a,(bankRun L ω c t).cells (b,a)=c.cells (b,a)
  regs : ∀ i, 2 ≤ i → (i < 16 ∨ 22 ≤ i) → (i < θ.base ∨ θ.base+R.length ≤ i) → (bankRun L ω c t).cpu.mem i=c.cpu.mem i
  output : (bankRun L ω c t).cpu.output=c.cpu.output++(if θ.expose then (run R η s n).output.drop s.output.length else [])
  coins : (bankRun L ω c t).cpu.coinPos=c.cpu.coinPos+((run R η s n).coinPos-s.coinPos)
  peak : ∀ a ≤ t, ∃ i ≤ n, ((bankRun L ω c a).cells.support.card : ℕ∞) ≤
    (otherBankCells c θ.bank : ℕ∞)+usedCells (run R η s i)+1

private theorem extend {θ : JobLayout} {R : Program} {L : BankProgram} (one : StreamingJobStepSpec)
    (link : ∀ i < (θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]?)
    {w : ℕ} (ω η : ℕ → BitVec w) (c : BankConfig w) (s : Config w)
    (base : 22 ≤ θ.base) (width : 5 < 2^(w-1)) (hraw : c.cpu.input.length+1 < 2^(w-1))
    (h4 : c.cpu.mem 4=1) (h5 : c.cpu.mem 5=0) {n m t label : ℕ} (hnm : n ≤ m)
    (S : Simulated θ R L ω η c s n t θ.entry) (vnext : step R η (run R η s n)=run R η s m)
    (nextpc : θ.exit (run R η s n).input (VirtualStep.decode R[(run R η s n).pc]?)=label)
    (coins : ∀ z, R[(run R η s n).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s n).coinPos-s.coinPos))=η (run R η s n).coinPos) :
    ∃ b, 1 ≤ b ∧ b ≤ R.length+25 ∧ Simulated θ R L ω η c s m (t+b) label := by
  let mid:=bankRun L ω c t
  let y:=run R η s n
  have raw : mid.cpu.input.length+1 < 2^(w-1) := Nat.lt_of_le_of_lt (by have := S.raw; change mid.cpu.input.length ≤ _ at this; omega) hraw
  have m4 : mid.cpu.mem 4=1 := (S.regs 4 (by decide) (by decide) (Or.inl (by omega))).trans h4
  have m5 : mid.cpu.mem 5=0 := (S.regs 5 (by decide) (by decide) (Or.inl (by omega))).trans h5
  obtain ⟨h,hh⟩:=S.words
  have co : ∀ z, R[y.pc]?=some (.coin z) → ω mid.cpu.coinPos=η y.coinPos := by
    intro z hz
    change ω (bankRun L ω c t).cpu.coinPos=_
    rw [S.coins]; exact coins z hz
  obtain ⟨b,hb,hbmax,he,hm,hw,hr,hmem,hother,hreg,hout,hcoin,hpeak⟩:=
    (one θ R).2 L link w ω η mid y h base width raw S.target m4 m5 S.marks hh S.mem co
  have out := runProgress R η s n
  have stepP := stepProgress R η y
  change step R η y=run R η s m at vnext
  rw [vnext] at hm hw hmem hout hcoin stepP
  let d:=bankRun L ω mid b
  have done : bankRun L ω c (t+b)=d := runAdd ..
  refine ⟨b,hb,hbmax,?_⟩
  constructor
  · rw [done]; exact he.trans nextpc
  · rw [done]; exact hm
  · rw [done]; exact hw
  · rw [done]; exact hr.trans S.raw
  · rw [done]; exact hmem
  · rw [done]; exact fun k hk a => (hother k hk a).trans (S.others k hk a)
  · rw [done]; exact fun i hi hj hk => (hreg i hi hj hk).trans (S.regs i hi hj hk)
  · rw [done]
    change (bankRun L ω mid b).cpu.output=_
    rw [hout,show mid.cpu.output=_ from S.output]
    cases he : θ.expose
    · simp
    · simp only [if_true,List.append_assoc]
      rw [suffixes out.1 stepP.1]
  · rw [done]
    change (bankRun L ω mid b).cpu.coinPos=_
    rw [hcoin,show mid.cpu.coinPos=_ from S.coins]
    have f : s.coinPos ≤ y.coinPos:=out.2
    have g:=stepP.2
    change c.cpu.coinPos+(y.coinPos-s.coinPos)+((run R η s m).coinPos-y.coinPos) = c.cpu.coinPos+((run R η s m).coinPos-s.coinPos)
    omega
  · intro a ha
    by_cases early : a ≤ t
    · obtain ⟨i,hi,z⟩:=S.peak a early
      exact ⟨i,by omega,z⟩
    · refine ⟨n,hnm,?_⟩
      rw [show a=t+(a-t) by omega,runAdd]
      have H:=hpeak (a-t) (by omega)
      have H' := ENat.natCast_le_natCast.mpr H
      rw [Nat.cast_add,currentSpace θ.bank c mid y S.mem S.others] at H'
      exact H'
set_option linter.unusedSimpArgs false in
private theorem many (one : StreamingJobStepSpec) : StreamingJobRunSpec := by
  intro θ R L link adv con w ω η c s header base width raw pc h4 h5 marks inmap cells n finish running stop coins
  have trace (j : ℕ) (hj : j ≤ n) :
      ∃ t, j ≤ t ∧ t ≤ j*(R.length+25) ∧ Simulated θ R L ω η c s j t θ.entry := by
    induction j with
    | zero =>
      refine ⟨0,le_rfl,by omega,?_⟩
      constructor
      · exact pc
      · exact marks
      · exact ⟨header,inmap⟩
      · exact le_rfl
      · exact cells
      · exact fun _ _ _ => rfl
      · exact fun _ _ _ _ => rfl
      · cases θ.expose <;> simp [bankRun,run]
      · simp [bankRun,run]
      · intro a ha
        rw [show a=0 by omega]
        refine ⟨0,le_rfl,?_⟩
        change (c.cells.support.card:ℕ∞) ≤ (otherBankCells c θ.bank:ℕ∞)+usedCells s+1
        rw [currentSpace θ.bank c c s cells (fun _ _ _ => rfl)]
        exact le_self_add
    | succ j ih =>
      obtain ⟨t,tmin,tmax,T⟩:=ih (by omega)
      have hn : j < n := by omega
      have nextpc:=runningExit θ R (run R η s j) adv con (running j hn)
      obtain ⟨b,hb,hbmax,B⟩:=extend one link ω η c s base width raw h4 h5 (Nat.le_succ j) T (sourceNext R η s j).symm nextpc (coins j hn)
      refine ⟨t+b,by omega,?_,B⟩
      rw [Nat.succ_mul]; omega
  obtain ⟨t,tmin,tmax,T⟩:=trace n le_rfl
  cases finish with
  | false =>
    dsimp only
    refine ⟨t,tmin,by simpa using tmax,T.target,T.marks,T.words,T.raw,T.mem,T.others,T.regs,T.output,T.coins,T.peak⟩
  | true =>
    obtain ⟨⟨idx,hread⟩,inp⟩:=stop rfl
    have fixed : step R η (run R η s n)=run R η s n := by simp [step,hread,inp]
    have waitPC : θ.exit (run R η s n).input (VirtualStep.decode R[(run R η s n).pc]?)=θ.blocked := by
      simp [JobLayout.exit,inp,hread,VirtualStep.decode]
    have nocoin (z : ℕ) (h : R[(run R η s n).pc]?=some (.coin z)) :
        ω (c.cpu.coinPos+((run R η s n).coinPos-s.coinPos))=η (run R η s n).coinPos := by simp [hread] at h
    obtain ⟨b,hb,hbmax,B⟩:=extend one link ω η c s base width raw h4 h5 (le_refl n) T fixed waitPC nocoin
    dsimp only
    refine ⟨t+b,by omega,?_,B.target,B.marks,B.words,B.raw,B.mem,B.others,B.regs,B.output,B.coins,B.peak⟩
    rw [Nat.add_mul]; simp only [if_true,one_mul]; omega

theorem solution (hcoroutine : SourceCoroutineSpec) : StreamingJobStepSpec ∧ StreamingJobRunSpec :=
  ⟨single hcoroutine,many (single hcoroutine)⟩
