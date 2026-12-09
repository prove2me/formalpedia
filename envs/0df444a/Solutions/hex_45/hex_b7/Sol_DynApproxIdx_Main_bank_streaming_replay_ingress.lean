-- Prove2me | solution 1 for DynApproxIdx.Main.bank_streaming_replay_ingress
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:21:26.588578+00:00
-- url     : https://prove2.me/submissions/02cd1fe2-31bd-4497-ab3f-60f56dcc1bad

import Definitions.hex_9a.hex_3c.Def_DynApproxIdx_Main_BankReplayIngress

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


private def readWord {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (xs : List ℕ) : BankConfig w :=
  {c with cpu := {c.cpu.assign i v with pc := loc, input := xs}}

@[simp] private theorem readWordReg {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (xs : List ℕ) (a : ℕ) :
    (readWord c loc i v xs).cpu.mem a = if a=i then v else c.cpu.mem a := by
  by_cases h : a=i <;> simp [h,readWord,Config.assign,Function.update]

private theorem readAt {w i ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.read i))) (x : ℕ) (xs : List ℕ) (hi : c.cpu.input=x::xs) :
    bankStep L ω c = readWord c (ep+1) i (BitVec.ofNat w x) xs := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,readWord,Config.assign,hi]

private theorem noStopIn {w : ℕ} {L : BankProgram} {c : BankConfig w} (h : c.cpu.input≠[]) : ¬ BankCompleted L c :=
  fun hc => h hc.2

private theorem noStopOp {w ep : ℕ} {L : BankProgram} {c : BankConfig w} (ins : Instr)
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core ins)) (other : ∀ i, ins ≠ .read i) : ¬ BankCompleted L c := by
  rintro ⟨⟨i,hi⟩,_⟩
  rw [hp,h] at hi
  exact other i (by simpa using hi)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
theorem solution : ReplayIngressSpec := by
  constructor
  · intro L entry edit query link w ω c n o hp hin hn h4 h5 hwidth hvalid
    have bound : 1 < 2 ^ w := by
      have := Nat.pow_le_pow_right (by decide : 0<2) (show w-1 ≤ w by omega)
      omega
    have r0 : bankRun L ω c 0=c := rfl
    cases o with
    | ins i x =>
      have hinput : c.cpu.input=0::[i,x] := by simpa [Op.words] using hin
      let c1 := readWord c (entry+1) 16 (BitVec.ofNat w (0)) ([i,x])
      have r1 : bankRun L ω c 1=c1 := next r0 (readAt (ep:=entry+0) hp (link 0 (by decide)) (0) ([i,x]) (by simp [readWord,put,go,Config.assign,hinput]))
      let c2 := readWord c1 (entry+2) 17 (BitVec.ofNat w (i)) ([x])
      have r2 : bankRun L ω c 2=c2 := next r1 (readAt (ep:=entry+1) rfl (link 1 (by decide)) (i) ([x]) (by simp [c1,readWord,put,go,Config.assign,hinput]))
      let c3 := put c2 (entry+3) 19 ((BitVec.ofNat w (0)-1))
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (0)-1)) (by rw [(show c2.cpu.mem 16 = BitVec.ofNat w (0) by simp [c2,c1]),(show c2.cpu.mem 4 = 1 by simp [c2,c1,h4])]))
      let c4 := go c3 (entry+7)
      have r4 : bankRun L ω c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.cpu.mem 19 = (BitVec.ofNat w (0)-1) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
      let c5 := readWord c4 (entry+8) 18 (BitVec.ofNat w (x)) ([])
      have r5 : bankRun L ω c 5=c5 := next r4 (readAt (ep:=entry+7) rfl (link 7 (by decide)) (x) ([]) (by simp [c4,c3,c2,c1,readWord,put,go,Config.assign,hinput]))
      let c6 := put c5 (entry+9) 3 (BitVec.ofNat w (n+1))
      have r6 : bankRun L ω c 6=c6 := next r5 (addAt (ep:=entry+8) rfl (link 8 (by decide)) (BitVec.ofNat w (n+1)) (by rw [(show c5.cpu.mem 3 = BitVec.ofNat w (n) by simp [c5,c4,c3,c2,c1,hn]),(show c5.cpu.mem 4 = 1 by simp [c5,c4,c3,c2,c1,h4])]; simp [BitVec.ofNat_add]))
      let c7 := go c6 edit
      have r7 : bankRun L ω c 7=c7 := next r6 (jumpAt (ep:=entry+9) rfl (link 9 (by decide)) )
      refine ⟨7,by decide,?_⟩
      dsimp only
      rw [r7]
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [IngressParsed,c7,c6,c5,c4,c3,c2,c1,readWord,go,put,Config.assign,Function.update, hinput]
      · simp [c7,c6,c5,c4,c3,c2,c1,TextScan.nextLength,hn]
      · intro i h3 hr
        have h16t : i≠16 := by omega
        have h17t : i≠17 := by omega
        have h18t : i≠18 := by omega
        have h19t : i≠19 := by omega
        simp [c7,c6,c5,c4,c3,c2,c1,h3,h16t,h17t,h18t,h19t]
      · intro a ha
        interval_cases a
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl⟩
        · rw [r5]; exact ⟨rfl,rfl,rfl⟩
        · rw [r6]; exact ⟨rfl,rfl,rfl⟩
        · rw [r7]; exact ⟨rfl,rfl,rfl⟩
      · intro a ha
        interval_cases a
        · rw [r0]; exact noStopIn (by simp [hinput, readWord, put, go, Config.assign])
        · rw [r1]; exact noStopIn (by simp [c1, hinput, readWord, put, go, Config.assign])
        · rw [r2]; exact noStopOp (.sub 19 16 4) (ep:=entry+2) rfl (link 2 (by decide)) (by intro i; simp)
        · rw [r3]; exact noStopOp (.bltz 19 (entry+7)) (ep:=entry+3) rfl (link 3 (by decide)) (by intro i; simp)
        · rw [r4]; exact noStopIn (by simp [c4,c3,c2,c1, hinput, readWord, put, go, Config.assign])
        · rw [r5]; exact noStopOp (.add 3 3 4) (ep:=entry+8) rfl (link 8 (by decide)) (by intro i; simp)
        · rw [r6]; exact noStopOp (.jmp edit) (ep:=entry+9) rfl (link 9 (by decide)) (by intro i; simp)
    | del i =>
      have hinput : c.cpu.input=1::[i] := by simpa [Op.words] using hin
      have hi := hvalid i rfl
      let c1 := readWord c (entry+1) 16 (BitVec.ofNat w (1)) ([i])
      have r1 : bankRun L ω c 1=c1 := next r0 (readAt (ep:=entry+0) hp (link 0 (by decide)) (1) ([i]) (by simp [readWord,put,go,Config.assign,hinput]))
      let c2 := readWord c1 (entry+2) 17 (BitVec.ofNat w (i)) ([])
      have r2 : bankRun L ω c 2=c2 := next r1 (readAt (ep:=entry+1) rfl (link 1 (by decide)) (i) ([]) (by simp [c1,readWord,put,go,Config.assign,hinput]))
      let c3 := put c2 (entry+3) 19 (BitVec.ofNat w (1-1))
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) (BitVec.ofNat w (1-1)) (by rw [(show c2.cpu.mem 16 = BitVec.ofNat w (1) by simp [c2,c1]),(show c2.cpu.mem 4 = 1 by simp [c2,c1,h4])]; exact BitVec.ofNat_sub_ofNat_of_le _ 1 bound (by omega)))
      let c4 := go c3 (entry+4)
      have r4 : bankRun L ω c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) false (by rw [(show c3.cpu.mem 19 = BitVec.ofNat w (1-1) by simp [c3,c2,c1])]; rw [← BitVec.ofNat_sub_ofNat_of_le 1 1 bound (by omega)]; exact (smallDiff (w:=w) 1 1 (by omega) (by omega)).trans (by simp)))
      let c5 := put c4 (entry+5) 19 ((BitVec.ofNat w (1-1)-1))
      have r5 : bankRun L ω c 5=c5 := next r4 (subAt (ep:=entry+4) rfl (link 4 (by decide)) ((BitVec.ofNat w (1-1)-1)) (by rw [(show c4.cpu.mem 19 = BitVec.ofNat w (1-1) by simp [c4,c3,c2,c1]),(show c4.cpu.mem 4 = 1 by simp [c4,c3,c2,c1,h4])]))
      let c6 := go c5 (entry+10)
      have r6 : bankRun L ω c 6=c6 := next r5 (branchAt (ep:=entry+5) rfl (link 5 (by decide)) true (by rw [(show c5.cpu.mem 19 = (BitVec.ofNat w (1-1)-1) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (1-1) 1 (by omega) (by omega)).trans (by simp)))
      let c7 := put c6 (entry+11) 18 (0)
      have r7 : bankRun L ω c 7=c7 := next r6 (addAt (ep:=entry+10) rfl (link 10 (by decide)) (0) (by rw [(show c6.cpu.mem 5 = 0 by simp [c6,c5,c4,c3,c2,c1,h5])]; simp))
      let c8 := put c7 (entry+12) 3 (BitVec.ofNat w (n-1))
      have r8 : bankRun L ω c 8=c8 := next r7 (subAt (ep:=entry+11) rfl (link 11 (by decide)) (BitVec.ofNat w (n-1)) (by rw [(show c7.cpu.mem 3 = BitVec.ofNat w (n) by simp [c7,c6,c5,c4,c3,c2,c1,hn]),(show c7.cpu.mem 4 = 1 by simp [c7,c6,c5,c4,c3,c2,c1,h4])]; exact BitVec.ofNat_sub_ofNat_of_le _ 1 bound (by omega)))
      let c9 := go c8 edit
      have r9 : bankRun L ω c 9=c9 := next r8 (jumpAt (ep:=entry+12) rfl (link 12 (by decide)) )
      refine ⟨9,by decide,?_⟩
      dsimp only
      rw [r9]
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [IngressParsed,c9,c8,c7,c6,c5,c4,c3,c2,c1,readWord,go,put,Config.assign,Function.update, hinput]
      · simp [c9,c8,c7,c6,c5,c4,c3,c2,c1,TextScan.nextLength,hn ,hi]
      · intro i h3 hr
        have h16t : i≠16 := by omega
        have h17t : i≠17 := by omega
        have h18t : i≠18 := by omega
        have h19t : i≠19 := by omega
        simp [c9,c8,c7,c6,c5,c4,c3,c2,c1,h3,h16t,h17t,h18t,h19t]
      · intro a ha
        interval_cases a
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
      · intro a ha
        interval_cases a
        · rw [r0]; exact noStopIn (by simp [hinput, readWord, put, go, Config.assign])
        · rw [r1]; exact noStopIn (by simp [c1, hinput, readWord, put, go, Config.assign])
        · rw [r2]; exact noStopOp (.sub 19 16 4) (ep:=entry+2) rfl (link 2 (by decide)) (by intro i; simp)
        · rw [r3]; exact noStopOp (.bltz 19 (entry+7)) (ep:=entry+3) rfl (link 3 (by decide)) (by intro i; simp)
        · rw [r4]; exact noStopOp (.sub 19 19 4) (ep:=entry+4) rfl (link 4 (by decide)) (by intro i; simp)
        · rw [r5]; exact noStopOp (.bltz 19 (entry+10)) (ep:=entry+5) rfl (link 5 (by decide)) (by intro i; simp)
        · rw [r6]; exact noStopOp (.add 18 5 5) (ep:=entry+10) rfl (link 10 (by decide)) (by intro i; simp)
        · rw [r7]; exact noStopOp (.sub 3 3 4) (ep:=entry+11) rfl (link 11 (by decide)) (by intro i; simp)
        · rw [r8]; exact noStopOp (.jmp edit) (ep:=entry+12) rfl (link 12 (by decide)) (by intro i; simp)
    | qry κ P =>
      have hinput : c.cpu.input=(2+κ.code)::P.length::P := by simpa [Op.words] using hin
      have hcode : κ.code≤3 := by cases κ <;> decide
      let c1 := readWord c (entry+1) 16 (BitVec.ofNat w ((2+κ.code))) (P.length::P)
      have r1 : bankRun L ω c 1=c1 := next r0 (readAt (ep:=entry+0) hp (link 0 (by decide)) ((2+κ.code)) (P.length::P) (by simp [readWord,put,go,Config.assign,hinput]))
      let c2 := readWord c1 (entry+2) 17 (BitVec.ofNat w (P.length)) (P)
      have r2 : bankRun L ω c 2=c2 := next r1 (readAt (ep:=entry+1) rfl (link 1 (by decide)) (P.length) (P) (by simp [c1,readWord,put,go,Config.assign,hinput]))
      let c3 := put c2 (entry+3) 19 (BitVec.ofNat w ((2+κ.code)-1))
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) (BitVec.ofNat w ((2+κ.code)-1)) (by rw [(show c2.cpu.mem 16 = BitVec.ofNat w ((2+κ.code)) by simp [c2,c1]),(show c2.cpu.mem 4 = 1 by simp [c2,c1,h4])]; exact BitVec.ofNat_sub_ofNat_of_le _ 1 bound (by omega)))
      let c4 := go c3 (entry+4)
      have r4 : bankRun L ω c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) false (by rw [(show c3.cpu.mem 19 = BitVec.ofNat w ((2+κ.code)-1) by simp [c3,c2,c1])]; rw [← BitVec.ofNat_sub_ofNat_of_le (2+κ.code) 1 bound (by omega)]; exact (smallDiff (w:=w) (2+κ.code) 1 (by omega) (by omega)).trans (by simp)))
      let c5 := put c4 (entry+5) 19 ((BitVec.ofNat w ((2+κ.code)-1)-1))
      have r5 : bankRun L ω c 5=c5 := next r4 (subAt (ep:=entry+4) rfl (link 4 (by decide)) ((BitVec.ofNat w ((2+κ.code)-1)-1)) (by rw [(show c4.cpu.mem 19 = BitVec.ofNat w ((2+κ.code)-1) by simp [c4,c3,c2,c1]),(show c4.cpu.mem 4 = 1 by simp [c4,c3,c2,c1,h4])]))
      let c6 := go c5 (entry+6)
      have r6 : bankRun L ω c 6=c6 := next r5 (branchAt (ep:=entry+5) rfl (link 5 (by decide)) false (by rw [(show c5.cpu.mem 19 = (BitVec.ofNat w ((2+κ.code)-1)-1) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) ((2+κ.code)-1) 1 (by omega) (by omega)).trans (by simp)))
      let c7 := go c6 query
      have r7 : bankRun L ω c 7=c7 := next r6 (jumpAt (ep:=entry+6) rfl (link 6 (by decide)) )
      refine ⟨7,by decide,?_⟩
      dsimp only
      rw [r7]
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [IngressParsed,c7,c6,c5,c4,c3,c2,c1,readWord,go,put,Config.assign,Function.update, hinput]
      · simp [c7,c6,c5,c4,c3,c2,c1,TextScan.nextLength,hn]
      · intro i h3 hr
        have h16t : i≠16 := by omega
        have h17t : i≠17 := by omega
        have h18t : i≠18 := by omega
        have h19t : i≠19 := by omega
        simp [c7,c6,c5,c4,c3,c2,c1,h3,h16t,h17t,h18t,h19t]
      · intro a ha
        interval_cases a
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl⟩
        · rw [r5]; exact ⟨rfl,rfl,rfl⟩
        · rw [r6]; exact ⟨rfl,rfl,rfl⟩
        · rw [r7]; exact ⟨rfl,rfl,rfl⟩
      · intro a ha
        interval_cases a
        · rw [r0]; exact noStopIn (by simp [hinput, readWord, put, go, Config.assign])
        · rw [r1]; exact noStopIn (by simp [c1, hinput, readWord, put, go, Config.assign])
        · rw [r2]; exact noStopOp (.sub 19 16 4) (ep:=entry+2) rfl (link 2 (by decide)) (by intro i; simp)
        · rw [r3]; exact noStopOp (.bltz 19 (entry+7)) (ep:=entry+3) rfl (link 3 (by decide)) (by intro i; simp)
        · rw [r4]; exact noStopOp (.sub 19 19 4) (ep:=entry+4) rfl (link 4 (by decide)) (by intro i; simp)
        · rw [r5]; exact noStopOp (.bltz 19 (entry+10)) (ep:=entry+5) rfl (link 5 (by decide)) (by intro i; simp)
        · rw [r6]; exact noStopOp (.jmp query) (ep:=entry+6) rfl (link 6 (by decide)) (by intro i; simp)
  · intro L entry supplied empty link w ω c hp hlen h4 h5 hwidth
    have r0 : bankRun L ω c 0=c := rfl
    have bound : 1 < 2^w := by
      have := Nat.pow_le_pow_right (by decide : 0<2) (show w-1 ≤ w by omega)
      omega
    cases hinput : c.cpu.input with
    | nil =>
      have h20 : c.cpu.mem 20 = BitVec.ofNat w (0) := by simpa [hinput] using hlen
      simp only [hinput,List.length_cons,List.length_nil] at hwidth
      let c1 := put c (entry+1) 19 ((BitVec.ofNat w (0)-1))
      have r1 : bankRun L ω c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (0)-1)) (by rw [h20,h4]))
      let c2 := go c1 empty
      have r2 : bankRun L ω c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) true (by rw [(show c1.cpu.mem 19 = (BitVec.ofNat w (0)-1) by simp [c1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
      refine ⟨2,by decide,?_⟩
      dsimp only
      rw [r2]
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [c2,c1,hinput,readWord,go,put,Config.assign,Function.update]
      · simp [c2,c1,readWord,go,put,Config.assign,Function.update,hinput,h20]
      · intro i h1 h19 h20t
        simp [c2,c1,h1,h19,h20t]
      · intro a ha
        interval_cases a
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
      · intro a ha
        interval_cases a
        · rw [r0]; exact noStopOp (.sub 19 20 4) (ep:=entry+0) hp (link 0 (by decide)) (by intro i; simp)
        · rw [r1]; exact noStopOp (.bltz 19 empty) (ep:=entry+1) rfl (link 1 (by decide)) (by intro i; simp)
    | cons x xs =>
      have h20 : c.cpu.mem 20 = BitVec.ofNat w ((xs.length+1)) := by simpa [hinput] using hlen
      simp only [hinput,List.length_cons,List.length_nil] at hwidth
      let c1 := put c (entry+1) 19 (BitVec.ofNat w (xs.length))
      have r1 : bankRun L ω c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [h20,h4]; simpa using BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 bound (by omega)))
      let c2 := go c1 (entry+2)
      have r2 : bankRun L ω c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.cpu.mem 19 = BitVec.ofNat w (xs.length) by simp [c1])]; rw [show BitVec.ofNat w xs.length=BitVec.ofNat w (xs.length+1)-1 by simpa using (BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 bound (by omega)).symm]; exact (smallDiff (w:=w) (xs.length+1) 1 (by omega) (by omega)).trans (by simp)))
      let c3 := readWord c2 (entry+3) 1 (BitVec.ofNat w (x)) (xs)
      have r3 : bankRun L ω c 3=c3 := next r2 (readAt (ep:=entry+2) rfl (link 2 (by decide)) (x) (xs) (by simp [c2,c1,readWord,put,go,Config.assign,hinput]))
      let c4 := put c3 (entry+4) 20 (BitVec.ofNat w (xs.length))
      have r4 : bankRun L ω c 4=c4 := next r3 (addAt (ep:=entry+3) rfl (link 3 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [(show c3.cpu.mem 19 = BitVec.ofNat w (xs.length) by simp [c3,c2,c1]),(show c3.cpu.mem 5 = 0 by simp [c3,c2,c1,h5])]; simp))
      let c5 := go c4 supplied
      have r5 : bankRun L ω c 5=c5 := next r4 (jumpAt (ep:=entry+4) rfl (link 4 (by decide)) )
      refine ⟨5,by decide,?_⟩
      dsimp only
      rw [r5]
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [c5,c4,c3,c2,c1,hinput,readWord,go,put,Config.assign,Function.update]
      · simp [c5,c4,c3,c2,c1,readWord,go,put,Config.assign,Function.update,hinput,h20]
      · intro i h1 h19 h20t
        simp [c5,c4,c3,c2,c1,h1,h19,h20t]
      · intro a ha
        interval_cases a
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl⟩
        · rw [r5]; exact ⟨rfl,rfl,rfl⟩
      · intro a ha
        interval_cases a
        · rw [r0]; exact noStopOp (.sub 19 20 4) (ep:=entry+0) hp (link 0 (by decide)) (by intro i; simp)
        · rw [r1]; exact noStopOp (.bltz 19 empty) (ep:=entry+1) rfl (link 1 (by decide)) (by intro i; simp)
        · rw [r2]; exact noStopIn (by simp [c2,c1, hinput, readWord, put, go, Config.assign])
        · rw [r3]; exact noStopOp (.add 20 19 5) (ep:=entry+3) rfl (link 3 (by decide)) (by intro i; simp)
        · rw [r4]; exact noStopOp (.jmp supplied) (ep:=entry+4) rfl (link 4 (by decide)) (by intro i; simp)
