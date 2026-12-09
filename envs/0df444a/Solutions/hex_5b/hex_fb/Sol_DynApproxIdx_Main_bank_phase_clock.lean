-- Prove2me | solution 1 for DynApproxIdx.Main.bank_phase_clock
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:07:10.881879+00:00
-- url     : https://prove2.me/submissions/29df0a9f-7028-4ebf-b6a4-ba3615a48d9d

import Definitions.hex_72.hex_50.Def_DynApproxIdx_Main_BankPhaseClock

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

private theorem smallDiv {w : ℕ} (n d : ℕ) (hn : n<2^w) (hd : d<2^w) :
    BitVec.udiv (BitVec.ofNat w n) (BitVec.ofNat w d) = BitVec.ofNat w (n/d) := by
  change BitVec.ofNat w n / BitVec.ofNat w d = _
  rw [BitVec.udiv_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hd]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem solution : PhaseClockSpec := by
  intro L entry normal switched link w ω c s k cap o hp header h2 h3 h4 h5 h6 h13 h14 hsA hsQ hsNew
  obtain ⟨h0,h1,h9,h10,h11,h15⟩ := header
  let age := s.age+1
  let q := phaseLength s.baseSize
  let len := TextScan.nextLength s.textLength o
  let floor := 2^k
  let scale := max len floor
  have hD : 2*age < 2^(w-1) := by change 2*age+8 < _ at hsA; omega
  have hAge : age < 2^(w-1) := by omega
  have hq : q < 2^(w-1) := by
    have h := Nat.div_le_self (s.baseSize+7) 8
    change (s.baseSize+7)/8 < _; omega
  have hScale : scale+8 < 2^(w-1) := hsNew
  have hLen : len < 2^(w-1) := (le_max_left len floor).trans_lt (by omega : scale < 2^(w-1))
  have hFloor : floor < 2^(w-1) := (le_max_right len floor).trans_lt (by omega : scale < 2^(w-1))
  have hFull := Nat.pow_le_pow_right (by decide : 0<2) (show w-1 ≤ w by omega)
  have convDiv : BitVec.udiv (BitVec.ofNat w (scale+7)) (BitVec.ofNat w 8) = BitVec.ofNat w (phaseLength scale) :=
    smallDiv _ _ (by omega) (by omega)
  have d0 := smallDiff (w:=w) (2*age) q hD hq
  have d1 := smallDiff (w:=w) age q hAge hq
  have d2 := smallDiff (w:=w) len floor hLen hFloor
  have r0 : bankRun L ω c 0=c := rfl

  change c.cpu.mem 1 = BitVec.ofNat w q at h1
  change c.cpu.mem 2 = BitVec.ofNat w floor at h2
  change c.cpu.mem 3 = BitVec.ofNat w len at h3
  by_cases late : 2*age<q
  · have early : age<q := by omega
    have sw : s.switches = false := by
      change decide (q ≤ age) = _
      simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega
    have quo : s.quota cap = 0 := by
      change (if (q+1)/2 ≤ age then cap else 0) = _
      rw [if_neg (by omega)]
    let c1 := put c (entry+1) 0 (BitVec.ofNat w (age))
    have r1 : bankRun L ω c 1=c1 := next r0 (addAt (ep:=entry+0) hp (link 0 (by decide)) (BitVec.ofNat w (age)) (by
      simp only [h0,h4]
      simp [age,two_mul,BitVec.ofNat_add]))
    let c2 := put c1 (entry+2) 7 (BitVec.ofNat w (2*age))
    have r2 : bankRun L ω c 2=c2 := next r1 (addAt (ep:=entry+1) rfl (link 1 (by decide)) (BitVec.ofNat w (2*age)) (by
      simp only [(show c1.cpu.mem 0 = BitVec.ofNat w (age) by simp [c1])]
      simp [age,two_mul,BitVec.ofNat_add]))
    let c3 := put c2 (entry+3) 7 ((BitVec.ofNat w (2*age)-BitVec.ofNat w (q)))
    have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2*age)-BitVec.ofNat w (q))) (by
      simp only [(show c2.cpu.mem 7 = BitVec.ofNat w (2*age) by simp [c2, c1]),(show c2.cpu.mem 1 = BitVec.ofNat w (q) by simp [c2, c1,h1])]))
    let c4 := put c3 (entry+4) 8 (0)
    have r4 : bankRun L ω c 4=c4 := next r3 (addAt (ep:=entry+3) rfl (link 3 (by decide)) (0) (by
      simp only [(show c3.cpu.mem 5 = 0 by simp [c3, c2, c1,h5])]
      rfl))
    let c5 := go c4 (entry+6)
    have r5 : bankRun L ω c 5=c5 := next r4 (branchAt (ep:=entry+4) rfl (link 4 (by decide)) true (by rw [(show c4.cpu.mem 7 = (BitVec.ofNat w (2*age)-BitVec.ofNat w (q)) by simp [c4, c3, c2, c1]),d0]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
    let c6 := put c5 (entry+7) 7 ((BitVec.ofNat w (age)-BitVec.ofNat w (q)))
    have r6 : bankRun L ω c 6=c6 := next r5 (subAt (ep:=entry+6) rfl (link 6 (by decide)) ((BitVec.ofNat w (age)-BitVec.ofNat w (q))) (by
      simp only [(show c5.cpu.mem 0 = BitVec.ofNat w (age) by simp [c5, c4, c3, c2, c1]),(show c5.cpu.mem 1 = BitVec.ofNat w (q) by simp [c5, c4, c3, c2, c1,h1])]))
    let c7 := go c6 normal
    have r7 : bankRun L ω c 7=c7 := next r6 (branchAt (ep:=entry+7) rfl (link 7 (by decide)) true (by rw [(show c6.cpu.mem 7 = (BitVec.ofNat w (age)-BitVec.ofNat w (q)) by simp [c6, c5, c4, c3, c2, c1]),d1]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
    refine ⟨7,by decide,by decide,?_⟩
    dsimp only
    rw [r7]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [c7,go,sw]
    · simp [PhaseClockHeader,ReplayController.advance,sw,ReplayRoles.rotate,c7, c6, c5, c4, c3, c2, c1,h0,h1,h2,h3,h9,h10,h11,h15,age,q,len,scale,floor]
    · simp [quo,c7, c6, c5, c4, c3, c2, c1]
    · intro a ha
      have h0' : a ≠ 0 := by omega
      have h7' : a ≠ 7 := by omega
      have h8' : a ≠ 8 := by omega
      simp [c7, c6, c5, c4, c3, c2, c1,h0',h7',h8']
    · intro a ha
      interval_cases a
      · exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [r1]; exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [r2]; exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [r3]; exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [r4]; exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [r5]; exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [r6]; exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [r7]; exact ⟨rfl,rfl,rfl,rfl⟩
  · by_cases early : age<q
    · have sw : s.switches = false := by
        change decide (q ≤ age) = _
        simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega
      have quo : s.quota cap = cap := by
        change (if (q+1)/2 ≤ age then cap else 0) = _
        rw [if_pos (by omega)]
      let c1 := put c (entry+1) 0 (BitVec.ofNat w (age))
      have r1 : bankRun L ω c 1=c1 := next r0 (addAt (ep:=entry+0) hp (link 0 (by decide)) (BitVec.ofNat w (age)) (by
        simp only [h0,h4]
        simp [age,two_mul,BitVec.ofNat_add]))
      let c2 := put c1 (entry+2) 7 (BitVec.ofNat w (2*age))
      have r2 : bankRun L ω c 2=c2 := next r1 (addAt (ep:=entry+1) rfl (link 1 (by decide)) (BitVec.ofNat w (2*age)) (by
        simp only [(show c1.cpu.mem 0 = BitVec.ofNat w (age) by simp [c1])]
        simp [age,two_mul,BitVec.ofNat_add]))
      let c3 := put c2 (entry+3) 7 ((BitVec.ofNat w (2*age)-BitVec.ofNat w (q)))
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2*age)-BitVec.ofNat w (q))) (by
        simp only [(show c2.cpu.mem 7 = BitVec.ofNat w (2*age) by simp [c2, c1]),(show c2.cpu.mem 1 = BitVec.ofNat w (q) by simp [c2, c1,h1])]))
      let c4 := put c3 (entry+4) 8 (0)
      have r4 : bankRun L ω c 4=c4 := next r3 (addAt (ep:=entry+3) rfl (link 3 (by decide)) (0) (by
        simp only [(show c3.cpu.mem 5 = 0 by simp [c3, c2, c1,h5])]
        rfl))
      let c5 := go c4 (entry+5)
      have r5 : bankRun L ω c 5=c5 := next r4 (branchAt (ep:=entry+4) rfl (link 4 (by decide)) false (by rw [(show c4.cpu.mem 7 = (BitVec.ofNat w (2*age)-BitVec.ofNat w (q)) by simp [c4, c3, c2, c1]),d0]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
      let c6 := put c5 (entry+6) 8 (BitVec.ofNat w (cap))
      have r6 : bankRun L ω c 6=c6 := next r5 (addAt (ep:=entry+5) rfl (link 5 (by decide)) (BitVec.ofNat w (cap)) (by
        simp only [(show c5.cpu.mem 6 = BitVec.ofNat w (cap) by simp [c5, c4, c3, c2, c1,h6]),(show c5.cpu.mem 5 = 0 by simp [c5, c4, c3, c2, c1,h5])]
        first | rfl | simp))
      let c7 := put c6 (entry+7) 7 ((BitVec.ofNat w (age)-BitVec.ofNat w (q)))
      have r7 : bankRun L ω c 7=c7 := next r6 (subAt (ep:=entry+6) rfl (link 6 (by decide)) ((BitVec.ofNat w (age)-BitVec.ofNat w (q))) (by
        simp only [(show c6.cpu.mem 0 = BitVec.ofNat w (age) by simp [c6, c5, c4, c3, c2, c1]),(show c6.cpu.mem 1 = BitVec.ofNat w (q) by simp [c6, c5, c4, c3, c2, c1,h1])]))
      let c8 := go c7 normal
      have r8 : bankRun L ω c 8=c8 := next r7 (branchAt (ep:=entry+7) rfl (link 7 (by decide)) true (by rw [(show c7.cpu.mem 7 = (BitVec.ofNat w (age)-BitVec.ofNat w (q)) by simp [c7, c6, c5, c4, c3, c2, c1]),d1]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
      refine ⟨8,by decide,by decide,?_⟩
      dsimp only
      rw [r8]
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [c8,go,sw]
      · simp [PhaseClockHeader,ReplayController.advance,sw,ReplayRoles.rotate,c8, c7, c6, c5, c4, c3, c2, c1,h0,h1,h2,h3,h9,h10,h11,h15,age,q,len,scale,floor]
      · simp [quo,c8, c7, c6, c5, c4, c3, c2, c1]
      · intro a ha
        have h0' : a ≠ 0 := by omega
        have h7' : a ≠ 7 := by omega
        have h8' : a ≠ 8 := by omega
        simp [c8, c7, c6, c5, c4, c3, c2, c1,h0',h7',h8']
      · intro a ha
        interval_cases a
        · exact ⟨rfl,rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl,rfl⟩
        · rw [r5]; exact ⟨rfl,rfl,rfl,rfl⟩
        · rw [r6]; exact ⟨rfl,rfl,rfl,rfl⟩
        · rw [r7]; exact ⟨rfl,rfl,rfl,rfl⟩
        · rw [r8]; exact ⟨rfl,rfl,rfl,rfl⟩
    · by_cases short : len<floor
      · have sw : s.switches = true := by
          change decide (q ≤ age) = _
          simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega
        have quo : s.quota cap = cap := by
          change (if (q+1)/2 ≤ age then cap else 0) = _
          rw [if_pos (by omega)]
        have chosen : scale = floor := max_eq_right (by omega)
        let c1 := put c (entry+1) 0 (BitVec.ofNat w (age))
        have r1 : bankRun L ω c 1=c1 := next r0 (addAt (ep:=entry+0) hp (link 0 (by decide)) (BitVec.ofNat w (age)) (by
          simp only [h0,h4]
          simp [age,two_mul,BitVec.ofNat_add]))
        let c2 := put c1 (entry+2) 7 (BitVec.ofNat w (2*age))
        have r2 : bankRun L ω c 2=c2 := next r1 (addAt (ep:=entry+1) rfl (link 1 (by decide)) (BitVec.ofNat w (2*age)) (by
          simp only [(show c1.cpu.mem 0 = BitVec.ofNat w (age) by simp [c1])]
          simp [age,two_mul,BitVec.ofNat_add]))
        let c3 := put c2 (entry+3) 7 ((BitVec.ofNat w (2*age)-BitVec.ofNat w (q)))
        have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2*age)-BitVec.ofNat w (q))) (by
          simp only [(show c2.cpu.mem 7 = BitVec.ofNat w (2*age) by simp [c2, c1]),(show c2.cpu.mem 1 = BitVec.ofNat w (q) by simp [c2, c1,h1])]))
        let c4 := put c3 (entry+4) 8 (0)
        have r4 : bankRun L ω c 4=c4 := next r3 (addAt (ep:=entry+3) rfl (link 3 (by decide)) (0) (by
          simp only [(show c3.cpu.mem 5 = 0 by simp [c3, c2, c1,h5])]
          rfl))
        let c5 := go c4 (entry+5)
        have r5 : bankRun L ω c 5=c5 := next r4 (branchAt (ep:=entry+4) rfl (link 4 (by decide)) false (by rw [(show c4.cpu.mem 7 = (BitVec.ofNat w (2*age)-BitVec.ofNat w (q)) by simp [c4, c3, c2, c1]),d0]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
        let c6 := put c5 (entry+6) 8 (BitVec.ofNat w (cap))
        have r6 : bankRun L ω c 6=c6 := next r5 (addAt (ep:=entry+5) rfl (link 5 (by decide)) (BitVec.ofNat w (cap)) (by
          simp only [(show c5.cpu.mem 6 = BitVec.ofNat w (cap) by simp [c5, c4, c3, c2, c1,h6]),(show c5.cpu.mem 5 = 0 by simp [c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c7 := put c6 (entry+7) 7 ((BitVec.ofNat w (age)-BitVec.ofNat w (q)))
        have r7 : bankRun L ω c 7=c7 := next r6 (subAt (ep:=entry+6) rfl (link 6 (by decide)) ((BitVec.ofNat w (age)-BitVec.ofNat w (q))) (by
          simp only [(show c6.cpu.mem 0 = BitVec.ofNat w (age) by simp [c6, c5, c4, c3, c2, c1]),(show c6.cpu.mem 1 = BitVec.ofNat w (q) by simp [c6, c5, c4, c3, c2, c1,h1])]))
        let c8 := go c7 (entry+8)
        have r8 : bankRun L ω c 8=c8 := next r7 (branchAt (ep:=entry+7) rfl (link 7 (by decide)) false (by rw [(show c7.cpu.mem 7 = (BitVec.ofNat w (age)-BitVec.ofNat w (q)) by simp [c7, c6, c5, c4, c3, c2, c1]),d1]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
        let c9 := put c8 (entry+9) 12 (BitVec.ofNat w (s.roles.live.val))
        have r9 : bankRun L ω c 9=c9 := next r8 (addAt (ep:=entry+8) rfl (link 8 (by decide)) (BitVec.ofNat w (s.roles.live.val)) (by
          simp only [(show c8.cpu.mem 9 = BitVec.ofNat w (s.roles.live.val) by simp [c8, c7, c6, c5, c4, c3, c2, c1,h9]),(show c8.cpu.mem 5 = 0 by simp [c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c10 := put c9 (entry+10) 9 (BitVec.ofNat w (s.roles.background.val))
        have r10 : bankRun L ω c 10=c10 := next r9 (addAt (ep:=entry+9) rfl (link 9 (by decide)) (BitVec.ofNat w (s.roles.background.val)) (by
          simp only [(show c9.cpu.mem 10 = BitVec.ofNat w (s.roles.background.val) by simp [c9, c8, c7, c6, c5, c4, c3, c2, c1,h10]),(show c9.cpu.mem 5 = 0 by simp [c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c11 := put c10 (entry+11) 10 (BitVec.ofNat w (s.roles.retired.val))
        have r11 : bankRun L ω c 11=c11 := next r10 (addAt (ep:=entry+10) rfl (link 10 (by decide)) (BitVec.ofNat w (s.roles.retired.val)) (by
          simp only [(show c10.cpu.mem 11 = BitVec.ofNat w (s.roles.retired.val) by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h11]),(show c10.cpu.mem 5 = 0 by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c12 := put c11 (entry+12) 11 (BitVec.ofNat w (s.roles.live.val))
        have r12 : bankRun L ω c 12=c12 := next r11 (addAt (ep:=entry+11) rfl (link 11 (by decide)) (BitVec.ofNat w (s.roles.live.val)) (by
          simp only [(show c11.cpu.mem 12 = BitVec.ofNat w (s.roles.live.val) by simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]),(show c11.cpu.mem 5 = 0 by simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c13 := put c12 (entry+13) 0 (0)
        have r13 : bankRun L ω c 13=c13 := next r12 (addAt (ep:=entry+12) rfl (link 12 (by decide)) (0) (by
          simp only [(show c12.cpu.mem 5 = 0 by simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          rfl))
        let c14 := put c13 (entry+14) 15 (BitVec.ofNat w (floor))
        have r14 : bankRun L ω c 14=c14 := next r13 (addAt (ep:=entry+13) rfl (link 13 (by decide)) (BitVec.ofNat w (floor)) (by
          simp only [(show c13.cpu.mem 2 = BitVec.ofNat w (floor) by simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h2]),(show c13.cpu.mem 5 = 0 by simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c15 := put c14 (entry+15) 7 ((BitVec.ofNat w (len)-BitVec.ofNat w (floor)))
        have r15 : bankRun L ω c 15=c15 := next r14 (subAt (ep:=entry+14) rfl (link 14 (by decide)) ((BitVec.ofNat w (len)-BitVec.ofNat w (floor))) (by
          simp only [(show c14.cpu.mem 3 = BitVec.ofNat w (len) by simp [c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h3]),(show c14.cpu.mem 2 = BitVec.ofNat w (floor) by simp [c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h2])]))
        let c16 := go c15 (entry+17)
        have r16 : bankRun L ω c 16=c16 := next r15 (branchAt (ep:=entry+15) rfl (link 15 (by decide)) true (by rw [(show c15.cpu.mem 7 = (BitVec.ofNat w (len)-BitVec.ofNat w (floor)) by simp [c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]),d2]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
        let c17 := put c16 (entry+18) 1 (BitVec.ofNat w (scale+7))
        have r17 : bankRun L ω c 17=c17 := next r16 (addAt (ep:=entry+17) rfl (link 17 (by decide)) (BitVec.ofNat w (scale+7)) (by
          simp only [(show c16.cpu.mem 15 = BitVec.ofNat w (floor) by simp [c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]),(show c16.cpu.mem 13 = BitVec.ofNat w (7) by simp [c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h13])]
          simp [chosen,BitVec.ofNat_add]))
        let c18 := put c17 (entry+19) 1 (BitVec.ofNat w (phaseLength scale))
        have r18 : bankRun L ω c 18=c18 := next r17 (divAt (ep:=entry+18) rfl (link 18 (by decide)) (BitVec.ofNat w (phaseLength scale)) (by
          simp only [(show c17.cpu.mem 1 = BitVec.ofNat w (scale+7) by simp [c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]),(show c17.cpu.mem 14 = BitVec.ofNat w (8) by simp [c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h14])]
          exact convDiv))
        let c19 := go c18 switched
        have r19 : bankRun L ω c 19=c19 := next r18 (jumpAt (ep:=entry+19) rfl (link 19 (by decide)) )
        refine ⟨19,by decide,by decide,?_⟩
        dsimp only
        rw [r19]
        refine ⟨?_,?_,?_,?_,?_⟩
        · simp [c19,go,sw]
        · simp [PhaseClockHeader,ReplayController.advance,sw,ReplayRoles.rotate,c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h0,h1,h2,h3,h9,h10,h11,h15,age,q,len,scale,floor,chosen]
        · simp [quo,c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
        · intro a ha
          have h0' : a ≠ 0 := by omega
          have h1' : a ≠ 1 := by omega
          have h7' : a ≠ 7 := by omega
          have h8' : a ≠ 8 := by omega
          have h9' : a ≠ 9 := by omega
          have h10' : a ≠ 10 := by omega
          have h11' : a ≠ 11 := by omega
          have h12' : a ≠ 12 := by omega
          have h15' : a ≠ 15 := by omega
          simp [c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h0',h1',h7',h8',h9',h10',h11',h12',h15']
        · intro a ha
          interval_cases a
          · exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r1]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r2]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r3]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r4]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r5]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r6]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r7]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r8]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r9]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r10]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r11]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r12]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r13]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r14]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r15]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r16]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r17]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r18]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r19]; exact ⟨rfl,rfl,rfl,rfl⟩
      · have sw : s.switches = true := by
          change decide (q ≤ age) = _
          simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega
        have quo : s.quota cap = cap := by
          change (if (q+1)/2 ≤ age then cap else 0) = _
          rw [if_pos (by omega)]
        have chosen : scale = len := max_eq_left (by omega)
        let c1 := put c (entry+1) 0 (BitVec.ofNat w (age))
        have r1 : bankRun L ω c 1=c1 := next r0 (addAt (ep:=entry+0) hp (link 0 (by decide)) (BitVec.ofNat w (age)) (by
          simp only [h0,h4]
          simp [age,two_mul,BitVec.ofNat_add]))
        let c2 := put c1 (entry+2) 7 (BitVec.ofNat w (2*age))
        have r2 : bankRun L ω c 2=c2 := next r1 (addAt (ep:=entry+1) rfl (link 1 (by decide)) (BitVec.ofNat w (2*age)) (by
          simp only [(show c1.cpu.mem 0 = BitVec.ofNat w (age) by simp [c1])]
          simp [age,two_mul,BitVec.ofNat_add]))
        let c3 := put c2 (entry+3) 7 ((BitVec.ofNat w (2*age)-BitVec.ofNat w (q)))
        have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2*age)-BitVec.ofNat w (q))) (by
          simp only [(show c2.cpu.mem 7 = BitVec.ofNat w (2*age) by simp [c2, c1]),(show c2.cpu.mem 1 = BitVec.ofNat w (q) by simp [c2, c1,h1])]))
        let c4 := put c3 (entry+4) 8 (0)
        have r4 : bankRun L ω c 4=c4 := next r3 (addAt (ep:=entry+3) rfl (link 3 (by decide)) (0) (by
          simp only [(show c3.cpu.mem 5 = 0 by simp [c3, c2, c1,h5])]
          rfl))
        let c5 := go c4 (entry+5)
        have r5 : bankRun L ω c 5=c5 := next r4 (branchAt (ep:=entry+4) rfl (link 4 (by decide)) false (by rw [(show c4.cpu.mem 7 = (BitVec.ofNat w (2*age)-BitVec.ofNat w (q)) by simp [c4, c3, c2, c1]),d0]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
        let c6 := put c5 (entry+6) 8 (BitVec.ofNat w (cap))
        have r6 : bankRun L ω c 6=c6 := next r5 (addAt (ep:=entry+5) rfl (link 5 (by decide)) (BitVec.ofNat w (cap)) (by
          simp only [(show c5.cpu.mem 6 = BitVec.ofNat w (cap) by simp [c5, c4, c3, c2, c1,h6]),(show c5.cpu.mem 5 = 0 by simp [c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c7 := put c6 (entry+7) 7 ((BitVec.ofNat w (age)-BitVec.ofNat w (q)))
        have r7 : bankRun L ω c 7=c7 := next r6 (subAt (ep:=entry+6) rfl (link 6 (by decide)) ((BitVec.ofNat w (age)-BitVec.ofNat w (q))) (by
          simp only [(show c6.cpu.mem 0 = BitVec.ofNat w (age) by simp [c6, c5, c4, c3, c2, c1]),(show c6.cpu.mem 1 = BitVec.ofNat w (q) by simp [c6, c5, c4, c3, c2, c1,h1])]))
        let c8 := go c7 (entry+8)
        have r8 : bankRun L ω c 8=c8 := next r7 (branchAt (ep:=entry+7) rfl (link 7 (by decide)) false (by rw [(show c7.cpu.mem 7 = (BitVec.ofNat w (age)-BitVec.ofNat w (q)) by simp [c7, c6, c5, c4, c3, c2, c1]),d1]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
        let c9 := put c8 (entry+9) 12 (BitVec.ofNat w (s.roles.live.val))
        have r9 : bankRun L ω c 9=c9 := next r8 (addAt (ep:=entry+8) rfl (link 8 (by decide)) (BitVec.ofNat w (s.roles.live.val)) (by
          simp only [(show c8.cpu.mem 9 = BitVec.ofNat w (s.roles.live.val) by simp [c8, c7, c6, c5, c4, c3, c2, c1,h9]),(show c8.cpu.mem 5 = 0 by simp [c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c10 := put c9 (entry+10) 9 (BitVec.ofNat w (s.roles.background.val))
        have r10 : bankRun L ω c 10=c10 := next r9 (addAt (ep:=entry+9) rfl (link 9 (by decide)) (BitVec.ofNat w (s.roles.background.val)) (by
          simp only [(show c9.cpu.mem 10 = BitVec.ofNat w (s.roles.background.val) by simp [c9, c8, c7, c6, c5, c4, c3, c2, c1,h10]),(show c9.cpu.mem 5 = 0 by simp [c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c11 := put c10 (entry+11) 10 (BitVec.ofNat w (s.roles.retired.val))
        have r11 : bankRun L ω c 11=c11 := next r10 (addAt (ep:=entry+10) rfl (link 10 (by decide)) (BitVec.ofNat w (s.roles.retired.val)) (by
          simp only [(show c10.cpu.mem 11 = BitVec.ofNat w (s.roles.retired.val) by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h11]),(show c10.cpu.mem 5 = 0 by simp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c12 := put c11 (entry+12) 11 (BitVec.ofNat w (s.roles.live.val))
        have r12 : bankRun L ω c 12=c12 := next r11 (addAt (ep:=entry+11) rfl (link 11 (by decide)) (BitVec.ofNat w (s.roles.live.val)) (by
          simp only [(show c11.cpu.mem 12 = BitVec.ofNat w (s.roles.live.val) by simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]),(show c11.cpu.mem 5 = 0 by simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c13 := put c12 (entry+13) 0 (0)
        have r13 : bankRun L ω c 13=c13 := next r12 (addAt (ep:=entry+12) rfl (link 12 (by decide)) (0) (by
          simp only [(show c12.cpu.mem 5 = 0 by simp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          rfl))
        let c14 := put c13 (entry+14) 15 (BitVec.ofNat w (floor))
        have r14 : bankRun L ω c 14=c14 := next r13 (addAt (ep:=entry+13) rfl (link 13 (by decide)) (BitVec.ofNat w (floor)) (by
          simp only [(show c13.cpu.mem 2 = BitVec.ofNat w (floor) by simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h2]),(show c13.cpu.mem 5 = 0 by simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c15 := put c14 (entry+15) 7 ((BitVec.ofNat w (len)-BitVec.ofNat w (floor)))
        have r15 : bankRun L ω c 15=c15 := next r14 (subAt (ep:=entry+14) rfl (link 14 (by decide)) ((BitVec.ofNat w (len)-BitVec.ofNat w (floor))) (by
          simp only [(show c14.cpu.mem 3 = BitVec.ofNat w (len) by simp [c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h3]),(show c14.cpu.mem 2 = BitVec.ofNat w (floor) by simp [c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h2])]))
        let c16 := go c15 (entry+16)
        have r16 : bankRun L ω c 16=c16 := next r15 (branchAt (ep:=entry+15) rfl (link 15 (by decide)) false (by rw [(show c15.cpu.mem 7 = (BitVec.ofNat w (len)-BitVec.ofNat w (floor)) by simp [c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]),d2]; simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega))
        let c17 := put c16 (entry+17) 15 (BitVec.ofNat w (len))
        have r17 : bankRun L ω c 17=c17 := next r16 (addAt (ep:=entry+16) rfl (link 16 (by decide)) (BitVec.ofNat w (len)) (by
          simp only [(show c16.cpu.mem 3 = BitVec.ofNat w (len) by simp [c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h3]),(show c16.cpu.mem 5 = 0 by simp [c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h5])]
          first | rfl | simp))
        let c18 := put c17 (entry+18) 1 (BitVec.ofNat w (scale+7))
        have r18 : bankRun L ω c 18=c18 := next r17 (addAt (ep:=entry+17) rfl (link 17 (by decide)) (BitVec.ofNat w (scale+7)) (by
          simp only [(show c17.cpu.mem 15 = BitVec.ofNat w (len) by simp [c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]),(show c17.cpu.mem 13 = BitVec.ofNat w (7) by simp [c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h13])]
          simp [chosen,BitVec.ofNat_add]))
        let c19 := put c18 (entry+19) 1 (BitVec.ofNat w (phaseLength scale))
        have r19 : bankRun L ω c 19=c19 := next r18 (divAt (ep:=entry+18) rfl (link 18 (by decide)) (BitVec.ofNat w (phaseLength scale)) (by
          simp only [(show c18.cpu.mem 1 = BitVec.ofNat w (scale+7) by simp [c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]),(show c18.cpu.mem 14 = BitVec.ofNat w (8) by simp [c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h14])]
          exact convDiv))
        let c20 := go c19 switched
        have r20 : bankRun L ω c 20=c20 := next r19 (jumpAt (ep:=entry+19) rfl (link 19 (by decide)) )
        refine ⟨20,by decide,by decide,?_⟩
        dsimp only
        rw [r20]
        refine ⟨?_,?_,?_,?_,?_⟩
        · simp [c20,go,sw]
        · simp [PhaseClockHeader,ReplayController.advance,sw,ReplayRoles.rotate,c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h0,h1,h2,h3,h9,h10,h11,h15,age,q,len,scale,floor,chosen]
        · simp [quo,c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
        · intro a ha
          have h0' : a ≠ 0 := by omega
          have h1' : a ≠ 1 := by omega
          have h7' : a ≠ 7 := by omega
          have h8' : a ≠ 8 := by omega
          have h9' : a ≠ 9 := by omega
          have h10' : a ≠ 10 := by omega
          have h11' : a ≠ 11 := by omega
          have h12' : a ≠ 12 := by omega
          have h15' : a ≠ 15 := by omega
          simp [c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1,h0',h1',h7',h8',h9',h10',h11',h12',h15']
        · intro a ha
          interval_cases a
          · exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r1]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r2]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r3]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r4]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r5]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r6]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r7]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r8]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r9]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r10]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r11]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r12]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r13]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r14]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r15]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r16]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r17]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r18]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r19]; exact ⟨rfl,rfl,rfl,rfl⟩
          · rw [r20]; exact ⟨rfl,rfl,rfl,rfl⟩
