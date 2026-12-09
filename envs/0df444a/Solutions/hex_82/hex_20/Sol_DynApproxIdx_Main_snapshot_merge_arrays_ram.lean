-- Prove2me | solution 1 for DynApproxIdx.Main.snapshot_merge_arrays_ram
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:12:07.229985+00:00
-- url     : https://prove2.me/submissions/52ced508-be46-4d5f-b532-0c6def6146e8

import Definitions.hex_01.hex_90.Def_DynApproxIdx_Main_SnapshotScanArrays

open DynBrooks DynApproxIdx.Main

private def put {w : ℕ} (c : Config w) (loc i : ℕ) (v : BitVec w) : Config w :=
  {c.assign i v with pc:=loc}
private def go {w : ℕ} (c : Config w) (loc : ℕ) : Config w := {c with pc:=loc}
@[simp] private theorem readPut {w : ℕ} (c : Config w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).mem a = if a=i then v else c.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]
@[simp] private theorem readGo {w : ℕ} (c : Config w) (loc a : ℕ) : (go c loc).mem a=c.mem a := rfl
private theorem next {w t : ℕ} {P : Program} {η : ℕ → BitVec w} {c x y : Config w}
    (h : run P η c t=x) (g : step P η x=y) : run P η c (t+1)=y := by
  change (step P η)^[t+1] c=_
  rw [Function.iterate_succ_apply']; change step P η (run P η c t)=y; rw [h]; exact g
private theorem addAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.add i j k)) (v : BitVec w) (hv : c.mem j+c.mem k=v) :
    step P η c = put c (ep+1) i v := by simp [step,hp,h,put,Config.assign,hv]
private theorem subAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.sub i j k)) (v : BitVec w) (hv : c.mem j-c.mem k=v) :
    step P η c = put c (ep+1) i v := by simp [step,hp,h,put,Config.assign,hv]
private theorem branchAt {w i ep label : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.bltz i label)) (v : Bool) (hv : (c.mem i).msb=v) :
    step P η c=go c (if v then label else ep+1) := by cases v <;> simp [step,hp,h,go,hv]
private theorem jumpAt {w ep label : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.jmp label)) : step P η c=go c label := by simp [step,hp,h,go]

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

private theorem loadAt {w i j ep a : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.load i j)) (ha : (c.mem j).toNat=a) (val : BitVec w) (hv : c.mem a=val) :
    step P η c=put c (ep+1) i val := by simp [step,hp,h,put,Config.assign,ha,hv]
private theorem storeAt {w i j ep a : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.store i j)) (ha : (c.mem i).toNat=a) (val : BitVec w) (hv : c.mem j=val) :
    step P η c=put c (ep+1) a val := by simp [step,hp,h,put,Config.assign,ha,hv]

private structure Clear {w : ℕ} (c d : Config w) (a n : ℕ) : Prop where
  mem : ∀ i≥16, d.mem i=if inSpan a n i then 0 else c.mem i
  input : d.input=c.input
  output : d.output=c.output
  coins : d.coinPos=c.coinPos
private theorem clearRefl {w : ℕ} (c : Config w) (a : ℕ) : Clear c c a 0 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro j hj; simp [inSpan]
private theorem clearReg {w a n : ℕ} {c d : Config w} (h : Clear c d a n) (loc i : ℕ) (v : BitVec w) (hi : i < 16) :
    Clear c (put d loc i v) a n := by
  refine ⟨?_,h.input,h.output,h.coins⟩
  intro j hj; simpa [show j ≠ i by omega] using h.mem j hj
private theorem clearGo {w a n : ℕ} {c d : Config w} (h : Clear c d a n) (loc : ℕ) : Clear c (go d loc) a n := ⟨h.mem,h.input,h.output,h.coins⟩
private theorem clearCell {w a n : ℕ} {c d : Config w} (h : Clear c d a n) (loc : ℕ) :
    Clear c (put d loc (a+n) 0) a (n+1) := by
  refine ⟨?_,h.input,h.output,h.coins⟩
  intro j hj; by_cases eq : j=a+n
  · simp [eq,inSpan]
  · have same : inSpan a (n+1) j ↔ inSpan a n j := by unfold inSpan; omega
    simp [eq,h.mem j hj,same]
private theorem clearPrefix {w a n cap : ℕ} {c d : Config w} (h : Clear c d a n) (hc : n ≤ cap) :
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ i≥16, d.mem i=c.mem i ∨ (inSpan a cap i ∧ d.mem i=0) := by
  refine ⟨h.input,h.output,h.coins,?_⟩
  intro i hi; rw [h.mem i hi]
  split
  · rename_i h; exact Or.inr ⟨by unfold inSpan at *; omega,rfl⟩
  · exact Or.inl rfl

private structure Outside {w : ℕ} (c d : Config w) (a n : ℕ) : Prop where
  mem : ∀ i≥16, ¬inSpan a n i → d.mem i=c.mem i
  input : d.input=c.input
  output : d.output=c.output
  coins : d.coinPos=c.coinPos
private theorem outsideRefl {w : ℕ} (c : Config w) (a n : ℕ) : Outside c c a n := ⟨fun _ _ _ => rfl,rfl,rfl,rfl⟩
private theorem outsidePut {w a n : ℕ} {c d : Config w} (h : Outside c d a n) (loc i : ℕ) (v : BitVec w)
    (hi : i < 16 ∨ inSpan a n i) : Outside c (put d loc i v) a n := by
  refine ⟨?_,h.input,h.output,h.coins⟩
  intro j hj outside
  have jn : j ≠ i := by rintro rfl; rcases hi with bad | bad; omega; exact outside bad
  simpa [jn] using h.mem j hj outside
private theorem outsideGo {w a n : ℕ} {c d : Config w} (h : Outside c d a n) (loc : ℕ) : Outside c (go d loc) a n := ⟨h.mem,h.input,h.output,h.coins⟩
private theorem outsidePrefix {w a n : ℕ} {c d : Config w} (h : Outside c d a n) :
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ ∀ i≥16, ¬inSpan a n i → d.mem i=c.mem i :=
  ⟨h.input,h.output,h.coins,h.mem⟩

private theorem tagRange (x : TextScan) : 1 ≤ scanTag (some x) ∧ scanTag (some x) ≤ 3 := by
  cases x with
  | emit _ => simp [scanTag]
  | use b n => cases b <;> simp [scanTag]
private theorem valueHead {w i : ℕ} (c : Config w) (x : TextScan) (h : ScanHeadWords c i (some x)) :
    c.mem (i+1)=BitVec.ofNat w x.value := by cases x <;> exact h.2
private theorem makeHead {w i : ℕ} (c : Config w) (x : TextScan) (ht : c.mem i=BitVec.ofNat w (scanTag (some x)))
    (hv : c.mem (i+1)=BitVec.ofNat w x.value) : ScanHeadWords c i (some x) := by cases x <;> exact ⟨ht,hv⟩
private theorem arrayTail {w a : ℕ} {c : Config w} {x : TextScan} {xs : List TextScan} (h : WordArray c a (TextScan.words (x::xs))) :
    WordArray c (a+2) (TextScan.words xs) := by
  intro i hi
  have op:=h (i+2) (by simp [TextScan.words] at *; omega)
  change c.mem (a+(i+2))=BitVec.ofNat w ((scanTag (some x)::x.value::TextScan.words xs)[(i+1)+1]?.getD 0) at op
  rw [List.getElem?_cons_succ,List.getElem?_cons_succ] at op
  simpa only [show a+(i+2)=a+2+i by omega] using op

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
private theorem arrays : SnapshotScanArraySpec := by
  constructor
  · intro side P entry target link w η c a xs hp h0 h1 ptr count array high width
    change c.mem 0=BitVec.ofNat w 0 at h0
    change c.mem 1=BitVec.ofNat w 1 at h1
    have hfull:=Nat.pow_le_pow_right (by decide : 0 < 2) (show w-1 ≤ w by omega)
    have r0 : run P η c 0=c := rfl
    have f0 : Clear c c a 0 := clearRefl _ _
    cases side with
    | left =>
      simp only [takeScanFront,ScanSide.ptr,ScanSide.tag,Nat.reduceAdd] at link
      simp only [ScanSide.ptr,ScanSide.tag,Nat.reduceAdd]
      cases xs with
      | nil =>
        change c.mem 11=BitVec.ofNat w (a) at ptr
        change c.mem 12=BitVec.ofNat w (([]:List TextScan).length) at count
        simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at count width
        have z0_0 : (0:ℕ) ≠ a := by omega
        have z0_1 : (0:ℕ) ≠ a+1 := by omega
        have z1_0 : (1:ℕ) ≠ a := by omega
        have z1_1 : (1:ℕ) ≠ a+1 := by omega
        have z4_0 : (4:ℕ) ≠ a := by omega
        have z4_1 : (4:ℕ) ≠ a+1 := by omega
        have z5_0 : (5:ℕ) ≠ a := by omega
        have z5_1 : (5:ℕ) ≠ a+1 := by omega
        have z10_0 : (10:ℕ) ≠ a := by omega
        have z10_1 : (10:ℕ) ≠ a+1 := by omega
        have z11_0 : (11:ℕ) ≠ a := by omega
        have z11_1 : (11:ℕ) ≠ a+1 := by omega
        have z12_0 : (12:ℕ) ≠ a := by omega
        have z12_1 : (12:ℕ) ≠ a+1 := by omega
        let c1:=put c (entry+1) 10 ((BitVec.ofNat w (0)-BitVec.ofNat w (1)))
        have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (0)-BitVec.ofNat w (1))) (by rw [count,h1]))
        have f1 : Clear c c1 a 0 := clearReg f0 _ _ _ (by decide)
        let c2:=go c1 (entry+10)
        have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) true (by rw [(show c1.mem 10=(BitVec.ofNat w (0)-BitVec.ofNat w (1)) by simp [c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
        have f2 : Clear c c2 a 0 := clearGo f1 _
        let c3:=put c2 (entry+11) 4 (BitVec.ofNat w (0))
        have r3 : run P η c 3=c3 := next r2 (addAt (ep:=entry+10) rfl (link 10 (by decide)) (BitVec.ofNat w (0)) (by rw [(show c2.mem 0=BitVec.ofNat w (0) by simp [c2,c1,h0,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1])]; simp))
        have f3 : Clear c c3 a 0 := clearReg f2 _ _ _ (by decide)
        let c4:=go c3 target
        have r4 : run P η c 4=c4 := next r3 (jumpAt (ep:=entry+11) rfl (link 11 (by decide)) )
        have f4 : Clear c c4 a 0 := clearGo f3 _
        refine ⟨4,by decide,by decide,?_⟩
        dsimp only [List.isEmpty_cons,List.isEmpty_nil,List.tail_cons,List.tail_nil,ite_true,ite_false]
        rw [r4]
        refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
        · exact ⟨by simp [c4,c3,c2,c1,scanTag,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1],trivial⟩
        · simp [c4,c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]
        · simp [c4,c3,c2,c1,count,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]
        · intro i hi; simp [TextScan.words] at hi
        · exact f4.mem
        · intro i hi hnot
          simp [ScanSide.ptr,ScanSide.tag] at hnot
          simp [c4,c3,c2,c1,show i ≠ a by omega,show i ≠ a+1 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 10 by omega,show i ≠ 11 by omega,show i ≠ 12 by omega]
        · intro j hj
          interval_cases j
          · rw [r0]; exact clearPrefix f0 (by simp)
          · rw [r1]; exact clearPrefix f1 (by simp)
          · rw [r2]; exact clearPrefix f2 (by simp)
          · rw [r3]; exact clearPrefix f3 (by simp)
          · rw [r4]; exact clearPrefix f4 (by simp)
      | cons x xs =>
        change c.mem 11=BitVec.ofNat w (a) at ptr
        change c.mem 12=BitVec.ofNat w ((x::xs).length) at count
        simp only [List.length_cons] at count width
        have x0 : c.mem a=BitVec.ofNat w (scanTag (some x)) := by simpa [TextScan.words] using array 0 (by simp [TextScan.words])
        have x1 : c.mem (a+1)=BitVec.ofNat w x.value := by simpa [TextScan.words] using array 1 (by simp [TextScan.words])
        have z0_0 : (0:ℕ) ≠ a := by omega
        have z0_1 : (0:ℕ) ≠ a+1 := by omega
        have z1_0 : (1:ℕ) ≠ a := by omega
        have z1_1 : (1:ℕ) ≠ a+1 := by omega
        have z4_0 : (4:ℕ) ≠ a := by omega
        have z4_1 : (4:ℕ) ≠ a+1 := by omega
        have z5_0 : (5:ℕ) ≠ a := by omega
        have z5_1 : (5:ℕ) ≠ a+1 := by omega
        have z10_0 : (10:ℕ) ≠ a := by omega
        have z10_1 : (10:ℕ) ≠ a+1 := by omega
        have z11_0 : (11:ℕ) ≠ a := by omega
        have z11_1 : (11:ℕ) ≠ a+1 := by omega
        have z12_0 : (12:ℕ) ≠ a := by omega
        have z12_1 : (12:ℕ) ≠ a+1 := by omega
        let c1:=put c (entry+1) 10 (BitVec.ofNat w (xs.length))
        have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [count,h1]; simpa using BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 (by omega) (by omega)))
        have f1 : Clear c c1 a 0 := clearReg f0 _ _ _ (by decide)
        let c2:=go c1 (entry+2)
        have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=BitVec.ofNat w (xs.length) by simp [c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1])]; rw [show BitVec.ofNat w xs.length=BitVec.ofNat w (xs.length+1)-BitVec.ofNat w 1 by simpa using (BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 (by omega) (by omega)).symm]; exact (smallDiff (w:=w) (xs.length+1) 1 (by omega) (by omega)).trans (by simp)))
        have f2 : Clear c c2 a 0 := clearGo f1 _
        let c3:=put c2 (entry+3) 12 (BitVec.ofNat w (xs.length))
        have r3 : run P η c 3=c3 := next r2 (addAt (ep:=entry+2) rfl (link 2 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [(show c2.mem 10=BitVec.ofNat w (xs.length) by simp [c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]),(show c2.mem 0=BitVec.ofNat w (0) by simp [c2,c1,h0,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1])]; simp))
        have f3 : Clear c c3 a 0 := clearReg f2 _ _ _ (by decide)
        let c4:=put c3 (entry+4) 4 (BitVec.ofNat w (scanTag (some x)))
        have r4 : run P η c 4=c4 := next r3 (loadAt (ep:=entry+3) rfl (link 3 (by decide)) (a:=a) (by rw [(show c3.mem 11=BitVec.ofNat w (a) by simp [c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (scanTag (some x))) (by rw [f3.mem (a) (by omega),if_neg (by unfold inSpan; omega)]; exact x0))
        have f4 : Clear c c4 a 0 := clearReg f3 _ _ _ (by decide)
        let c5:=put c4 (entry+5) (a) (BitVec.ofNat w (0))
        have r5 : run P η c 5=c5 := next r4 (storeAt (ep:=entry+4) rfl (link 4 (by decide)) (a:=a) (by rw [(show c4.mem 11=BitVec.ofNat w (a) by simp [c4,c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (0)) (show c4.mem 0=BitVec.ofNat w (0) by simp [c4,c3,c2,c1,h0,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]))
        have f5 : Clear c c5 a 1 := clearCell f4 _
        let c6:=put c5 (entry+6) 11 (BitVec.ofNat w (a+1))
        have r6 : run P η c 6=c6 := next r5 (addAt (ep:=entry+5) rfl (link 5 (by decide)) (BitVec.ofNat w (a+1)) (by rw [(show c5.mem 11=BitVec.ofNat w (a) by simp [c5,c4,c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]),(show c5.mem 1=BitVec.ofNat w (1) by simp [c5,c4,c3,c2,c1,h1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1])]; simp [BitVec.ofNat_add]))
        have f6 : Clear c c6 a 1 := clearReg f5 _ _ _ (by decide)
        let c7:=put c6 (entry+7) 5 (BitVec.ofNat w (x.value))
        have r7 : run P η c 7=c7 := next r6 (loadAt (ep:=entry+6) rfl (link 6 (by decide)) (a:=a+1) (by rw [(show c6.mem 11=BitVec.ofNat w (a+1) by simp [c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (x.value)) (by rw [f6.mem (a+1) (by omega),if_neg (by unfold inSpan; omega)]; exact x1))
        have f7 : Clear c c7 a 1 := clearReg f6 _ _ _ (by decide)
        let c8:=put c7 (entry+8) (a+1) (BitVec.ofNat w (0))
        have r8 : run P η c 8=c8 := next r7 (storeAt (ep:=entry+7) rfl (link 7 (by decide)) (a:=a+1) (by rw [(show c7.mem 11=BitVec.ofNat w (a+1) by simp [c7,c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (0)) (show c7.mem 0=BitVec.ofNat w (0) by simp [c7,c6,c5,c4,c3,c2,c1,h0,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]))
        have f8 : Clear c c8 a 2 := clearCell f7 _
        let c9:=put c8 (entry+9) 11 (BitVec.ofNat w (a+2))
        have r9 : run P η c 9=c9 := next r8 (addAt (ep:=entry+8) rfl (link 8 (by decide)) (BitVec.ofNat w (a+2)) (by rw [(show c8.mem 11=BitVec.ofNat w (a+1) by simp [c8,c7,c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]),(show c8.mem 1=BitVec.ofNat w (1) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1])]; simp [show a+2=a+1+1 by omega,BitVec.ofNat_add]))
        have f9 : Clear c c9 a 2 := clearReg f8 _ _ _ (by decide)
        let c10:=go c9 target
        have r10 : run P η c 10=c10 := next r9 (jumpAt (ep:=entry+9) rfl (link 9 (by decide)) )
        have f10 : Clear c c10 a 2 := clearGo f9 _
        refine ⟨10,by decide,by decide,?_⟩
        dsimp only [List.isEmpty_cons,List.isEmpty_nil,List.tail_cons,List.tail_nil,ite_true,ite_false]
        rw [r10]
        refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
        · exact makeHead c10 x (by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]) (by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1])
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,count,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z4_0,z4_1,z5_0,z5_1,z10_0,z10_1,z11_0,z11_1,z12_0,z12_1]
        · intro i hi
          rw [f10.mem _ (by omega),if_neg (by unfold inSpan; simp)]
          exact arrayTail array _ hi
        · exact f10.mem
        · intro i hi hnot
          simp [ScanSide.ptr,ScanSide.tag] at hnot
          simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,show i ≠ a by omega,show i ≠ a+1 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 10 by omega,show i ≠ 11 by omega,show i ≠ 12 by omega]
        · intro j hj
          interval_cases j
          · rw [r0]; exact clearPrefix f0 (by simp)
          · rw [r1]; exact clearPrefix f1 (by simp)
          · rw [r2]; exact clearPrefix f2 (by simp)
          · rw [r3]; exact clearPrefix f3 (by simp)
          · rw [r4]; exact clearPrefix f4 (by simp)
          · rw [r5]; exact clearPrefix f5 (by simp)
          · rw [r6]; exact clearPrefix f6 (by simp)
          · rw [r7]; exact clearPrefix f7 (by simp)
          · rw [r8]; exact clearPrefix f8 (by simp)
          · rw [r9]; exact clearPrefix f9 (by simp)
          · rw [r10]; exact clearPrefix f10 (by simp)
    | right =>
      simp only [takeScanFront,ScanSide.ptr,ScanSide.tag,Nat.reduceAdd] at link
      simp only [ScanSide.ptr,ScanSide.tag,Nat.reduceAdd]
      cases xs with
      | nil =>
        change c.mem 13=BitVec.ofNat w (a) at ptr
        change c.mem 14=BitVec.ofNat w (([]:List TextScan).length) at count
        simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at count width
        have z0_0 : (0:ℕ) ≠ a := by omega
        have z0_1 : (0:ℕ) ≠ a+1 := by omega
        have z1_0 : (1:ℕ) ≠ a := by omega
        have z1_1 : (1:ℕ) ≠ a+1 := by omega
        have z6_0 : (6:ℕ) ≠ a := by omega
        have z6_1 : (6:ℕ) ≠ a+1 := by omega
        have z7_0 : (7:ℕ) ≠ a := by omega
        have z7_1 : (7:ℕ) ≠ a+1 := by omega
        have z10_0 : (10:ℕ) ≠ a := by omega
        have z10_1 : (10:ℕ) ≠ a+1 := by omega
        have z13_0 : (13:ℕ) ≠ a := by omega
        have z13_1 : (13:ℕ) ≠ a+1 := by omega
        have z14_0 : (14:ℕ) ≠ a := by omega
        have z14_1 : (14:ℕ) ≠ a+1 := by omega
        let c1:=put c (entry+1) 10 ((BitVec.ofNat w (0)-BitVec.ofNat w (1)))
        have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (0)-BitVec.ofNat w (1))) (by rw [count,h1]))
        have f1 : Clear c c1 a 0 := clearReg f0 _ _ _ (by decide)
        let c2:=go c1 (entry+10)
        have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) true (by rw [(show c1.mem 10=(BitVec.ofNat w (0)-BitVec.ofNat w (1)) by simp [c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
        have f2 : Clear c c2 a 0 := clearGo f1 _
        let c3:=put c2 (entry+11) 6 (BitVec.ofNat w (0))
        have r3 : run P η c 3=c3 := next r2 (addAt (ep:=entry+10) rfl (link 10 (by decide)) (BitVec.ofNat w (0)) (by rw [(show c2.mem 0=BitVec.ofNat w (0) by simp [c2,c1,h0,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1])]; simp))
        have f3 : Clear c c3 a 0 := clearReg f2 _ _ _ (by decide)
        let c4:=go c3 target
        have r4 : run P η c 4=c4 := next r3 (jumpAt (ep:=entry+11) rfl (link 11 (by decide)) )
        have f4 : Clear c c4 a 0 := clearGo f3 _
        refine ⟨4,by decide,by decide,?_⟩
        dsimp only [List.isEmpty_cons,List.isEmpty_nil,List.tail_cons,List.tail_nil,ite_true,ite_false]
        rw [r4]
        refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
        · exact ⟨by simp [c4,c3,c2,c1,scanTag,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1],trivial⟩
        · simp [c4,c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]
        · simp [c4,c3,c2,c1,count,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]
        · intro i hi; simp [TextScan.words] at hi
        · exact f4.mem
        · intro i hi hnot
          simp [ScanSide.ptr,ScanSide.tag] at hnot
          simp [c4,c3,c2,c1,show i ≠ a by omega,show i ≠ a+1 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega,show i ≠ 10 by omega,show i ≠ 13 by omega,show i ≠ 14 by omega]
        · intro j hj
          interval_cases j
          · rw [r0]; exact clearPrefix f0 (by simp)
          · rw [r1]; exact clearPrefix f1 (by simp)
          · rw [r2]; exact clearPrefix f2 (by simp)
          · rw [r3]; exact clearPrefix f3 (by simp)
          · rw [r4]; exact clearPrefix f4 (by simp)
      | cons x xs =>
        change c.mem 13=BitVec.ofNat w (a) at ptr
        change c.mem 14=BitVec.ofNat w ((x::xs).length) at count
        simp only [List.length_cons] at count width
        have x0 : c.mem a=BitVec.ofNat w (scanTag (some x)) := by simpa [TextScan.words] using array 0 (by simp [TextScan.words])
        have x1 : c.mem (a+1)=BitVec.ofNat w x.value := by simpa [TextScan.words] using array 1 (by simp [TextScan.words])
        have z0_0 : (0:ℕ) ≠ a := by omega
        have z0_1 : (0:ℕ) ≠ a+1 := by omega
        have z1_0 : (1:ℕ) ≠ a := by omega
        have z1_1 : (1:ℕ) ≠ a+1 := by omega
        have z6_0 : (6:ℕ) ≠ a := by omega
        have z6_1 : (6:ℕ) ≠ a+1 := by omega
        have z7_0 : (7:ℕ) ≠ a := by omega
        have z7_1 : (7:ℕ) ≠ a+1 := by omega
        have z10_0 : (10:ℕ) ≠ a := by omega
        have z10_1 : (10:ℕ) ≠ a+1 := by omega
        have z13_0 : (13:ℕ) ≠ a := by omega
        have z13_1 : (13:ℕ) ≠ a+1 := by omega
        have z14_0 : (14:ℕ) ≠ a := by omega
        have z14_1 : (14:ℕ) ≠ a+1 := by omega
        let c1:=put c (entry+1) 10 (BitVec.ofNat w (xs.length))
        have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [count,h1]; simpa using BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 (by omega) (by omega)))
        have f1 : Clear c c1 a 0 := clearReg f0 _ _ _ (by decide)
        let c2:=go c1 (entry+2)
        have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=BitVec.ofNat w (xs.length) by simp [c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1])]; rw [show BitVec.ofNat w xs.length=BitVec.ofNat w (xs.length+1)-BitVec.ofNat w 1 by simpa using (BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 (by omega) (by omega)).symm]; exact (smallDiff (w:=w) (xs.length+1) 1 (by omega) (by omega)).trans (by simp)))
        have f2 : Clear c c2 a 0 := clearGo f1 _
        let c3:=put c2 (entry+3) 14 (BitVec.ofNat w (xs.length))
        have r3 : run P η c 3=c3 := next r2 (addAt (ep:=entry+2) rfl (link 2 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [(show c2.mem 10=BitVec.ofNat w (xs.length) by simp [c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]),(show c2.mem 0=BitVec.ofNat w (0) by simp [c2,c1,h0,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1])]; simp))
        have f3 : Clear c c3 a 0 := clearReg f2 _ _ _ (by decide)
        let c4:=put c3 (entry+4) 6 (BitVec.ofNat w (scanTag (some x)))
        have r4 : run P η c 4=c4 := next r3 (loadAt (ep:=entry+3) rfl (link 3 (by decide)) (a:=a) (by rw [(show c3.mem 13=BitVec.ofNat w (a) by simp [c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (scanTag (some x))) (by rw [f3.mem (a) (by omega),if_neg (by unfold inSpan; omega)]; exact x0))
        have f4 : Clear c c4 a 0 := clearReg f3 _ _ _ (by decide)
        let c5:=put c4 (entry+5) (a) (BitVec.ofNat w (0))
        have r5 : run P η c 5=c5 := next r4 (storeAt (ep:=entry+4) rfl (link 4 (by decide)) (a:=a) (by rw [(show c4.mem 13=BitVec.ofNat w (a) by simp [c4,c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (0)) (show c4.mem 0=BitVec.ofNat w (0) by simp [c4,c3,c2,c1,h0,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]))
        have f5 : Clear c c5 a 1 := clearCell f4 _
        let c6:=put c5 (entry+6) 13 (BitVec.ofNat w (a+1))
        have r6 : run P η c 6=c6 := next r5 (addAt (ep:=entry+5) rfl (link 5 (by decide)) (BitVec.ofNat w (a+1)) (by rw [(show c5.mem 13=BitVec.ofNat w (a) by simp [c5,c4,c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]),(show c5.mem 1=BitVec.ofNat w (1) by simp [c5,c4,c3,c2,c1,h1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1])]; simp [BitVec.ofNat_add]))
        have f6 : Clear c c6 a 1 := clearReg f5 _ _ _ (by decide)
        let c7:=put c6 (entry+7) 7 (BitVec.ofNat w (x.value))
        have r7 : run P η c 7=c7 := next r6 (loadAt (ep:=entry+6) rfl (link 6 (by decide)) (a:=a+1) (by rw [(show c6.mem 13=BitVec.ofNat w (a+1) by simp [c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (x.value)) (by rw [f6.mem (a+1) (by omega),if_neg (by unfold inSpan; omega)]; exact x1))
        have f7 : Clear c c7 a 1 := clearReg f6 _ _ _ (by decide)
        let c8:=put c7 (entry+8) (a+1) (BitVec.ofNat w (0))
        have r8 : run P η c 8=c8 := next r7 (storeAt (ep:=entry+7) rfl (link 7 (by decide)) (a:=a+1) (by rw [(show c7.mem 13=BitVec.ofNat w (a+1) by simp [c7,c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (0)) (show c7.mem 0=BitVec.ofNat w (0) by simp [c7,c6,c5,c4,c3,c2,c1,h0,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]))
        have f8 : Clear c c8 a 2 := clearCell f7 _
        let c9:=put c8 (entry+9) 13 (BitVec.ofNat w (a+2))
        have r9 : run P η c 9=c9 := next r8 (addAt (ep:=entry+8) rfl (link 8 (by decide)) (BitVec.ofNat w (a+2)) (by rw [(show c8.mem 13=BitVec.ofNat w (a+1) by simp [c8,c7,c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]),(show c8.mem 1=BitVec.ofNat w (1) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1])]; simp [show a+2=a+1+1 by omega,BitVec.ofNat_add]))
        have f9 : Clear c c9 a 2 := clearReg f8 _ _ _ (by decide)
        let c10:=go c9 target
        have r10 : run P η c 10=c10 := next r9 (jumpAt (ep:=entry+9) rfl (link 9 (by decide)) )
        have f10 : Clear c c10 a 2 := clearGo f9 _
        refine ⟨10,by decide,by decide,?_⟩
        dsimp only [List.isEmpty_cons,List.isEmpty_nil,List.tail_cons,List.tail_nil,ite_true,ite_false]
        rw [r10]
        refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
        · exact makeHead c10 x (by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]) (by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1])
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,ptr,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,count,show a ≠ 0 by omega,z0_0,z0_1,z1_0,z1_1,z6_0,z6_1,z7_0,z7_1,z10_0,z10_1,z13_0,z13_1,z14_0,z14_1]
        · intro i hi
          rw [f10.mem _ (by omega),if_neg (by unfold inSpan; simp)]
          exact arrayTail array _ hi
        · exact f10.mem
        · intro i hi hnot
          simp [ScanSide.ptr,ScanSide.tag] at hnot
          simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,show i ≠ a by omega,show i ≠ a+1 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega,show i ≠ 10 by omega,show i ≠ 13 by omega,show i ≠ 14 by omega]
        · intro j hj
          interval_cases j
          · rw [r0]; exact clearPrefix f0 (by simp)
          · rw [r1]; exact clearPrefix f1 (by simp)
          · rw [r2]; exact clearPrefix f2 (by simp)
          · rw [r3]; exact clearPrefix f3 (by simp)
          · rw [r4]; exact clearPrefix f4 (by simp)
          · rw [r5]; exact clearPrefix f5 (by simp)
          · rw [r6]; exact clearPrefix f6 (by simp)
          · rw [r7]; exact clearPrefix f7 (by simp)
          · rw [r8]; exact clearPrefix f8 (by simp)
          · rw [r9]; exact clearPrefix f9 (by simp)
          · rw [r10]; exact clearPrefix f10 (by simp)
  · intro P entry target link w η c a f hp h1 ptr head high width
    change c.mem 1=BitVec.ofNat w 1 at h1
    have hfull:=Nat.pow_le_pow_right (by decide : 0 < 2) (show w-1 ≤ w by omega)
    have r0 : run P η c 0=c := rfl
    cases f with
    | none =>
      have ht : c.mem 8=BitVec.ofNat w (0) := head.1
      have f0 : Outside c c a 0 := outsideRefl _ _ _
      have z1_0 : (1:ℕ) ≠ a := by omega
      have z1_1 : (1:ℕ) ≠ a+1 := by omega
      have z8_0 : (8:ℕ) ≠ a := by omega
      have z8_1 : (8:ℕ) ≠ a+1 := by omega
      have z9_0 : (9:ℕ) ≠ a := by omega
      have z9_1 : (9:ℕ) ≠ a+1 := by omega
      have z10_0 : (10:ℕ) ≠ a := by omega
      have z10_1 : (10:ℕ) ≠ a+1 := by omega
      have z15_0 : (15:ℕ) ≠ a := by omega
      have z15_1 : (15:ℕ) ≠ a+1 := by omega
      let c1:=put c (entry+1) 10 ((BitVec.ofNat w (0)-BitVec.ofNat w (1)))
      have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (0)-BitVec.ofNat w (1))) (by rw [ht,h1]))
      have f1 : Outside c c1 a 0 := outsidePut f0 _ _ _ (Or.inl (by decide))
      let c2:=go c1 target
      have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) true (by rw [(show c1.mem 10=(BitVec.ofNat w (0)-BitVec.ofNat w (1)) by simp [c1,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1])]; exact (smallDiff (w:=w) (0) 1 (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
      have f2 : Outside c c2 a 0 := outsideGo f1 _
      refine ⟨2,by decide,by decide,?_⟩
      dsimp only [List.isEmpty_cons,List.isEmpty_nil,List.tail_cons,List.tail_nil,ite_true,ite_false]
      rw [r2]
      refine ⟨rfl,?_,?_,?_,?_,?_⟩
      · simp [c2,c1,TextScan.words,ptr,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1]
      · intro i hi; simp [TextScan.words] at hi
      · exact f2.mem
      · intro i hi h10 h15
        simp [c2,c1,h10,h15,show i ≠ a by omega,show i ≠ a+1 by omega]
      · intro j hj
        interval_cases j
        · rw [r0]; exact outsidePrefix f0
        · rw [r1]; exact outsidePrefix f1
        · rw [r2]; exact outsidePrefix f2
    | some x =>
      have ht : c.mem 8=BitVec.ofNat w (scanTag (some x)) := head.1
      have hv : c.mem 9=BitVec.ofNat w x.value := valueHead c x head
      obtain ⟨tagmin,tagmax⟩:=tagRange x
      have f0 : Outside c c a 2 := outsideRefl _ _ _
      have z1_0 : (1:ℕ) ≠ a := by omega
      have z1_1 : (1:ℕ) ≠ a+1 := by omega
      have z8_0 : (8:ℕ) ≠ a := by omega
      have z8_1 : (8:ℕ) ≠ a+1 := by omega
      have z9_0 : (9:ℕ) ≠ a := by omega
      have z9_1 : (9:ℕ) ≠ a+1 := by omega
      have z10_0 : (10:ℕ) ≠ a := by omega
      have z10_1 : (10:ℕ) ≠ a+1 := by omega
      have z15_0 : (15:ℕ) ≠ a := by omega
      have z15_1 : (15:ℕ) ≠ a+1 := by omega
      let c1:=put c (entry+1) 10 ((BitVec.ofNat w (scanTag (some x))-BitVec.ofNat w (1)))
      have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (scanTag (some x))-BitVec.ofNat w (1))) (by rw [ht,h1]))
      have f1 : Outside c c1 a 2 := outsidePut f0 _ _ _ (Or.inl (by decide))
      let c2:=go c1 (entry+2)
      have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (scanTag (some x))-BitVec.ofNat w (1)) by simp [c1,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1])]; exact (smallDiff (w:=w) (scanTag (some x)) 1 (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
      have f2 : Outside c c2 a 2 := outsideGo f1 _
      let c3:=put c2 (entry+3) (a) (BitVec.ofNat w (scanTag (some x)))
      have r3 : run P η c 3=c3 := next r2 (storeAt (ep:=entry+2) rfl (link 2 (by decide)) (a:=a) (by rw [(show c2.mem 15=BitVec.ofNat w (a) by simp [c2,c1,ptr,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (scanTag (some x))) (show c2.mem 8=BitVec.ofNat w (scanTag (some x)) by simp [c2,c1,ht,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1]))
      have f3 : Outside c c3 a 2 := outsidePut f2 _ _ _ (Or.inr (by unfold inSpan; omega))
      let c4:=put c3 (entry+4) 15 (BitVec.ofNat w (a+1))
      have r4 : run P η c 4=c4 := next r3 (addAt (ep:=entry+3) rfl (link 3 (by decide)) (BitVec.ofNat w (a+1)) (by rw [(show c3.mem 15=BitVec.ofNat w (a) by simp [c3,c2,c1,ptr,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1]),(show c3.mem 1=BitVec.ofNat w (1) by simp [c3,c2,c1,h1,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1])]; simp [BitVec.ofNat_add]))
      have f4 : Outside c c4 a 2 := outsidePut f3 _ _ _ (Or.inl (by decide))
      let c5:=put c4 (entry+5) (a+1) (BitVec.ofNat w (x.value))
      have r5 : run P η c 5=c5 := next r4 (storeAt (ep:=entry+4) rfl (link 4 (by decide)) (a:=a+1) (by rw [(show c4.mem 15=BitVec.ofNat w (a+1) by simp [c4,c3,c2,c1,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (BitVec.ofNat w (x.value)) (show c4.mem 9=BitVec.ofNat w (x.value) by simp [c4,c3,c2,c1,hv,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1]))
      have f5 : Outside c c5 a 2 := outsidePut f4 _ _ _ (Or.inr (by unfold inSpan; omega))
      let c6:=put c5 (entry+6) 15 (BitVec.ofNat w (a+2))
      have r6 : run P η c 6=c6 := next r5 (addAt (ep:=entry+5) rfl (link 5 (by decide)) (BitVec.ofNat w (a+2)) (by rw [(show c5.mem 15=BitVec.ofNat w (a+1) by simp [c5,c4,c3,c2,c1,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1]),(show c5.mem 1=BitVec.ofNat w (1) by simp [c5,c4,c3,c2,c1,h1,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1])]; simp [show a+2=a+1+1 by omega,BitVec.ofNat_add]))
      have f6 : Outside c c6 a 2 := outsidePut f5 _ _ _ (Or.inl (by decide))
      let c7:=go c6 target
      have r7 : run P η c 7=c7 := next r6 (jumpAt (ep:=entry+6) rfl (link 6 (by decide)) )
      have f7 : Outside c c7 a 2 := outsideGo f6 _
      refine ⟨7,by decide,by decide,?_⟩
      dsimp only [List.isEmpty_cons,List.isEmpty_nil,List.tail_cons,List.tail_nil,ite_true,ite_false]
      rw [r7]
      refine ⟨rfl,?_,?_,?_,?_,?_⟩
      · simp [c7,c6,c5,c4,c3,c2,c1,TextScan.words,ptr,show a ≠ 0 by omega,z1_0,z1_1,z8_0,z8_1,z9_0,z9_1,z10_0,z10_1,z15_0,z15_1]
      · intro i hi
        have ii : i=0 ∨ i=1 := by simp [TextScan.words] at hi; omega
        rcases ii with rfl | rfl <;> simp [c7,c6,c5,c4,c3,c2,c1,TextScan.words,show a ≠ 15 by omega,show a+1 ≠ 15 by omega,show a ≠ 10 by omega,show a+1 ≠ 10 by omega]
      · exact f7.mem
      · intro i hi h10 h15
        simp [c7,c6,c5,c4,c3,c2,c1,h10,h15,show i ≠ a by omega,show i ≠ a+1 by omega]
      · intro j hj
        interval_cases j
        · rw [r0]; exact outsidePrefix f0
        · rw [r1]; exact outsidePrefix f1
        · rw [r2]; exact outsidePrefix f2
        · rw [r3]; exact outsidePrefix f3
        · rw [r4]; exact outsidePrefix f4
        · rw [r5]; exact outsidePrefix f5
        · rw [r6]; exact outsidePrefix f6
        · rw [r7]; exact outsidePrefix f7

private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega

private theorem congrArray {w a : ℕ} {c d : Config w} {xs : List ℕ} (h : WordArray c a xs)
    (mem : ∀ i, inSpan a xs.length i → d.mem i=c.mem i) : WordArray d a xs := by
  intro i hi; rw [mem _ (by unfold inSpan; omega)]; exact h i hi

private theorem apartNo {a n b m i : ℕ} (h : scanApart a n b m) (ha : inSpan a n i) : ¬inSpan b m i := by
  unfold inSpan scanApart at *; omega

private structure Effect {w : ℕ} (c d : Config w) (a na b nb o : ℕ) (out : List ℕ) : Prop where
  left : ∀i, inSpan a na i → d.mem i=0
  right : ∀i, inSpan b nb i → d.mem i=0
  arr : WordArray d o out
  other : ∀ i≥16, ¬inSpan a na i → ¬inSpan b nb i → ¬inSpan o out.length i → d.mem i=c.mem i

private theorem effectJoin {w a na la b nb lb o : ℕ} {c d z : Config w} {x y : List ℕ}
    (ca : 16 ≤ a) (cb : 16 ≤ b) (co : 16 ≤ o) (ab : scanApart a (na+la) b (nb+lb))
    (ao : scanApart a (na+la) o (x.length+y.length)) (bo : scanApart b (nb+lb) o (x.length+y.length))
    (start : Effect c d a na b nb o x) (tail : Effect d z (a+na) la (b+nb) lb (o+x.length) y) :
    Effect c z a (na+la) b (nb+lb) o (x++y) := by
  unfold scanApart at ab ao bo
  constructor
  · intro j h
    by_cases h0 : inSpan a na j
    · rw [tail.other j (by unfold inSpan at *; omega) (by unfold inSpan at *; omega) (by unfold inSpan at *; omega) (by unfold inSpan at *; omega)]
      exact start.left j h0
    · exact tail.left j (by unfold inSpan at *; omega)
  · intro j h
    by_cases h0 : inSpan b nb j
    · rw [tail.other j (by unfold inSpan at *; omega) (by unfold inSpan at *; omega) (by unfold inSpan at *; omega) (by unfold inSpan at *; omega)]
      exact start.right j h0
    · exact tail.right j (by unfold inSpan at *; omega)
  · intro j hj
    simp only [List.length_append] at hj
    by_cases lt : j < x.length
    · rw [List.getElem?_append_left lt,tail.other (o+j) (by omega) (by unfold inSpan; omega) (by unfold inSpan; omega) (by unfold inSpan; omega)]
      exact start.arr j lt
    · rw [List.getElem?_append_right (by omega),show o+j=o+x.length+(j-x.length) by omega]
      exact tail.arr _ (by omega)
  · intro j hj l r q
    simp only [List.length_append] at q
    rw [tail.other j hj (by unfold inSpan at *; omega) (by unfold inSpan at *; omega) (by unfold inSpan at *; omega),
      start.other j hj (by unfold inSpan at *; omega) (by unfold inSpan at *; omega) (by unfold inSpan at *; omega)]

private structure Growth {w : ℕ} (c d : Config w) (o n : ℕ) : Prop where
  input : d.input=c.input
  output : d.output=c.output
  coins : d.coinPos=c.coinPos
  mem : ∀ i≥16, ¬inSpan o n i → d.mem i=c.mem i ∨ d.mem i=0
private theorem growRefl {w o n:ℕ} (c : Config w) : Growth c c o n := ⟨rfl,rfl,rfl,fun _ _ _ => Or.inl rfl⟩
private theorem growTrans {w o n o' n' : ℕ} {c d z : Config w} (j : ∀ i,inSpan o' n' i → inSpan o n i)
    (h : Growth c d o n) (g : Growth d z o' n') : Growth c z o n := by
  refine ⟨g.input.trans h.input,g.output.trans h.output,g.coins.trans h.coins,?_⟩
  intro i hi outside
  rcases g.mem i hi (fun hh => outside (j i hh)) with eq | zero
  · rw [eq]; exact h.mem i hi outside
  · exact Or.inr zero
private theorem growSpace {w o n : ℕ} {c d : Config w} (h : Growth c d o n) :
    usedCells d ≤ usedCells c+(16+n:ℕ) := by
  let rest:=Finset.range 16 ∪ Finset.Ico o (o+n)
  have sub : {i : ℕ | d.mem i ≠ 0} ⊆ {i : ℕ | c.mem i ≠ 0} ∪ (rest:Set ℕ) := by
    intro j hj
    by_cases low : j < 16
    · exact Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr low)))
    by_cases ho : inSpan o n j
    · exact Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_Ico.mpr ho)))
    rcases h.mem j (by omega) ho with eq | zero
    · exact Or.inl (by change c.mem j ≠ 0; change d.mem j ≠ 0 at hj; rwa [eq] at hj)
    · exact False.elim (hj zero)
  calc
    _ ≤ ({i:ℕ | c.mem i ≠ 0} ∪ (rest:Set ℕ)).encard := Set.encard_mono sub
    _ ≤ usedCells c+(rest:Set ℕ).encard := Set.encard_union_le _ _
    _ ≤ _ := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      have size : rest.card ≤ 16+n := (Finset.card_union_le _ _).trans (by simp)
      exact add_le_add_right (ENat.natCast_le_natCast.mpr size) (usedCells c)

private def Trail {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (t o n : ℕ) :=
  ∀ j ≤ t, Growth c (run P η c j) o n
private theorem runAdd {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (r t : ℕ) :
    run P η c (r+t)=run P η (run P η c r) t := by
  rw [Nat.add_comm r t,run,Function.iterate_add_apply]; rfl
private theorem joinTrail {w r t o n o' n' : ℕ} {P : Program} {η : ℕ → BitVec w} {c d : Config w}
    (hd : run P η c r=d) (h : Trail P η c r o n) (q : Trail P η d t o' n')
    (incl : ∀ i,inSpan o' n' i → inSpan o n i) : Trail P η c (r+t) o n := by
  intro i hi
  by_cases he : i ≤ r
  · exact h i he
  · have g:=h r le_rfl
    rw [hd] at g
    rw [show i=r+(i-r) by omega,runAdd,hd]
    exact growTrans incl g (q _ (by omega))

private abbrev Links (P : Program) (e : ℕ) (Q : Program) := ∀ j < Q.length,P[e+j]?=Q[j]?
private structure Regions (P : Program) (e done : ℕ) : Prop where
  initial : Links P e (takeScanFront .left e (e+24))
  left : Links P (e+12) (takeScanFront .left (e+12) (e+36))
  right : Links P (e+24) (takeScanFront .right (e+24) (e+36))
  decide : Links P (e+36) (scanMergeCode (e+36) (e+74) (e+81) (e+88))
  emitL : Links P (e+74) (emitScanFront (e+12))
  emitR : Links P (e+81) (emitScanFront (e+24))
  drain : Links P (e+88) [.sub 10 12 1,.bltz 10 done,.jmp (e+91)]
  discard : Links P (e+91) (takeScanFront .left (e+91) (e+88))
set_option maxHeartbeats 6000000 in
private theorem regions {P : Program} {e done : ℕ} (h : Links P e (scanMergeArrays e done)) : Regions P e done := by
  have ln (j : ℕ) (hj : j < 103) := h j hj
  constructor
  · intro j hj
    change j < 12 at hj
    interval_cases j
    · exact ln 0 (by decide)
    · exact ln 1 (by decide)
    · exact ln 2 (by decide)
    · exact ln 3 (by decide)
    · exact ln 4 (by decide)
    · exact ln 5 (by decide)
    · exact ln 6 (by decide)
    · exact ln 7 (by decide)
    · exact ln 8 (by decide)
    · exact ln 9 (by decide)
    · exact ln 10 (by decide)
    · exact ln 11 (by decide)
  · intro j hj
    change j < 12 at hj
    interval_cases j
    · exact ln 12 (by decide)
    · exact ln 13 (by decide)
    · exact ln 14 (by decide)
    · exact ln 15 (by decide)
    · exact ln 16 (by decide)
    · exact ln 17 (by decide)
    · exact ln 18 (by decide)
    · exact ln 19 (by decide)
    · exact ln 20 (by decide)
    · exact ln 21 (by decide)
    · exact ln 22 (by decide)
    · exact ln 23 (by decide)
  · intro j hj
    change j < 12 at hj
    interval_cases j
    · exact ln 24 (by decide)
    · exact ln 25 (by decide)
    · exact ln 26 (by decide)
    · exact ln 27 (by decide)
    · exact ln 28 (by decide)
    · exact ln 29 (by decide)
    · exact ln 30 (by decide)
    · exact ln 31 (by decide)
    · exact ln 32 (by decide)
    · exact ln 33 (by decide)
    · exact ln 34 (by decide)
    · exact ln 35 (by decide)
  · intro j hj
    change j < 38 at hj
    interval_cases j
    · exact ln 36 (by decide)
    · exact ln 37 (by decide)
    · exact ln 38 (by decide)
    · exact ln 39 (by decide)
    · exact ln 40 (by decide)
    · exact ln 41 (by decide)
    · exact ln 42 (by decide)
    · exact ln 43 (by decide)
    · exact ln 44 (by decide)
    · exact ln 45 (by decide)
    · exact ln 46 (by decide)
    · exact ln 47 (by decide)
    · exact ln 48 (by decide)
    · exact ln 49 (by decide)
    · exact ln 50 (by decide)
    · exact ln 51 (by decide)
    · exact ln 52 (by decide)
    · exact ln 53 (by decide)
    · exact ln 54 (by decide)
    · exact ln 55 (by decide)
    · exact ln 56 (by decide)
    · exact ln 57 (by decide)
    · exact ln 58 (by decide)
    · exact ln 59 (by decide)
    · exact ln 60 (by decide)
    · exact ln 61 (by decide)
    · exact ln 62 (by decide)
    · exact ln 63 (by decide)
    · exact ln 64 (by decide)
    · exact ln 65 (by decide)
    · exact ln 66 (by decide)
    · exact ln 67 (by decide)
    · exact ln 68 (by decide)
    · exact ln 69 (by decide)
    · exact ln 70 (by decide)
    · exact ln 71 (by decide)
    · exact ln 72 (by decide)
    · exact ln 73 (by decide)
  · intro j hj
    change j < 7 at hj
    interval_cases j
    · exact ln 74 (by decide)
    · exact ln 75 (by decide)
    · exact ln 76 (by decide)
    · exact ln 77 (by decide)
    · exact ln 78 (by decide)
    · exact ln 79 (by decide)
    · exact ln 80 (by decide)
  · intro j hj
    change j < 7 at hj
    interval_cases j
    · exact ln 81 (by decide)
    · exact ln 82 (by decide)
    · exact ln 83 (by decide)
    · exact ln 84 (by decide)
    · exact ln 85 (by decide)
    · exact ln 86 (by decide)
    · exact ln 87 (by decide)
  · intro j hj
    change j < 3 at hj
    interval_cases j
    · exact ln 88 (by decide)
    · exact ln 89 (by decide)
    · exact ln 90 (by decide)
  · intro j hj
    change j < 12 at hj
    interval_cases j
    · exact ln 91 (by decide)
    · exact ln 92 (by decide)
    · exact ln 93 (by decide)
    · exact ln 94 (by decide)
    · exact ln 95 (by decide)
    · exact ln 96 (by decide)
    · exact ln 97 (by decide)
    · exact ln 98 (by decide)
    · exact ln 99 (by decide)
    · exact ln 100 (by decide)
    · exact ln 101 (by decide)
    · exact ln 102 (by decide)
private def consumed (f : List TextScan) := if f.isEmpty then 0 else 2
private theorem accounting (f : List TextScan) : consumed f+2*f.tail.length=2*f.length := by cases f <;> simp [consumed]; omega
private theorem consumedNat (f : List TextScan) : consumed f ≤ 2 := by cases f <;> simp [consumed]

private structure Core {w : ℕ} (c : Config w) (a la b lb o : ℕ) : Prop where
  zero : c.mem 0=0
  one : c.mem 1=1
  two : c.mem 2=BitVec.ofNat w 2
  three : c.mem 3=BitVec.ofNat w 3
  lp : c.mem 11=BitVec.ofNat w a
  lc : c.mem 12=BitVec.ofNat w la
  rp : c.mem 13=BitVec.ofNat w b
  rc : c.mem 14=BitVec.ofNat w lb
  op : c.mem 15=BitVec.ofNat w o

private structure Shape (w a la b lb o cap : ℕ) : Prop where
  aLow : 16 ≤ a
  bLow : 16 ≤ b
  oLow : 16 ≤ o
  aEnd : a+2*la+1 < 2^(w-1)
  bEnd : b+2*lb+1 < 2^(w-1)
  oEnd : o+2*cap+3 < 2^(w-1)
  apartAB : scanApart a (2*la) b (2*lb)
  apartAO : scanApart a (2*la) o (2*cap)
  apartBO : scanApart b (2*lb) o (2*cap)

private theorem shapeStep {w a la b lb o cap na ra nb rb no co : ℕ} (h : Shape w a la b lb o cap)
    (ha : na+2*ra=2*la) (hb : nb+2*rb=2*lb) (hc : no+2*co ≤ 2*cap) : Shape w (a+na) ra (b+nb) rb (o+no) co := by
  obtain ⟨_,_,_,_,_,_,ab,ao,bo⟩:=h
  unfold scanApart at ab ao bo
  constructor <;> first | omega | unfold scanApart; omega

private structure View {w : ℕ} (c : Config w) (a b o : ℕ) (f g : List TextScan) : Prop where
  core : Core c a f.tail.length b g.tail.length o
  left : ScanHeadWords c 4 f.head?
  right : ScanHeadWords c 6 g.head?
  leftArray : WordArray c a (TextScan.words f.tail)
  rightArray : WordArray c b (TextScan.words g.tail)

private structure MergeResult {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (done a b o : ℕ)
    (f g : List TextScan) (t : ℕ) : Prop where
  pc : (run P η c t).pc=done
  core : Core (run P η c t) (a+2*f.tail.length) 0 (b+2*g.tail.length) 0 (o+(TextScan.words (TextScan.merge f g)).length)
  eff : Effect c (run P η c t) a (2*f.tail.length) b (2*g.tail.length) o (TextScan.words (TextScan.merge f g))
  trail : Trail P η c t o (2*(f.length+g.length))
private theorem headSame {w : ℕ} (a : Option TextScan) {c d : Config w} {i : ℕ} (h : ScanHeadWords c i a)
    (h0 : d.mem i=c.mem i) (h1 : d.mem (i+1)=c.mem (i+1)) : ScanHeadWords d i a := by
  cases a with
  | none => exact ⟨h0.trans h.1,trivial⟩
  | some a => cases a <;> exact ⟨h0.trans h.1,h1.trans h.2⟩

private theorem coreSame {w a la b lb o : ℕ} {c d : Config w} (h : Core c a la b lb o)
    (mem : ∀ i, i ∈ ({0,1,2,3,11,12,13,14,15}:Finset ℕ) → d.mem i=c.mem i) : Core d a la b lb o :=
  ⟨(mem _ (by decide)).trans h.zero,(mem _ (by decide)).trans h.one,(mem _ (by decide)).trans h.two,
   (mem _ (by decide)).trans h.three,(mem _ (by decide)).trans h.lp,(mem _ (by decide)).trans h.lc,
   (mem _ (by decide)).trans h.rp,(mem _ (by decide)).trans h.rc,(mem _ (by decide)).trans h.op⟩

private theorem noWords {w : ℕ} (c : Config w) (a : ℕ) : WordArray c a [] := by intro i hi; simp at hi


private theorem pullLeft (hs : SnapshotScanArraySpec) {w e target a b o k cap : ℕ} {P : Program} (η : ℕ → BitVec w) (c : Config w) (f : List TextScan)
    (lk : Links P e (takeScanFront .left e target)) (hp : c.pc=e) (core : Core c a f.length b k o)
    (arr : WordArray c a (TextScan.words f)) (low : 16 ≤ a) (big : a+2*f.length+1 < 2^(w-1)) :
    ∃ t ≤ 10, let d:=run P η c t;
      d.pc=target ∧ Core d (a+consumed f) f.tail.length b k o ∧ ScanHeadWords d 4 f.head? ∧
      WordArray d (a+consumed f) (TextScan.words f.tail) ∧
      (∀ h, ScanHeadWords c 6 h → ScanHeadWords d 6 h) ∧
      Effect c d a (consumed f) b 0 o [] ∧ Trail P η c t o cap := by
  obtain ⟨t,_,ht,hpc,hhd,hp',hc',har,hhigh,hsafe,peak⟩:=hs.1 .left P e target lk w η c a f hp core.zero core.one core.lp core.lc arr low big
  let d:=run P η c t
  change ∀ i≥16, d.mem i=if inSpan a (consumed f) i then 0 else c.mem i at hhigh
  have keep (i:ℕ) (hi:i < 16) (ho:i∉({11, 12, 4, 5, 10}:Finset ℕ)) : d.mem i=c.mem i := hsafe i hi ho
  refine ⟨t,ht,hpc,?_,hhd,har,?_,?_,?_⟩
  · exact ⟨(keep 0 (by decide) (by decide)).trans core.zero,
      (keep 1 (by decide) (by decide)).trans core.one,
      (keep 2 (by decide) (by decide)).trans core.two,
      (keep 3 (by decide) (by decide)).trans core.three,
      hp',
      hc',
      (keep 13 (by decide) (by decide)).trans core.rp,
      (keep 14 (by decide) (by decide)).trans core.rc,
      (keep 15 (by decide) (by decide)).trans core.op⟩
  · intro h hh; exact headSame h hh (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
  · refine ⟨?_,?_,noWords _ _,?_⟩
    · intro i hi; rw [hhigh i (by unfold inSpan at hi; omega),if_pos hi]
    · intro i hi; unfold inSpan at hi; omega
    · intro i hi ha hb _; rw [hhigh i hi,if_neg ha]
  · intro j hj
    obtain ⟨inp,out,co,hm⟩:=peak j hj
    refine ⟨inp,out,co,?_⟩
    intro i hi _
    rcases hm i hi with eq | ⟨_,eq⟩
    · exact Or.inl eq
    · exact Or.inr eq

private theorem pullRight (hs : SnapshotScanArraySpec) {w e target a b o k cap : ℕ} {P : Program} (η : ℕ → BitVec w) (c : Config w) (f : List TextScan)
    (lk : Links P e (takeScanFront .right e target)) (hp : c.pc=e) (core : Core c a k b f.length o)
    (arr : WordArray c b (TextScan.words f)) (low : 16 ≤ b) (big : b+2*f.length+1 < 2^(w-1)) :
    ∃ t ≤ 10, let d:=run P η c t;
      d.pc=target ∧ Core d a k (b+consumed f) f.tail.length o ∧ ScanHeadWords d 6 f.head? ∧
      WordArray d (b+consumed f) (TextScan.words f.tail) ∧
      (∀ h, ScanHeadWords c 4 h → ScanHeadWords d 4 h) ∧
      Effect c d a 0 b (consumed f) o [] ∧ Trail P η c t o cap := by
  obtain ⟨t,_,ht,hpc,hhd,hp',hc',har,hhigh,hsafe,peak⟩:=hs.1 .right P e target lk w η c b f hp core.zero core.one core.rp core.rc arr low big
  let d:=run P η c t
  change ∀ i≥16, d.mem i=if inSpan b (consumed f) i then 0 else c.mem i at hhigh
  have keep (i:ℕ) (hi:i < 16) (ho:i∉({13, 14, 6, 7, 10}:Finset ℕ)) : d.mem i=c.mem i := hsafe i hi ho
  refine ⟨t,ht,hpc,?_,hhd,har,?_,?_,?_⟩
  · exact ⟨(keep 0 (by decide) (by decide)).trans core.zero,
      (keep 1 (by decide) (by decide)).trans core.one,
      (keep 2 (by decide) (by decide)).trans core.two,
      (keep 3 (by decide) (by decide)).trans core.three,
      (keep 11 (by decide) (by decide)).trans core.lp,
      (keep 12 (by decide) (by decide)).trans core.lc,
      hp',
      hc',
      (keep 15 (by decide) (by decide)).trans core.op⟩
  · intro h hh; exact headSame h hh (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
  · refine ⟨?_,?_,noWords _ _,?_⟩
    · intro i hi; unfold inSpan at hi; omega
    · intro i hi; rw [hhigh i (by unfold inSpan at hi; omega),if_pos hi]
    · intro i hi ha hb _; rw [hhigh i hi,if_neg hb]
  · intro j hj
    obtain ⟨inp,out,co,hm⟩:=peak j hj
    refine ⟨inp,out,co,?_⟩
    intro i hi _
    rcases hm i hi with eq | ⟨_,eq⟩
    · exact Or.inl eq
    · exact Or.inr eq

private theorem emit (hs : SnapshotScanArraySpec) {w e target a la b lb o cap : ℕ} {P : Program}
    (η : ℕ → BitVec w) (c : Config w) (q : Option TextScan) (lk : Links P e (emitScanFront target)) (hp : c.pc=e)
    (core : Core c a la b lb o) (head : ScanHeadWords c 8 q) (olo : 16 ≤ o) (big : o+3 < 2^(w-1))
    (enough : (TextScan.words q.toList).length ≤ cap) :
    ∃ t ≤ 7, let d:=run P η c t; let words:=TextScan.words q.toList;
      d.pc=target ∧ Core d a la b lb (o+words.length) ∧
      (∀ h, ScanHeadWords c 4 h → ScanHeadWords d 4 h) ∧
      (∀ h, ScanHeadWords c 6 h → ScanHeadWords d 6 h) ∧
      Effect c d a 0 b 0 o words ∧ Trail P η c t o cap := by
  obtain ⟨t,_,ht,hpc,hptr,harr,hframe,hl,peak⟩:=hs.2 P e target lk w η c o q hp core.one core.op head olo big
  refine ⟨t,ht,hpc,?_,?_,?_,?_,?_⟩
  · exact ⟨(hl 0 (by decide) (by decide) (by decide)).trans core.zero,(hl 1 (by decide) (by decide) (by decide)).trans core.one,
      (hl 2 (by decide) (by decide) (by decide)).trans core.two,(hl 3 (by decide) (by decide) (by decide)).trans core.three,
      (hl 11 (by decide) (by decide) (by decide)).trans core.lp,(hl 12 (by decide) (by decide) (by decide)).trans core.lc,
      (hl 13 (by decide) (by decide) (by decide)).trans core.rp,(hl 14 (by decide) (by decide) (by decide)).trans core.rc,hptr⟩
  · exact fun h hh => headSame h hh (hl _ (by decide) (by decide) (by decide)) (hl _ (by decide) (by decide) (by decide))
  · exact fun h hh => headSame h hh (hl _ (by decide) (by decide) (by decide)) (hl _ (by decide) (by decide) (by decide))
  · exact ⟨fun i hi => by unfold inSpan at hi; omega,fun i hi => by unfold inSpan at hi; omega,harr,fun i hi _ _ => hframe i hi⟩
  · intro j hj
    obtain ⟨inp,out,co,hm⟩:=peak j hj
    exact ⟨inp,out,co,fun i hi ho => Or.inl (hm i hi (by unfold inSpan at *; omega))⟩

private theorem decideAt (hs : SnapshotMergeRAMSpec) {w e l r stop a la b lb o cap : ℕ} {P : Program}
    (η : ℕ → BitVec w) (c : Config w) (f g : Option TextScan) (lk : Links P e (scanMergeCode e l r stop))
    (hp : c.pc=e) (core : Core c a la b lb o) (hf : ScanHeadWords c 4 f) (hg : ScanHeadWords c 6 g)
    (width : 3 < 2^(w-1)) (ff : ScanCountFits w f) (gg : ScanCountFits w g) :
    ∃ t ≤ 20, let d:=run P η c t; ScanDecisionReturn d l r stop (TextScan.decideNext f g) ∧
      Core d a la b lb o ∧ (∀ i≥16,d.mem i=c.mem i) ∧ Trail P η c t o cap := by
  obtain ⟨t,_,ht,ret,peak⟩:=hs.2 P e l r stop lk w η c f g hp core.zero core.one core.two core.three width ff gg hf hg
  obtain ⟨_,_,_,hl,_⟩:=peak t le_rfl
  refine ⟨t,ht,ret,coreSame core ?_,?_,?_⟩
  · intro i hi; apply hl; simp at hi ⊢; omega
  · intro i hi; apply hl; simp; omega
  · intro j hj
    obtain ⟨inp,out,co,hm,_⟩:=peak j hj
    exact ⟨inp,out,co,fun i hi _ => Or.inl (hm _ (by simp; omega))⟩

private theorem eqStreams {w : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w} {t o n : ℕ}
    (T : Trail P η c t o n) : let d:=run P η c t; d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos :=
  ⟨(T t le_rfl).input,(T t le_rfl).output,(T t le_rfl).coins⟩
private theorem kept {w a na b nb o p : ℕ} {c d : Config w} {out source : List ℕ}
    (E : Effect c d a na b nb o out) (src : WordArray c p source) (lo : 16 ≤ p)
    (A : scanApart p source.length a na) (B : scanApart p source.length b nb) (O : scanApart p source.length o out.length) :
    WordArray d p source := congrArray src (fun i hi => E.other i (by unfold inSpan at hi; omega)
      (apartNo A hi) (apartNo B hi) (apartNo O hi))

private theorem keepWrittenOnly {w a b o p cap : ℕ} {c d : Config w} {out source : List ℕ}
    (E : Effect c d a 0 b 0 o out) (src : WordArray c p source) (lo : 16 ≤ p)
    (sep : scanApart p source.length o cap) (capOK : out.length ≤ cap) : WordArray d p source := by
  apply congrArray src
  intro i hi
  apply E.other i (by unfold inSpan at hi; omega) (by unfold inSpan; omega) (by unfold inSpan; omega)
  unfold scanApart at sep; unfold inSpan at *; omega

private theorem usedBound (out : Option TextScan) : (TextScan.words out.toList).length ≤ 2 := by cases out <;> simp [TextScan.words]
private theorem wordCat (x y : List TextScan) : TextScan.words (x++y)=TextScan.words x++TextScan.words y := by simp [TextScan.words]
private theorem traceSame {w : ℕ} {P : Program} {η : ℕ→BitVec w} {r o n : ℕ} {c d : Config w}
    (q : run P η c r=d) : Trail P η c r o n → Growth c d o n := fun h => q ▸ h r le_rfl

private theorem sameEffect {w a la b lb o : ℕ} {c d z : Config w} {out : List ℕ}
    (hi : ∀ i≥16,d.mem i=c.mem i) (h : Effect d z a la b lb o out) : Effect c z a la b lb o out :=
  ⟨h.left,h.right,h.arr,fun i j l r s => (h.other i j l r s).trans (hi i j)⟩
private theorem quietGrowth {w a o n : ℕ} {c d : Config w} (h : Clear c d a 0) : Growth c d o n :=
  ⟨h.input,h.output,h.coins,fun i hi _ => Or.inl (by simpa [show ¬inSpan a 0 i by unfold inSpan; omega] using h.mem i hi)⟩

private theorem gate {w e done a b lb o cap : ℕ} {P : Program} (regs : Regions P e done)
    (η : ℕ → BitVec w) (c : Config w) (f : List TextScan) (hp : c.pc=e+88)
    (core : Core c a f.length b lb o) (width : f.length+1 < 2^(w-1)) :
    ∃ t ≤ 3, let d:=run P η c t; d.pc=(if f.isEmpty then done else e+91) ∧
      Core d a f.length b lb o ∧ (∀ i≥16,d.mem i=c.mem i) ∧ Trail P η c t o cap := by
  have r0 : run P η c 0=c := rfl
  have p0 : Clear c c 0 0 := clearRefl _ _
  let diff:=BitVec.ofNat w f.length-BitVec.ofNat w 1
  let c1:=put c (e+89) 10 diff
  have r1 : run P η c 1=c1 := next r0 (subAt (ep:=e+88) hp (regs.drain 0 (by change 0 < 3; decide)) _ (by rw [core.lc,core.one]; rfl))
  have p1 : Clear c c1 0 0:=clearReg p0 _ _ _ (by decide)
  have hs : diff.msb=decide (f.length < 1) := smallDiff _ _ (by omega) (by omega)
  cases f with
  | nil =>
    let c2:=go c1 done
    have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=e+89) rfl (regs.drain 1 (by change 1 < 3; decide)) true (by simp [c1,hs]))
    have p2 : Clear c c2 0 0:=clearGo p1 _
    refine ⟨2,by decide,?_,?_,?_,?_⟩
    · rw [r2]; rfl
    · rw [r2]; apply coreSame core
      intro i hi; simp at hi; simp [c2,c1,show i ≠ 10 by omega]
    · rw [r2]; intro i hi; simpa [inSpan] using p2.mem i hi
    · intro j hj; interval_cases j
      · exact quietGrowth p0
      · rw [r1]; exact quietGrowth p1
      · rw [r2]; exact quietGrowth p2
  | cons x xs =>
    let c2:=go c1 (e+90)
    have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=e+89) rfl (regs.drain 1 (by change 1 < 3; decide)) false (by simp [c1,hs]))
    have p2 : Clear c c2 0 0:=clearGo p1 _
    let c3:=go c2 (e+91)
    have r3 : run P η c 3=c3 := next r2 (jumpAt (ep:=e+90) rfl (regs.drain 2 (by change 2 < 3; decide)))
    have p3 : Clear c c3 0 0:=clearGo p2 _
    refine ⟨3,le_rfl,?_,?_,?_,?_⟩
    · rw [r3]; rfl
    · rw [r3]; apply coreSame core
      intro i hi; simp at hi; simp [c3,c2,c1,show i ≠ 10 by omega]
    · rw [r3]; intro i hi; simpa [inSpan] using p3.mem i hi
    · intro j hj; interval_cases j
      · exact quietGrowth p0
      · rw [r1]; exact quietGrowth p1
      · rw [r2]; exact quietGrowth p2
      · rw [r3]; exact quietGrowth p3

private theorem drainAll (hs : SnapshotScanArraySpec) {w e done b o cap : ℕ} {P : Program} (regs : Regions P e done)
    (η : ℕ → BitVec w) (f : List TextScan) (c : Config w) (a : ℕ) (hp : c.pc=e+88)
    (core : Core c a f.length b 0 o) (sh : Shape w a f.length b 0 o cap) (arr : WordArray c a (TextScan.words f)) :
    ∃ t ≤ 13*f.length+3, let d:=run P η c t; d.pc=done ∧ Core d (a+2*f.length) 0 b 0 o ∧
      Effect c d a (2*f.length) b 0 o [] ∧ Trail P η c t o (2*cap) := by
  induction f generalizing a c with
  | nil =>
    obtain ⟨j,hj,hpc,C,high,T⟩:=gate (cap:=2*cap) regs η c [] hp core (by have h:=sh.aEnd; simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at h ⊢; omega)
    refine ⟨j,by simpa using hj,hpc,by simpa using C,?_,T⟩
    exact ⟨fun i hi => by unfold inSpan at hi; simp at hi; omega,fun i hi => by unfold inSpan at hi; omega,noWords _ _,fun i hi _ _ _ => high i hi⟩
  | cons x xs ih =>
    obtain ⟨j,hj,jpc,C,high,T⟩:=gate (cap:=2*cap) regs η c (x::xs) hp core (by have := sh.aEnd; omega)
    let c1:=run P η c j
    have a1 : WordArray c1 a (TextScan.words (x::xs)):=congrArray arr (fun i hi => high i (by have := sh.aLow; unfold inSpan at hi; omega))
    obtain ⟨k,hk,kpc,D,_,har,_,E,S⟩:=pullLeft (cap:=2*cap) hs η c1 (x::xs) regs.discard jpc C a1 sh.aLow sh.aEnd
    let c2:=run P η c1 k
    have sh' : Shape w (a+2) xs.length b 0 o cap := by
      have res:=shapeStep (na:=2) (ra:=xs.length) (nb:=0) (rb:=0) (no:=0) (co:=cap) sh (by simp; omega) rfl (by omega)
      simpa only [Nat.add_zero] using res
    obtain ⟨l,hl,lpc,G,J,U⟩:=ih c2 (a+2) kpc D sh' har
    let c3:=run P η c2 l
    have r2 : run P η c (j+k)=c2 := runAdd ..
    have r3 : run P η c (j+k+l)=c3 := by rw [runAdd,r2]
    refine ⟨j+k+l,by simp only [List.length_cons]; omega,?_,?_,?_,?_⟩
    · rw [r3]; exact lpc
    · rw [r3]; simpa only [List.length_cons,show a+2+2*xs.length=a+2*(xs.length+1) by omega] using G
    · rw [r3]
      have ab:=sh.apartAB; have ao:=sh.apartAO; have bo:=sh.apartBO
      have F : Effect c c2 a 2 b 0 o [] := sameEffect high E
      have J' : Effect c2 c3 (a+2) (2*xs.length) (b+0) 0 (o+([]:List ℕ).length) ([]:List ℕ) := by simpa using J
      have K := effectJoin sh.aLow sh.bLow sh.oLow (by unfold scanApart at ab ⊢; simp only [List.length_cons] at ab; omega)
        (by unfold scanApart at ao ⊢; simp only [List.length_cons] at ao; simp; omega)
        (by unfold scanApart at bo ⊢; simp; omega) F J'
      simpa only [List.length_cons,List.nil_append,Nat.add_zero,show 2+2*xs.length=2*(xs.length+1) by omega] using K
    · exact joinTrail r2 (joinTrail (d:=c1) rfl T S (fun _ z => z)) U (fun _ z => z)


set_option linter.unusedSimpArgs false in
private theorem cycleLeft (hs : SnapshotMergeRAMSpec) (ha : SnapshotScanArraySpec) {w e done a b o : ℕ} {P : Program}
    (regions : Regions P e done) (η : ℕ→BitVec w) (c : Config w) (f g u : List TextScan) (head : TextScan) (out : Option TextScan)
    (pc : c.pc=e+36) (V : View c a b o f g) (sh : Shape w a f.tail.length b g.tail.length o (f.length+g.length))
    (ff : ScanCountFits w f.head?) (gg : ScanCountFits w g.head?) (uh : u.head?=(some head)) (ut : u.tail=g.tail)
    (hdec : TextScan.decideNext f.head? g.head?=.takeLeft head out)
    (room : (TextScan.words out.toList).length ≤ 2*(f.length+g.length)) :
    ∃ t ≤ 37, let d:=run P η c t; let words:=TextScan.words out.toList;
      d.pc=e+36 ∧ View d (a+consumed f.tail) b (o+words.length) f.tail u ∧
      Effect c d a (consumed f.tail) b 0 o words ∧ Trail P η c t o (2*(f.length+g.length)) := by
  let words:=TextScan.words out.toList
  have leftSize:=accounting f.tail
  have rightSize:=accounting g.tail
  have ab:=sh.apartAB; have ao:=sh.apartAO; have bo:=sh.apartBO
  have enough : o+3 < 2^(w-1) := by have := sh.oEnd; omega
  obtain ⟨j,hj,ret,C,high,T⟩:=decideAt (cap:=2*(f.length+g.length)) hs η c _ _ regions.decide pc V.core V.left V.right (by omega) ff gg
  rw [hdec] at ret
  let c1:=run P η c j
  obtain ⟨ep,remHead,result⟩:=ret
  have a1 : WordArray c1 a (TextScan.words f.tail):=congrArray V.leftArray (fun i hi => high i (by have := sh.aLow; unfold inSpan at hi; omega))
  have b1 : WordArray c1 b (TextScan.words g.tail):=congrArray V.rightArray (fun i hi => high i (by have := sh.bLow; unfold inSpan at hi; omega))
  obtain ⟨k,hk,kpc,D,keepL,keepR,E,S⟩:=emit ha η c1 out regions.emitL ep C result sh.oLow enough room
  let c2:=run P η c1 k
  have a2 : WordArray c2 a (TextScan.words f.tail):=keepWrittenOnly E a1 sh.aLow (by simpa only [wordsLength] using ao) room
  have b2 : WordArray c2 b (TextScan.words g.tail):=keepWrittenOnly E b1 sh.bLow (by simpa only [wordsLength] using bo) room
  obtain ⟨l,hl,lpc,G,newHead,newArr,keep,F,U⟩:=pullLeft (cap:=0) ha η c2 f.tail regions.left kpc D a2 sh.aLow sh.aEnd
  let c3:=run P η c2 l
  have r2 : run P η c (j+k)=c2 := runAdd ..
  have r3 : run P η c (j+k+l)=c3 := by rw [runAdd,r2]
  have otherHead : ScanHeadWords c3 6 u.head? := by rw [uh]; exact keep _ (keepR _ remHead)
  have otherArr : WordArray c3 b (TextScan.words u.tail) := by
    rw [ut]; apply congrArray b2; intro i hi
    unfold inSpan at hi; rw [wordsLength] at hi
    apply F.other i (by have := sh.bLow; omega) (by unfold inSpan; unfold scanApart at ab; omega)
      (by unfold inSpan; unfold scanApart at ab; omega) (by unfold inSpan; simp)
  have EE : Effect c c2 a 0 b 0 o words:=sameEffect high E
  have FF : Effect c2 c3 (a+0) (consumed f.tail) (b+0) 0 (o+words.length) [] := by simpa only [Nat.add_zero] using F
  have work : words.length ≤ 2*(f.length+g.length):=room
  have eff:=effectJoin sh.aLow sh.bLow sh.oLow
    (by unfold scanApart at ab ⊢; omega) (by unfold scanApart at ao ⊢; simp only [List.length_nil,Nat.add_zero]; omega)
    (by unfold scanApart at bo ⊢; simp only [List.length_nil,Nat.add_zero]; omega) EE FF
  refine ⟨j+k+l,by omega,?_,?_,?_,?_⟩
  · rw [r3]; exact lpc
  · rw [r3]; exact ⟨by simpa only [ut] using G,newHead,otherHead,newArr,otherArr⟩
  · rw [r3]; simpa only [Nat.zero_add,List.append_nil] using eff
  · exact joinTrail r2 (joinTrail (d:=c1) rfl T S (fun _ z=>z)) U (fun i hi => by unfold inSpan at hi; omega)

set_option linter.unusedSimpArgs false in
private theorem cycleRight (hs : SnapshotMergeRAMSpec) (ha : SnapshotScanArraySpec) {w e done a b o : ℕ} {P : Program}
    (regions : Regions P e done) (η : ℕ→BitVec w) (c : Config w) (f g u : List TextScan) (head : Option TextScan) (out : Option TextScan)
    (pc : c.pc=e+36) (V : View c a b o f g) (sh : Shape w a f.tail.length b g.tail.length o (f.length+g.length))
    (ff : ScanCountFits w f.head?) (gg : ScanCountFits w g.head?) (uh : u.head?=head) (ut : u.tail=f.tail)
    (hdec : TextScan.decideNext f.head? g.head?=.takeRight head out)
    (room : (TextScan.words out.toList).length ≤ 2*(f.length+g.length)) :
    ∃ t ≤ 37, let d:=run P η c t; let words:=TextScan.words out.toList;
      d.pc=e+36 ∧ View d a (b+consumed g.tail) (o+words.length) u g.tail ∧
      Effect c d a 0 b (consumed g.tail) o words ∧ Trail P η c t o (2*(f.length+g.length)) := by
  let words:=TextScan.words out.toList
  have leftSize:=accounting f.tail
  have rightSize:=accounting g.tail
  have ab:=sh.apartAB; have ao:=sh.apartAO; have bo:=sh.apartBO
  have enough : o+3 < 2^(w-1) := by have := sh.oEnd; omega
  obtain ⟨j,hj,ret,C,high,T⟩:=decideAt (cap:=2*(f.length+g.length)) hs η c _ _ regions.decide pc V.core V.left V.right (by omega) ff gg
  rw [hdec] at ret
  let c1:=run P η c j
  obtain ⟨ep,remHead,result⟩:=ret
  have a1 : WordArray c1 a (TextScan.words f.tail):=congrArray V.leftArray (fun i hi => high i (by have := sh.aLow; unfold inSpan at hi; omega))
  have b1 : WordArray c1 b (TextScan.words g.tail):=congrArray V.rightArray (fun i hi => high i (by have := sh.bLow; unfold inSpan at hi; omega))
  obtain ⟨k,hk,kpc,D,keepL,keepR,E,S⟩:=emit ha η c1 out regions.emitR ep C result sh.oLow enough room
  let c2:=run P η c1 k
  have a2 : WordArray c2 a (TextScan.words f.tail):=keepWrittenOnly E a1 sh.aLow (by simpa only [wordsLength] using ao) room
  have b2 : WordArray c2 b (TextScan.words g.tail):=keepWrittenOnly E b1 sh.bLow (by simpa only [wordsLength] using bo) room
  obtain ⟨l,hl,lpc,G,newHead,newArr,keep,F,U⟩:=pullRight (cap:=0) ha η c2 g.tail regions.right kpc D b2 sh.bLow sh.bEnd
  let c3:=run P η c2 l
  have r2 : run P η c (j+k)=c2 := runAdd ..
  have r3 : run P η c (j+k+l)=c3 := by rw [runAdd,r2]
  have otherHead : ScanHeadWords c3 4 u.head? := by rw [uh]; exact keep _ (keepL _ remHead)
  have otherArr : WordArray c3 a (TextScan.words u.tail) := by
    rw [ut]; apply congrArray a2; intro i hi
    unfold inSpan at hi; rw [wordsLength] at hi
    apply F.other i (by have := sh.aLow; omega) (by unfold inSpan; unfold scanApart at ab; omega)
      (by unfold inSpan; unfold scanApart at ab; omega) (by unfold inSpan; simp)
  have EE : Effect c c2 a 0 b 0 o words:=sameEffect high E
  have FF : Effect c2 c3 (a+0) 0 (b+0) (consumed g.tail) (o+words.length) [] := by simpa only [Nat.add_zero] using F
  have work : words.length ≤ 2*(f.length+g.length):=room
  have eff:=effectJoin sh.aLow sh.bLow sh.oLow
    (by unfold scanApart at ab ⊢; omega) (by unfold scanApart at ao ⊢; simp only [List.length_nil,Nat.add_zero]; omega)
    (by unfold scanApart at bo ⊢; simp only [List.length_nil,Nat.add_zero]; omega) EE FF
  refine ⟨j+k+l,by omega,?_,?_,?_,?_⟩
  · rw [r3]; exact lpc
  · rw [r3]; exact ⟨by simpa only [ut] using G,otherHead,newHead,otherArr,newArr⟩
  · rw [r3]; simpa only [Nat.zero_add,List.append_nil] using eff
  · exact joinTrail r2 (joinTrail (d:=c1) rfl T S (fun _ z=>z)) U (fun i hi => by unfold inSpan at hi; omega)

private theorem mergeBound (f g : List TextScan) : (TextScan.merge f g).length ≤ f.length+g.length := by
  unfold TextScan.merge
  induction f,g using TextScan.countedMerge.induct with
  | case1 f => simp [TextScan.countedMerge]
  | case2 f x g t out he ih => rw [he] at ih; rw [TextScan.countedMerge,he]; simp_all; omega
  | case3 b n g t out he ih => rw [he] at ih; rw [TextScan.countedMerge,he]; simp_all; omega
  | case4 n f b m g t out he ih => rw [he] at ih; rw [TextScan.countedMerge,he]; simp_all; omega
  | case5 x f b g t out he ih => rw [he] at ih; rw [TextScan.countedMerge,he]; simp_all; omega
  | case6 x f b m g t out he ih => rw [he] at ih; rw [TextScan.countedMerge,he]; cases b <;> simp_all <;> omega
  | case7 n f b m g hm t out he ih => rw [he] at ih; rw [TextScan.countedMerge,if_pos hm,he]; simp_all; omega
  | case8 n f b m g hm t out he ih => rw [he] at ih; rw [TextScan.countedMerge,if_neg hm,he]; simp_all; omega

private theorem facts (w : ℕ) (f g : Option TextScan) (ff : ScanCountFits w f) (gg : ScanCountFits w g) :
    match TextScan.decideNext f g with
    | .done => g=none
    | .takeLeft r _ => f.isSome=true ∧ g.isSome=true ∧ ScanCountFits w (some r)
    | .takeRight l _ => g.isSome=true ∧ l.isSome=f.isSome ∧ ScanCountFits w l := by
  cases g with
  | none => rfl
  | some g =>
    cases g with
    | emit x => exact ⟨rfl,rfl,ff⟩
    | use keep m =>
      change m < 2^(w-1) at gg
      cases f with
      | none => exact ⟨rfl,rfl,trivial⟩
      | some x =>
        cases x with
        | emit x =>
          by_cases h : m=0
          · simp [TextScan.decideNext,h,ScanCountFits]
          · simp [TextScan.decideNext,h,ScanCountFits]; omega
        | use b n =>
          change n < 2^(w-1) at ff
          cases b with
          | false => exact ⟨rfl,rfl,gg⟩
          | true =>
            by_cases h : n ≤ m <;> simp [TextScan.decideNext,h,ScanCountFits] <;> omega

private theorem changedHead (f : List TextScan) (h : Option TextScan) (he : h.isSome=f.head?.isSome) :
    (h.toList++f.tail).head?=h ∧ (h.toList++f.tail).tail=f.tail ∧ (h.toList++f.tail).length=f.length := by
  cases f <;> cases h <;> simp_all

private def Fits (w : ℕ) (f : List TextScan) := ∀x∈f, ScanCountFits w (some x)
private theorem fitsTail {w : ℕ} {f : List TextScan} (h : Fits w f) : Fits w f.tail :=
  fun x hx => h x (List.mem_of_mem_tail hx)
private theorem fitsHead {w : ℕ} {f : List TextScan} (h : Fits w f) : ScanCountFits w f.head? := by
  cases f with
  | nil => trivial
  | cons x xs => exact h x (by simp)
private theorem fitsReplace {w : ℕ} {f : List TextScan} {h : Option TextScan} (hf : Fits w f)
    (hh : ScanCountFits w h) : Fits w (h.toList++f.tail) := by
  intro x hx
  rcases List.mem_append.mp hx with first | tail
  · cases h with
    | none => simp at first
    | some a =>
      have he : x=a := by simpa using first
      subst x
      exact hh
  · exact fitsTail hf x tail

private def Solves {w : ℕ} (P : Program) (η : ℕ→BitVec w) (e done : ℕ) (f g : List TextScan) :=
  ∀ (c : Config w) (a b o : ℕ), c.pc=e+36 → View c a b o f g → Shape w a f.tail.length b g.tail.length o (f.length+g.length) →
    Fits w f → Fits w g → ∃ t ≤ 60*(f.length+g.length)+30, MergeResult P η c done a b o f g t

private theorem carry {w e done a na b nb o : ℕ} {P : Program} {η : ℕ→BitVec w} {c : Config w}
    {f g f' g' : List TextScan} {out : Option TextScan} (sh : Shape w a f.tail.length b g.tail.length o (f.length+g.length))
    (al : na+2*f'.tail.length=2*f.tail.length) (bl : nb+2*g'.tail.length=2*g.tail.length)
    (measure : f'.length+g'.length+1=f.length+g.length) (eq : TextScan.merge f g=out.toList++TextScan.merge f' g')
    (ff : Fits w f') (gg : Fits w g') (ih : Solves P η e done f' g')
    (round : ∃ t ≤ 37, let d:=run P η c t; let words:=TextScan.words out.toList; d.pc=e+36 ∧
      View d (a+na) (b+nb) (o+words.length) f' g' ∧ Effect c d a na b nb o words ∧ Trail P η c t o (2*(f.length+g.length))) :
    ∃ t ≤ 60*(f.length+g.length)+30, MergeResult P η c done a b o f g t := by
  let w0:=TextScan.words out.toList
  let w1:=TextScan.words (TextScan.merge f' g')
  obtain ⟨j,hj,hpc,V,E,T⟩:=round
  let mid:=run P η c j
  have small : w0.length ≤ 2 := usedBound _
  have capOK : w0.length+2*(f'.length+g'.length) ≤ 2*(f.length+g.length) := by omega
  have sh' := shapeStep sh al bl capOK
  obtain ⟨k,hk,Z⟩:=ih mid _ _ _ hpc V sh' ff gg
  have rr : run P η c (j+k)=run P η mid k := runAdd ..
  have finalWords : TextScan.words (TextScan.merge f g)=w0++w1 := by rw [eq,wordCat]
  have wb : w1.length ≤ 2*(f'.length+g'.length) := by rw [show w1=TextScan.words (TextScan.merge f' g') by rfl,wordsLength]; have := mergeBound f' g'; omega
  have ab:=sh.apartAB; have ao:=sh.apartAO; have bo:=sh.apartBO
  dsimp only [w0,w1] at small wb capOK
  have whole:= effectJoin sh.aLow sh.bLow sh.oLow (by rwa [al,bl])
    (by unfold scanApart at ao ⊢; omega) (by unfold scanApart at bo ⊢; omega) E Z.eff
  refine ⟨j+k,by omega,?_⟩
  constructor
  · rw [rr]; exact Z.pc
  · rw [rr,finalWords,List.length_append]
    have heA : a+na+2*f'.tail.length=a+2*f.tail.length := by omega
    have heB : b+nb+2*g'.tail.length=b+2*g.tail.length := by omega
    simpa only [heA,heB,Nat.add_assoc] using Z.core
  · rw [rr,finalWords,←al,←bl]; exact whole
  · exact joinTrail (d:=mid) rfl T Z.trail (fun i hi => by unfold inSpan at *; omega)
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
private theorem solves (hs : SnapshotMergeRAMSpec) (ha : SnapshotScanArraySpec) {w e done : ℕ} {P : Program}
    (regions : Regions P e done) (η : ℕ → BitVec w) (f g : List TextScan) : Solves P η e done f g := by
  generalize he : f.length+g.length=n
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    intro c a b o pc V sh ff gg
    have H:=facts w f.head? g.head? (fitsHead ff) (fitsHead gg)
    have heq:=hs.1 f g
    unfold ScanDecisionEquation at heq
    cases dec : TextScan.decideNext f.head? g.head? with
    | done =>
      rw [dec] at H heq
      have empty : g=[] := by cases g <;> simp_all
      subst g
      have width : 3 < 2^(w-1) := by have := sh.oEnd; omega
      obtain ⟨j,hj,ret,C,hi,T⟩:=decideAt (cap:=2*(f.length+[].length)) hs η c _ _ regions.decide pc V.core V.left V.right width (fitsHead ff) (fitsHead gg)
      rw [dec] at ret
      let c1:=run P η c j
      have ar : WordArray c1 a (TextScan.words f.tail):=congrArray V.leftArray (fun i z => hi i (by have := sh.aLow; unfold inSpan at z; omega))
      obtain ⟨k,hk,kpc,D,E,S⟩:=drainAll ha regions η f.tail c1 a ret C sh ar
      have rr : run P η c (j+k)=run P η c1 k := runAdd ..
      have out : TextScan.merge f []=[] := congrArg Prod.snd heq
      have ft : f.tail.length ≤ f.length := by cases f <;> simp
      refine ⟨j+k,by simp; omega,?_⟩
      constructor
      · rw [rr]; exact kpc
      · rw [rr,out]; simpa [TextScan.words] using D
      · rw [rr,out]; exact sameEffect hi E
      · exact joinTrail (d:=c1) rfl T S (fun _ z=>z)
    | takeLeft r out =>
      rw [dec] at H heq
      obtain ⟨hleft,hright,rfit⟩:=H
      have lf : f.tail.length+1=f.length := by cases f <;> simp_all
      have lg : g.tail.length+1=g.length := by cases g <;> simp_all
      let g':=r::g.tail
      have len : f.tail.length+g'.length+1=f.length+g.length := by change f.tail.length+(g.tail.length+1)+1=_; omega
      have gm : Fits w g' := by
        intro x hx
        rcases List.mem_cons.mp hx with eq | tail
        · exact eq ▸ rfit
        · exact fitsTail gg x tail
      have room : (TextScan.words out.toList).length ≤ 2*(f.length+g.length) := by have :=usedBound out; omega
      have round:=cycleLeft hs ha regions η c f g g' r out pc V sh (fitsHead ff) (fitsHead gg) rfl rfl dec room
      apply carry (na:=consumed f.tail) (nb:=0) sh (accounting f.tail) (by simp [g']) len (congrArg Prod.snd heq) (fitsTail ff) gm
        (ih _ (by omega) _ _ rfl)
      simpa only [Nat.add_zero] using round
    | takeRight l out =>
      rw [dec] at H heq
      obtain ⟨hright,pres,lfit⟩:=H
      have lg : g.tail.length+1=g.length := by cases g <;> simp_all
      let f':=l.toList++f.tail
      obtain ⟨hhead,htail,hlen⟩:=changedHead f l pres
      change f'.head?=l at hhead; change f'.tail=f.tail at htail; change f'.length=f.length at hlen
      have len : f'.length+g.tail.length+1=f.length+g.length := by omega
      have room : (TextScan.words out.toList).length ≤ 2*(f.length+g.length) := by have :=usedBound out; omega
      have round:=cycleRight hs ha regions η c f g f' l out pc V sh (fitsHead ff) (fitsHead gg) hhead htail dec room
      apply carry (na:=0) (nb:=consumed g.tail) sh (by simp [htail]) (accounting g.tail) len (congrArg Prod.snd heq) (fitsReplace ff lfit) (fitsTail gg)
        (ih _ (by omega) _ _ rfl)
      simpa only [Nat.add_zero] using round

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
private theorem merged (hs : SnapshotMergeRAMSpec) (ha : SnapshotScanArraySpec) : SnapshotScanMergeSpec := by
  intro P e done link w η c a b o f g pc h0 h1 h2 h3 h11 h12 h13 h14 h15 af bg fits aLow bLow oLow aEnd bEnd oEnd ab ao bo
  have reg:=regions link
  let cap:=f.length+g.length
  let na:=consumed f
  let nb:=consumed g
  have al : na+2*f.tail.length=2*f.length:=accounting f
  have bl : nb+2*g.tail.length=2*g.length:=accounting g
  have sh : Shape w a f.length b g.length o cap:=⟨aLow,bLow,oLow,aEnd,bEnd,oEnd,ab,ao,bo⟩
  have C : Core c a f.length b g.length o:=⟨h0,h1,h2,h3,h11,h12,h13,h14,h15⟩
  obtain ⟨j,hj,jpc,D,left,restL,_,E,T⟩:=pullLeft (cap:=2*cap) ha η c f reg.initial pc C af aLow aEnd
  let c1:=run P η c j
  have bg1 : WordArray c1 b (TextScan.words g) := by
    apply congrArray bg; intro i hi
    unfold inSpan at hi; rw [wordsLength] at hi
    exact E.other i (by omega) (by unfold inSpan scanApart at *; omega) (by unfold inSpan; omega) (by unfold inSpan; simp)
  obtain ⟨k,hk,kpc,F,right,restR,keepL,G,S⟩:=pullRight (cap:=2*cap) ha η c1 g reg.right jpc D bg1 bLow bEnd
  let c2:=run P η c1 k
  have restL' : WordArray c2 (a+na) (TextScan.words f.tail) := by
    apply congrArray restL; intro i hi
    unfold inSpan at hi; rw [wordsLength] at hi
    exact G.other i (by omega) (by unfold inSpan; omega) (by unfold inSpan scanApart at *; omega) (by unfold inSpan; simp)
  have V : View c2 (a+na) (b+nb) o f g:=⟨F,keepL _ left,right,restL',restR⟩
  have sh' : Shape w (a+na) f.tail.length (b+nb) g.tail.length o cap:=by
    simpa only [Nat.add_zero] using shapeStep (no:=0) (co:=cap) sh al bl (by omega)
  have ff : Fits w f:=fun x hx=>fits x (List.mem_append_left _ hx)
  have gg : Fits w g:=fun x hx=>fits x (List.mem_append_right _ hx)
  obtain ⟨l,hl,M⟩:=solves hs ha reg η f g c2 _ _ _ kpc V sh' ff gg
  have r2 : run P η c (j+k)=c2 := runAdd ..
  have r3 : run P η c (j+k+l)=run P η c2 l := by rw [runAdd,r2]
  let out:=TextScan.words (TextScan.merge f g)
  have outSize : out.length ≤ 2*cap := by change (TextScan.words _).length ≤ _; rw [wordsLength]; have := mergeBound f g; dsimp [cap]; omega
  have G' : Effect c1 c2 (a+na) 0 (b+0) nb (o+([]:List ℕ).length) [] := by simpa only [List.length_nil,Nat.add_zero] using G
  have H := effectJoin aLow bLow oLow (by unfold scanApart at ab ⊢; dsimp [na,nb] at *; omega)
    (by unfold scanApart at ao ⊢; simp; omega) (by unfold scanApart at bo ⊢; simp; omega) E G'
  have H' : Effect c c2 a na b nb o [] := by simpa only [Nat.add_zero,Nat.zero_add,List.nil_append] using H
  have M' : Effect c2 (run P η c2 l) (a+na) (2*f.tail.length) (b+nb) (2*g.tail.length) (o+([]:List ℕ).length) out := by
    simpa only [List.length_nil,Nat.add_zero] using M.eff
  have W := effectJoin aLow bLow oLow (by rwa [al,bl]) (by unfold scanApart at ao ⊢; dsimp only [List.length_nil,Nat.zero_add]; dsimp [cap] at outSize; omega)
    (by unfold scanApart at bo ⊢; dsimp only [List.length_nil,Nat.zero_add]; dsimp [cap] at outSize; omega) H' M'
  have finalEff : Effect c (run P η c2 l) a (2*f.length) b (2*g.length) o out := by
    simpa only [al,bl,List.nil_append] using W
  have startTrail:=joinTrail (d:=c1) rfl T S (fun _ h=>h)
  have wholeTrail:=joinTrail r2 startTrail M.trail (fun _ h=>h)
  dsimp only
  refine ⟨j+k+l,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r3]; exact M.pc
  · rw [r3]; exact finalEff.arr
  · rw [r3]; exact M.core.op
  · rw [r3]; simpa only [Nat.add_assoc,al] using M.core.lp
  · rw [r3]; simpa only [Nat.add_assoc,bl] using M.core.rp
  · rw [r3]; exact M.core.lc
  · rw [r3]; exact M.core.rc
  · rw [r3]; exact fun i h=>h.elim (finalEff.left i) (finalEff.right i)
  · rw [r3]; exact finalEff.other
  · intro j hj
    have z:=wholeTrail j hj
    exact ⟨z.input,z.output,z.coins,growSpace z⟩

theorem solution (hscan : SnapshotMergeRAMSpec) : SnapshotScanArraySpec ∧ SnapshotScanMergeSpec :=
  ⟨arrays,merged hscan arrays⟩
