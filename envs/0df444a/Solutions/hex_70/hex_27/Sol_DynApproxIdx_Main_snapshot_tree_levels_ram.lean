-- Prove2me | solution 1 for DynApproxIdx.Main.snapshot_tree_levels_ram
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:33:40.987279+00:00
-- url     : https://prove2.me/submissions/bf83c014-bd65-4034-bd76-aa2aa662aad5

import Definitions.hex_24.hex_01.Def_DynApproxIdx_Main_SnapshotTreeRAM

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


private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega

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

private theorem wide {w a : ℕ} (h : a < 2^(w-1)) : a < 2^w :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
private theorem natWord {w a : ℕ} (h : a < 2^w) : (BitVec.ofNat w a).toNat=a := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
private theorem oneAt {w i ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.one i)) : step P η c=put c (ep+1) i 1 := by
  simp [step,hp,h,put,Config.assign]
private theorem divAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.udiv i j k)) (val : BitVec w)
    (hv : c.mem j / c.mem k=val) : step P η c=put c (ep+1) i val := by
  simp [step,hp,h,put,Config.assign,hv]
private def Links (P : Program) (e : ℕ) (Q : Program) := ∀ j < Q.length, P[e+j]?=Q[j]?
private theorem middle {P x y z : Program} {e : ℕ} (h : Links P e (x++y++z)) :
    Links P (e+x.length) y := by
  intro i hi
  have hh:=h (x.length+i) (by simp only [List.length_append]; omega)
  rw [List.getElem?_append_left (show x.length+i < (x++y).length by simp; omega),
    List.getElem?_append_right (by omega)] at hh
  simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using hh

private theorem eqMemSpace {w : ℕ} {c d : Config w} (h : c.mem=d.mem) : usedCells c=usedCells d := by
  simp only [usedCells,h]
private theorem addSpace {w : ℕ} {c d : Config w} (fin : Finset ℕ)
    (h : ∀ i∉fin, d.mem i=c.mem i) : usedCells d ≤ usedCells c+(fin.card:ℕ) := by
  have sub : {i:ℕ | d.mem i ≠ 0}⊆ {i:ℕ | c.mem i ≠ 0} ∪ (fin:Set ℕ) := by
    intro i hi
    by_cases h1 : i∈fin
    · exact Or.inr h1
    · left; change c.mem i ≠ 0; change d.mem i ≠ 0 at hi; rwa [h i h1] at hi
  calc
    _ ≤ ({i:ℕ | c.mem i ≠ 0} ∪ (fin:Set ℕ)).encard := Set.encard_mono sub
    _ ≤ _ := by simpa only [usedCells,Set.encard_coe_eq_coe_finsetCard] using
        Set.encard_union_le {i:ℕ | c.mem i ≠ 0} (fin:Set ℕ)
private theorem updatedSpace {w : ℕ} {c d : Config w} {i : ℕ} (h : ∀ a ≠ i, d.mem a=c.mem a) :
    usedCells d ≤ usedCells c+1 := by
  simpa using addSpace {i} (fun a ha => h a (by simpa using ha))
private theorem stepSpace {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) :
    usedCells (step P η c) ≤ usedCells c+1 := by
  have unchanged {d : Config w} (h : d.mem=c.mem) : usedCells d ≤ usedCells c+1 := by
    rw [eqMemSpace h]; exact le_self_add
  cases h:P[c.pc]? with
  | none => exact unchanged (by simp [step,h])
  | some op =>
    cases op with
    | halt => exact unchanged (by simp [step,h])
    | bltz j label => apply unchanged; simp [step,h]; split <;> rfl
    | jmp label => exact unchanged (by simp [step,h])
    | write j => exact unchanged (by simp [step,h])
    | read j =>
      cases hx:c.input with
      | nil => exact unchanged (by simp [step,h,hx])
      | cons x xs =>
        apply updatedSpace (i:=j)
        intro i hi; simp [step,h,hx,Config.assign,Function.update,hi]
    | store i j =>
      apply updatedSpace (i:=(c.mem i).toNat)
      intro a ha; simp [step,h,Config.assign,Function.update,ha]
    | one i | coin i | load i _ | add i _ _ | sub i _ _ | mul i _ _ | udiv i _ _ | umod i _ _ | band i _ _ | bor i _ _ | bxor i _ _ | shl i _ _ | shr i _ _ =>
      apply updatedSpace (i:=i)
      intro a ha
      simp [step,h,Config.assign,Function.update,ha]
private theorem runAdd {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (r t : ℕ) :
    run P η c (r+t)=run P η (run P η c r) t := by
  rw [Nat.add_comm r t,run,Function.iterate_add_apply]; rfl
private theorem runSpace {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (n : ℕ) :
    usedCells (run P η c n) ≤ usedCells c+(n:ℕ) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [runAdd]
    exact (stepSpace P η (run P η c n)).trans (by push_cast; simp only [←add_assoc]; gcongr)
private theorem noWords {w : ℕ} (c : Config w) (a : ℕ) : WordArray c a [] := by intro i hi; simp at hi
private theorem emptySlot {w a s : ℕ} {c : Config w} (hs : 1 ≤ s)
    (h : ∀i < s, c.mem (a+i)=0) : ScanSlot c a s [] := by
  exact ⟨by simpa using hs,by simpa using h 0 (by omega),noWords _ _,fun i _ hi=>h i hi⟩
private theorem emptyIsZero {w a s : ℕ} {c : Config w} (h : ScanSlot c a s []) :
    ∀ i < s, c.mem (a+i)=0 := by
  intro i hi
  cases i with
  | zero => simpa using h.count
  | succ i => exact h.slack _ (by simp) hi
private theorem apartNo {a n b m i : ℕ} (h : scanApart a n b m) (ha : inSpan a n i) :
    ¬inSpan b m i := by unfold scanApart inSpan at *; omega
private theorem apartFlip {a n b m : ℕ} (h : scanApart a n b m) : scanApart b m a n := h.symm
private theorem subSpan {a k n i : ℕ} (sub : inSpan a k i) (h : k ≤ n) : inSpan a n i := by
  unfold inSpan at *; omega
private theorem subsetSize {w a s : ℕ} {c : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    {i : ℕ} (hi : inSpan (a+1) (2*f.length) i) : inSpan a s i := by
  have := h.fits; unfold inSpan at *; omega

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
private theorem twoOnes (w : ℕ) : (1 : BitVec w)+1=BitVec.ofNat w 2 := by change BitVec.ofNat w 1+BitVec.ofNat w 1=BitVec.ofNat w (1+1); rw [BitVec.ofNat_add]
private theorem twoPlusOne (w : ℕ) : BitVec.ofNat w 2+1=BitVec.ofNat w 3 := by change BitVec.ofNat w 2+BitVec.ofNat w 1=BitVec.ofNat w (2+1); rw [BitVec.ofNat_add]
private def Streams {w : ℕ} (a b : Config w) := b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos
private structure PairPre {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c d : Config w) (e a b o : ℕ) (f g : List TextScan) : Prop where
  reach : run P η c 11=d
  pc : d.pc=e+11
  zero : d.mem 0=0
  one : d.mem 1=1
  two : d.mem 2=BitVec.ofNat w 2
  three : d.mem 3=BitVec.ofNat w 3
  ap : d.mem 11=BitVec.ofNat w (a+1)
  an : d.mem 12=BitVec.ofNat w f.length
  bp : d.mem 13=BitVec.ofNat w (b+1)
  bn : d.mem 14=BitVec.ofNat w g.length
  op : d.mem 15=BitVec.ofNat w (o+1)
  mem : ∀ i≥16,d.mem i=(if i=a ∨ i=b then 0 else c.mem i)
  io : ∀ j ≤ 11, Streams c (run P η c j)
private theorem pairPrepare {w e done a b o s : ℕ} {P : Program} (h : Links P e (scanTreePair e done))
    (η : ℕ→BitVec w) (c : Config w) (f g : List TextScan) (hp : c.pc=e)
    (rA : c.mem 16=BitVec.ofNat w a) (rB : c.mem 17=BitVec.ofNat w b) (rO : c.mem 18=BitVec.ofNat w o)
    (ha : 25 ≤ a) (hb : 25 ≤ b) (ho : 25 ≤ o) (aw : a < 2^w) (bw : b < 2^w) (ab : a ≠ b)
    (sf : ScanSlot c a s f) (sg : ScanSlot c b s g) : ∃ d, PairPre P η c d e a b o f g := by
  have aa:=natWord aw; have bb:=natWord bw
  have au:=sf.count; have bu:=sg.count
  have ba : b ≠ a:=Ne.symm ab
  have smallA (i : ℕ) (h : i < 25) : i ≠ a := by omega
  have bigA (i : ℕ) (h : i < 25) : a ≠ i := by omega
  have smallB (i : ℕ) (h : i < 25) : i ≠ b := by omega
  have bigB (i : ℕ) (h : i < 25) : b ≠ i := by omega
  let x1 := put c (e+1) 1 (1)
  have p1 : P[e+0]?=some (.one 1) := h 0 (by change 0 < 122; decide)
  have h1 : run P η c 1=x1 := next (show run P η c 0=c by rfl) (oneAt hp p1)
  let x2 := put x1 (e+2) 0 (0)
  have p2 : P[e+1]?=some (.sub 0 1 1) := h 1 (by change 1 < 122; decide)
  have h2 : run P η c 2=x2 := next h1 (subAt rfl p2 _ (by simp (disch := omega) [x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x3 := put x2 (e+3) 2 (BitVec.ofNat w (2))
  have p3 : P[e+2]?=some (.add 2 1 1) := h 2 (by change 2 < 122; decide)
  have h3 : run P η c 3=x3 := next h2 (addAt rfl p3 _ (by simp (disch := omega) [x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x4 := put x3 (e+4) 3 (BitVec.ofNat w (3))
  have p4 : P[e+3]?=some (.add 3 2 1) := h 3 (by change 3 < 122; decide)
  have h4 : run P η c 4=x4 := next h3 (addAt rfl p4 _ (by simp (disch := omega) [x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x5 := put x4 (e+5) 12 (BitVec.ofNat w (f.length))
  have p5 : P[e+4]?=some (.load 12 16) := h 4 (by change 4 < 122; decide)
  have h5 : run P η c 5=x5 := next h4 (loadAt rfl p5 (a:=a) (by simp (disch := omega) [x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ) _ (by simp (disch := omega) [x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ))
  let x6 := put x5 (e+6) a (0)
  have p6 : P[e+5]?=some (.store 16 0) := h 5 (by change 5 < 122; decide)
  have h6 : run P η c 6=x6 := next h5 (storeAt rfl p6 (a:=a) (by simp (disch := omega) [x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ) _ (by simp (disch := omega) [x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ))
  let x7 := put x6 (e+7) 14 (BitVec.ofNat w (g.length))
  have p7 : P[e+6]?=some (.load 14 17) := h 6 (by change 6 < 122; decide)
  have h7 : run P η c 7=x7 := next h6 (loadAt rfl p7 (a:=b) (by simp (disch := omega) [x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ) _ (by simp (disch := omega) [x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ))
  let x8 := put x7 (e+8) b (0)
  have p8 : P[e+7]?=some (.store 17 0) := h 7 (by change 7 < 122; decide)
  have h8 : run P η c 8=x8 := next h7 (storeAt rfl p8 (a:=b) (by simp (disch := omega) [x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ) _ (by simp (disch := omega) [x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ))
  let x9 := put x8 (e+9) 11 (BitVec.ofNat w (a+1))
  have p9 : P[e+8]?=some (.add 11 16 1) := h 8 (by change 8 < 122; decide)
  have h9 : run P η c 9=x9 := next h8 (addAt rfl p9 _ (by simp (disch := omega) [x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x10 := put x9 (e+10) 13 (BitVec.ofNat w (b+1))
  have p10 : P[e+9]?=some (.add 13 17 1) := h 9 (by change 9 < 122; decide)
  have h10 : run P η c 10=x10 := next h9 (addAt rfl p10 _ (by simp (disch := omega) [x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x11 := put x10 (e+11) 15 (BitVec.ofNat w (o+1))
  have p11 : P[e+10]?=some (.add 15 18 1) := h 10 (by change 10 < 122; decide)
  have h11 : run P η c 11=x11 := next h10 (addAt rfl p11 _ (by simp (disch := omega) [x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  refine ⟨x11,h11,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,smallA,bigA,smallB,bigB,rA,rB,rO,aa,bb,au,bu,ba,ab,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · intro i hi
    simp [x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 11 by omega,show i ≠ 12 by omega,show i ≠ 13 by omega,show i ≠ 14 by omega,show i ≠ 15 by omega]
    split_ifs <;> simp_all
  · intro j hj; interval_cases j
    · exact ⟨rfl,rfl,rfl⟩
    · rw [h1]; exact ⟨rfl,rfl,rfl⟩
    · rw [h2]; exact ⟨rfl,rfl,rfl⟩
    · rw [h3]; exact ⟨rfl,rfl,rfl⟩
    · rw [h4]; exact ⟨rfl,rfl,rfl⟩
    · rw [h5]; exact ⟨rfl,rfl,rfl⟩
    · rw [h6]; exact ⟨rfl,rfl,rfl⟩
    · rw [h7]; exact ⟨rfl,rfl,rfl⟩
    · rw [h8]; exact ⟨rfl,rfl,rfl⟩
    · rw [h9]; exact ⟨rfl,rfl,rfl⟩
    · rw [h10]; exact ⟨rfl,rfl,rfl⟩
    · rw [h11]; exact ⟨rfl,rfl,rfl⟩
private structure PairPost {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c d : Config w) (done o n : ℕ) : Prop where
  reach : run P η c 8=d
  pc : d.pc=done
  zero : d.mem 0=0
  one : d.mem 1=1
  mem : ∀ i≥16, d.mem i=(if i=o then BitVec.ofNat w n else c.mem i)
  io : ∀ j ≤ 8, Streams c (run P η c j)
private theorem halfWord {w n : ℕ} (h : 2*n < 2^w) (h2 : 2 < 2^w) :
    BitVec.ofNat w (2*n) / BitVec.ofNat w 2=BitVec.ofNat w n := by
  apply BitVec.toNat_inj.mp
  simp [BitVec.toNat_udiv,natWord h,natWord h2,natWord (show n < 2^w by omega)]
private theorem pairFinish {w e done o n : ℕ} {P : Program} (h : Links P e (scanTreePair e done))
    (η : ℕ→BitVec w) (c : Config w) (hp : c.pc=e+114) (rO : c.mem 18=BitVec.ofNat w o)
    (pO : c.mem 15=BitVec.ofNat w (o+1+2*n)) (ho : 25 ≤ o) (ow : o+2*n+2 < 2^w) : ∃ d, PairPost P η c d done o n := by
  have oo:=natWord (show o < 2^w by omega)
  have hr:=halfWord (show 2*n < 2^w by omega) (show 2 < 2^w by omega)
  let x1 := put c (e+115) 1 (1)
  have p1 : P[e+114]?=some (.one 1) := h 114 (by change 114 < 122; decide)
  have h1 : run P η c 1=x1 := next (show run P η c 0=c by rfl) (oneAt hp p1)
  let x2 := put x1 (e+116) 0 (0)
  have p2 : P[e+115]?=some (.sub 0 1 1) := h 115 (by change 115 < 122; decide)
  have h2 : run P η c 2=x2 := next h1 (subAt rfl p2 _ (by simp (disch := omega) [x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x3 := put x2 (e+117) 2 (BitVec.ofNat w (2))
  have p3 : P[e+116]?=some (.add 2 1 1) := h 116 (by change 116 < 122; decide)
  have h3 : run P η c 3=x3 := next h2 (addAt rfl p3 _ (by simp (disch := omega) [x2,x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x4 := put x3 (e+118) 10 (BitVec.ofNat w (1+2*n))
  have p4 : P[e+117]?=some (.sub 10 15 18) := h 117 (by change 117 < 122; decide)
  have h4 : run P η c 4=x4 := next h3 (subAt rfl p4 _ (by simp (disch := omega) [x3,x2,x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x5 := put x4 (e+119) 10 (BitVec.ofNat w (2*n))
  have p5 : P[e+118]?=some (.sub 10 10 1) := h 118 (by change 118 < 122; decide)
  have h5 : run P η c 5=x5 := next h4 (subAt rfl p5 _ (by simp (disch := omega) [x4,x3,x2,x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x6 := put x5 (e+120) 10 (BitVec.ofNat w (n))
  have p6 : P[e+119]?=some (.udiv 10 10 2) := h 119 (by change 119 < 122; decide)
  have h6 : run P η c 6=x6 := next h5 (divAt rfl p6 _ (by simp (disch := omega) [x5,x4,x3,x2,x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)))
  let x7 := put x6 (e+121) o (BitVec.ofNat w (n))
  have p7 : P[e+120]?=some (.store 18 10) := h 120 (by change 120 < 122; decide)
  have h7 : run P η c 7=x7 := next h6 (storeAt rfl p7 (a:=o) (by simp (disch := omega) [x6,x5,x4,x3,x2,x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ) _ (by simp (disch := omega) [x6,x5,x4,x3,x2,x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num) ))
  let x8 := go x7 done
  have p8 : P[e+121]?=some (.jmp done) := h 121 (by change 121 < 122; decide)
  have h8 : run P η c 8=x8 := next h7 (jumpAt rfl p8)
  refine ⟨x8,h8,rfl,?_,?_,?_,?_⟩
  · simp (disch := omega) [x8,x7,x6,x5,x4,x3,x2,x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · simp (disch := omega) [x8,x7,x6,x5,x4,x3,x2,x1,rO,pO,oo,hr,BitVec.ofNat_add] <;> (first | exact twoOnes w | exact twoPlusOne w | omega | abel | norm_num)
  · intro i hi
    simp [x8,x7,x6,x5,x4,x3,x2,x1,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 10 by omega]
  · intro j hj; interval_cases j
    · exact ⟨rfl,rfl,rfl⟩
    · rw [h1]; exact ⟨rfl,rfl,rfl⟩
    · rw [h2]; exact ⟨rfl,rfl,rfl⟩
    · rw [h3]; exact ⟨rfl,rfl,rfl⟩
    · rw [h4]; exact ⟨rfl,rfl,rfl⟩
    · rw [h5]; exact ⟨rfl,rfl,rfl⟩
    · rw [h6]; exact ⟨rfl,rfl,rfl⟩
    · rw [h7]; exact ⟨rfl,rfl,rfl⟩
    · rw [h8]; exact ⟨rfl,rfl,rfl⟩

private theorem spend {x y z : ℕ∞} {i j b : ℕ} (h : x ≤ y+(i:ℕ)) (k : y ≤ z+(j:ℕ)) (hb : j+i ≤ b) :
    x ≤ z+(b:ℕ) := calc
  _ ≤ y+(i:ℕ) := h
  _ ≤ (z+(j:ℕ))+(i:ℕ) := by gcongr
  _ ≤ z+(b:ℕ) := by rw [add_assoc,←Nat.cast_add]; gcongr
private theorem streamsTrans {w : ℕ} {a b d : Config w} (h : Streams a b) (g : Streams b d) : Streams a d :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.trans h.2.2⟩
private theorem slotErased {w a s : ℕ} {c z : Config w} {f : List TextScan} (src : ScanSlot c a s f)
    (h : ∀ i < s, z.mem (a+i)=0 ∨ (1+2*f.length ≤ i ∧ z.mem (a+i)=c.mem (a+i))) : ScanSlot z a s [] := by
  apply emptySlot (by have := src.fits; omega)
  intro i hi
  rcases h i hi with zero | ⟨le,eq⟩
  · exact zero
  · exact eq.trans (src.slack _ le hi)
private theorem treePair (hs : SnapshotScanMergeSpec) : SnapshotTreePairSpec := by
  intro P e done h w η c a b o s f g hp ra rb ro ha hb ho aw bw ow ab ao bo sf sg so fits
  have lab:=sf.fits; have lbb:=sg.fits
  have ah : inSpan a s a := by unfold inSpan; omega
  have bh : inSpan b s b := by unfold inSpan; omega
  have oh : inSpan o (2*s) o := by unfold inSpan; omega
  obtain ⟨p,pre⟩:=pairPrepare h η c f g hp ra rb ro ha hb ho (wide (by omega)) (wide (by omega))
    (fun eq=>apartNo ab ah (by rw [eq]; exact bh)) sf sg
  have sites : Links P (e+11) (scanMergeArrays (e+11) (e+114)) :=
    middle (x:=[.one 1,.sub 0 1 1,.add 2 1 1,.add 3 2 1,.load 12 16,.store 16 0,.load 14 17,.store 17 0,.add 11 16 1,.add 13 17 1,.add 15 18 1]) h
  have unchanged (i : ℕ) (hi : 16 ≤ i) (na : i ≠ a) (nb : i ≠ b) : p.mem i=c.mem i := by
    rw [pre.mem _ hi,if_neg (by tauto)]
  have dataA : WordArray p (a+1) (TextScan.words f) := by
    intro i hi; rw [wordsLength] at hi
    have inside : inSpan a s (a+1+i) := by unfold inSpan; omega
    rw [unchanged _ (by omega) (by omega) (fun eq => apartNo ab inside (by rw [eq]; exact bh))]
    exact sf.data i (by rwa [wordsLength])
  have dataB : WordArray p (b+1) (TextScan.words g) := by
    intro i hi; rw [wordsLength] at hi
    have inside : inSpan b s (b+1+i) := by unfold inSpan; omega
    rw [unchanged _ (by omega) (fun eq => apartNo (apartFlip ab) inside (by rw [eq]; exact ah)) (by omega)]
    exact sg.data i (by rwa [wordsLength])
  obtain ⟨m,mt,mp,modata,mop,_,_,_,_,merase,mframe,mtrace⟩:=hs P (e+11) (e+114) sites w η p (a+1) (b+1) (o+1) f g
    pre.pc pre.zero pre.one pre.two pre.three pre.ap pre.an pre.bp pre.bn pre.op dataA dataB fits
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold scanApart at *; omega) (by unfold scanApart at *; omega) (by unfold scanApart at *; omega)
  let d:=run P η p m
  let out:=TextScan.merge f g
  have olen : out.length ≤ f.length+g.length:=mergeBound f g
  have ol : 1+2*out.length ≤ 2*s := by omega
  have low18 (p0 n : ℕ) (h0 : 25 ≤ p0) : ¬inSpan (p0+1) n 18 := by unfold inSpan; omega
  have do18 : d.mem 18=BitVec.ofNat w o := (mframe 18 (by decide)
    (low18 _ _ ha) (low18 _ _ hb) (low18 _ _ ho)).trans ((unchanged 18 (by decide) (by omega) (by omega)).trans ro)
  have outs : (TextScan.words out).length=2*out.length:=wordsLength _
  obtain ⟨z,post⟩:=pairFinish (n:=out.length) h η d mp do18 (by simpa only [wordsLength,out] using mop) ho (wide (by omega))
  have inO {i : ℕ} (h0 : inSpan (o+1) (TextScan.words out).length i) : inSpan o (2*s) i := by
    rw [outs] at h0; unfold inSpan at *; omega
  have full (i : ℕ) (hi : 16 ≤ i) (na : ¬inSpan a s i) (nb : ¬inSpan b s i) (no : ¬inSpan o (2*s) i) :
      z.mem i=c.mem i := by
    rw [post.mem _ hi,if_neg (fun eq=>no (by rw [eq]; exact oh))]
    exact (mframe _ hi (fun hh=>na (subsetSize sf hh)) (fun hh=>nb (subsetSize sg hh)) (fun hh=>no (inO hh))).trans
      (unchanged _ hi (fun eq=>na (by rw [eq]; exact ah)) (fun eq=>nb (by rw [eq]; exact bh)))
  have fromSource (i : ℕ) (hi : 16 ≤ i) (inside : inSpan a s i ∨ inSpan b s i) :
      z.mem i=0 ∨ (i ≠ a ∧ i ≠ b ∧ ¬inSpan (a+1) (2*f.length) i ∧ ¬inSpan (b+1) (2*g.length) i ∧ z.mem i=c.mem i) := by
    have no : ¬inSpan o (2*s) i := inside.elim (apartNo ao) (apartNo bo)
    rw [post.mem _ hi,if_neg (fun eq=>no (by rw [eq]; exact oh))]
    by_cases h0 : inSpan (a+1) (2*f.length) i ∨ inSpan (b+1) (2*g.length) i
    · exact Or.inl (merase _ h0)
    · rw [mframe _ hi (fun hh => h0 (Or.inl hh)) (fun hh=>h0 (Or.inr hh)) (fun hh=>no (inO hh)),pre.mem _ hi]
      split
      · exact Or.inl rfl
      · rename_i hn; exact Or.inr ⟨fun eq=>hn (Or.inl eq),fun eq=>hn (Or.inr eq),fun hh=>h0 (Or.inl hh),fun hh=>h0 (Or.inr hh),rfl⟩
  have za : ScanSlot z a s [] := by
    apply slotErased sf; intro i hi
    have hi0 : inSpan a s (a+i) := by unfold inSpan; omega
    rcases fromSource (a+i) (by omega) (.inl hi0) with zero | ⟨hn,_,outf,_,eq⟩
    · exact Or.inl zero
    · exact Or.inr ⟨by unfold inSpan at outf; omega,eq⟩
  have zb : ScanSlot z b s [] := by
    apply slotErased sg; intro i hi
    have hi0 : inSpan b s (b+i) := by unfold inSpan; omega
    rcases fromSource (b+i) (by omega) (.inr hi0) with zero | ⟨_,hn,_,outg,eq⟩
    · exact Or.inl zero
    · exact Or.inr ⟨by unfold inSpan at outg; omega,eq⟩
  have zo : ScanSlot z o (2*s) out := by
    refine ⟨ol,by simp [post.mem o (by omega : 16 ≤ o)],?_,?_⟩
    · intro i hi; rw [post.mem (o+1+i) (by omega),if_neg (by omega)]; exact modata i hi
    · intro i hi hs'
      have inside : inSpan o (2*s) (o+i) := by unfold inSpan; omega
      have nA:=apartNo (apartFlip ao) inside; have nB:=apartNo (apartFlip bo) inside
      rw [post.mem (o+i) (by omega),if_neg (by omega)]
      rw [mframe (o+i) (by omega) (fun hh=>nA (subsetSize sf hh)) (fun hh=>nB (subsetSize sg hh))
          (by change ¬inSpan (o+1) (TextScan.words out).length _; rw [outs]; unfold inSpan; omega)]
      exact (unchanged _ (by omega) (fun eq=>nA (by rw [eq]; exact ah)) (fun eq=>nB (by rw [eq]; exact bh))).trans (emptyIsZero so _ hs')
  have timeEnd : run P η c (11+m+8)=z := by rw [runAdd,runAdd P η c 11,pre.reach]; exact post.reach
  refine ⟨11+m+8,by omega,?_⟩
  dsimp only
  rw [timeEnd]
  refine ⟨post.pc,post.zero,post.one,za,zb,zo,full,?_⟩
  have pSpace : usedCells p ≤ usedCells c+(11:ℕ) := pre.reach▸runSpace P η c 11
  have dSpace : usedCells d ≤ usedCells c+(27+2*(f.length+g.length):ℕ) :=
    spend (mtrace m (le_refl _)).2.2.2 pSpace (by omega)
  have pio : Streams c p := pre.reach▸(pre.io 11 (le_refl _))
  have dio : Streams c d := streamsTrans pio ⟨(mtrace m (le_refl _)).1,(mtrace m (le_refl _)).2.1,(mtrace m (le_refl _)).2.2.1⟩
  intro j hj
  by_cases first : j ≤ 11
  · obtain ⟨i0,o0,c0⟩:=pre.io j first
    exact ⟨i0,o0,c0,spend (runSpace P η c j) (show usedCells c ≤ usedCells c+(0:ℕ) by simp) (by omega)⟩
  by_cases second : j ≤ 11+m
  · obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (show 11 ≤ j by omega)
    rw [runAdd,pre.reach]; have hh:=mtrace r (by omega)
    have io:=streamsTrans pio ⟨hh.1,hh.2.1,hh.2.2.1⟩
    exact ⟨io.1,io.2.1,io.2.2,spend hh.2.2.2 pSpace (by omega)⟩
  · obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (show 11+m ≤ j by omega)
    rw [runAdd,runAdd P η c 11,pre.reach]
    have io:=streamsTrans dio (post.io r (by omega))
    exact ⟨io.1,io.2.1,io.2.2,spend (runSpace P η d r) dSpace (by omega)⟩

private def Outside {w : ℕ} (c d : Config w) (a b n : ℕ) :=
  ∀ i≥25, ¬inSpan a n i → ¬inSpan b n i → d.mem i=c.mem i
private theorem outRfl {w a b n : ℕ} (c : Config w) : Outside c c a b n := fun _ _ _ _=>rfl
private theorem outFlip {w a b n : ℕ} {c d : Config w} (h : Outside c d a b n) : Outside c d b a n :=
  fun i hi hb ha=>h i hi ha hb
private theorem outTrans {w a b n : ℕ} {c d z : Config w} (h : Outside c d a b n) (g : Outside d z a b n) :
    Outside c z a b n := fun i hi h1 h2=>(g i hi h1 h2).trans (h i hi h1 h2)
private theorem outWeaken {w a b n x y k : ℕ} {c d : Config w} (h : Outside c d a b n)
    (leftIn : ∀ i, inSpan a n i → inSpan x k i) (rightIn : ∀ i, inSpan b n i → inSpan y k i) :
    Outside c d x y k := fun i hi h1 h2=>h i hi (fun hh=>h1 (leftIn _ hh)) (fun hh=>h2 (rightIn _ hh))
private theorem plainOut {w a b n : ℕ} {c d : Config w} (h : ∀ i≥25, d.mem i=c.mem i) : Outside c d a b n :=
  fun i hi _ _=>h i hi
private theorem totalSpace {w a b n : ℕ} {c d : Config w} (h : Outside c d a b n) :
    usedCells d ≤ usedCells c+(25+2*n : ℕ) := by
  let S:=Finset.range 25 ∪ Finset.Ico a (a+n) ∪ Finset.Ico b (b+n)
  have size : S.card ≤ 25+2*n := calc
    _ ≤ (Finset.range 25 ∪ Finset.Ico a (a+n)).card+(Finset.Ico b (b+n)).card := Finset.card_union_le _ _
    _ ≤ (Finset.range 25).card+(Finset.Ico a (a+n)).card+(Finset.Ico b (b+n)).card := by gcongr; exact Finset.card_union_le _ _
    _ = _ := by simp; omega
  apply (addSpace S ?_).trans (add_le_add_right (ENat.natCast_le_natCast.mpr size) (usedCells c))
  intro i hi
  simp only [S,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,not_or] at hi
  exact h i (by omega) hi.1.2 hi.2
private def Trace {w : ℕ} (P : Program) (η : ℕ→BitVec w) (orig c : Config w) (t n : ℕ) :=
  ∀ j ≤ t, Streams c (run P η c j) ∧ usedCells (run P η c j) ≤ usedCells orig+(70+3*n : ℕ)
private theorem joinTrace {w t u n : ℕ} {P : Program} {η : ℕ→BitVec w} {orig c d : Config w}
    (eq : run P η c t=d) (h : Trace P η orig c t n) (g : Trace P η orig d u n) : Trace P η orig c (t+u) n := by
  intro j hj
  by_cases first : j ≤ t
  · exact h j first
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show t ≤ j by omega)
    rw [runAdd,eq]
    obtain ⟨base,space⟩:=g i (by omega)
    exact ⟨streamsTrans (eq▸(h t (by rfl)).1) base,space⟩
private theorem shortTrace {w t n a b : ℕ} {P : Program} {η : ℕ→BitVec w} {orig c : Config w}
    (bound : t ≤ 20) (view : Outside orig c a b n) (io : ∀ j ≤ t, Streams c (run P η c j)) : Trace P η orig c t n := by
  intro j hj
  exact ⟨io j hj,spend (runSpace P η c j) (totalSpace view) (by omega)⟩
private theorem slotCongr {w a s : ℕ} {c d : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ScanSlot d a s f := by
  have fit:=h.fits
  refine ⟨fit,(mem _ (by unfold inSpan; omega)).trans h.count,?_,?_⟩
  · intro j hj; have l:=hj; rw [wordsLength] at l
    exact (mem _ (by unfold inSpan; omega)).trans (h.data _ hj)
  · intro j hj hjs; exact (mem _ (by unfold inSpan; omega)).trans (h.slack _ hj hjs)
private theorem slotBound {a s l i : ℕ} (hj : i < l) : a+i*s+s ≤ a+l*s := by
  have h:=Nat.mul_le_mul_right s (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h; omega
private theorem layerCongr {w a s : ℕ} {c d : Config w} {f : List (List TextScan)} (h : ScanLayer c a s f)
    (mem : ∀ i, inSpan a (f.length*s) i → d.mem i=c.mem i) : ScanLayer d a s f := by
  intro j v hj
  have jl:j < f.length:=(List.getElem?_eq_some_iff.mp hj).1
  apply slotCongr (h j v hj)
  intro i hi
  have := slotBound (a:=a) (s:=s) jl
  exact mem _ (by unfold inSpan at *; omega)
private theorem zeroCongr {w a s : ℕ} {c d : Config w} (h : ZeroRange c a s)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ZeroRange d a s := by
  intro i hi
  exact (mem _ (by unfold inSpan; omega)).trans (h i hi)
private theorem zeroSplit {w a p q : ℕ} {c : Config w} (h : ZeroRange c a (p+q)) :
    ZeroRange c a p ∧ ZeroRange c (a+p) q := by
  constructor
  · intro i hi; exact h i (by omega)
  · intro i hi; simpa only [Nat.add_assoc] using h (p+i) (by omega)
private theorem zeroJoin {w a p q : ℕ} {c : Config w} (h : ZeroRange c a p) (g : ZeroRange c (a+p) q) :
    ZeroRange c a (p+q) := by
  intro i hi
  by_cases hh:i < p
  · exact h _ hh
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show p ≤ i by omega)
    simpa only [Nat.add_assoc] using g j (by omega)
private theorem layerPull {w a s : ℕ} {c : Config w} {f : List TextScan} {fs : List (List TextScan)}
    (h : ScanLayer c a s (f::fs)) : ScanSlot c a s f ∧ ScanLayer c (a+s) s fs := by
  constructor
  · simpa only [zero_mul,Nat.add_zero] using h 0 f rfl
  · intro i g hg
    simpa only [Nat.succ_mul, Nat.add_right_comm a s, Nat.add_assoc, Nat.add_comm s (i*s)] using
      h (i+1) g (by simpa only [List.getElem?_cons_succ] using hg)
private theorem layerPush {w a s : ℕ} {c : Config w} {f : List TextScan} {fs : List (List TextScan)}
    (h : ScanSlot c a s f) (g : ScanLayer c (a+s) s fs) : ScanLayer c a s (f::fs) := by
  intro i v hv
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hv
    simpa only [zero_mul,Nat.add_zero,hv] using h
  | succ i =>
    obtain hh:=g i v (by simpa only [List.getElem?_cons_succ] using hv)
    simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_comm s (i*s)] using hh
private def AllFit (w : ℕ) (f : List TextScan) := ∀x∈f, ScanCountFits w (some x)
private theorem mergeFit {w : ℕ} (f g : List TextScan) : AllFit w f → AllFit w g → AllFit w (TextScan.merge f g) := by
  unfold TextScan.merge
  induction f,g using TextScan.countedMerge.induct with
  | case1 f => simp [TextScan.countedMerge,AllFit]
  | case2 f x g t out eq ih =>
    rw [eq] at ih
    simpa [TextScan.countedMerge,eq,AllFit,ScanCountFits] using ih
  | case3 b n g t out eq ih =>
    rw [eq] at ih
    simp [TextScan.countedMerge,eq,AllFit,ScanCountFits] at *
    tauto
  | case4 n f b m g t out eq ih =>
    rw [eq] at ih
    simp [TextScan.countedMerge,eq,AllFit,ScanCountFits] at *
    tauto
  | case5 x f b g t out eq ih =>
    rw [eq] at ih
    simp [TextScan.countedMerge,eq,AllFit,ScanCountFits] at *
    tauto
  | case6 x f b m g t out eq ih =>
    rw [eq] at ih
    cases b <;> simp [TextScan.countedMerge,eq,AllFit,ScanCountFits] at * <;> intros <;> apply ih <;> (first | assumption | omega | tauto)
  | case7 n f b m g hm t out eq ih =>
    rw [eq] at ih
    simp [TextScan.countedMerge,hm,eq,AllFit,ScanCountFits] at *
    intros; constructor <;> first | assumption | (apply ih <;> (first | assumption | omega | tauto))
  | case8 n f b m g hm t out eq ih =>
    rw [eq] at ih
    simp [TextScan.countedMerge,hm,eq,AllFit,ScanCountFits] at *
    intros; constructor <;> first | assumption | (apply ih <;> (first | assumption | omega | tauto))

private structure Header {w : ℕ} (c : Config w) (a b s n : ℕ) : Prop where
  width : c.mem 20=BitVec.ofNat w s
  size : c.mem 21=BitVec.ofNat w n
  src : c.mem 22=BitVec.ofNat w a
  dst : c.mem 23=BitVec.ofNat w b
private structure Basic {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c d : Config w) (t target : ℕ) : Prop where
  run : run P η c t=d
  pc : d.pc=target
  high : ∀ i≥25, d.mem i=c.mem i
  io : ∀ j ≤ t, Streams c (DynBrooks.run P η c j)
private theorem levelGate {w e done a b s n : ℕ} {P : Program} (h : Links P e (scanTreeLevels e done))
    (η : ℕ→BitVec w) (c : Config w) (r : Header c a b s n)
    (hp : c.pc=e) (sw : s < 2^(w-1)) (nw : n < 2^(w-1)) :
    ∃ d, Basic P η c d 5 (if s < n then e+6 else done) ∧ Header d a b s n ∧ d.mem 0=0 ∧ d.mem 1=1 ∧ (s < n → d.mem 19=0) := by
  obtain ⟨hw,hz,ha,hb⟩:=r
  let x1 := put c (e+1) 1 (1)
  have pc0 : P[e+0]?=some (.one 1) := h 0 (by change 0 < 140; decide)
  have h1 : run P η c 1=x1 := next (show run P η c 0=c by rfl) (oneAt hp pc0)
  let x2 := put x1 (e+2) 0 (0)
  have pc1 : P[e+1]?=some (.sub 0 1 1) := h 1 (by change 1 < 140; decide)
  have h2 : run P η c 2=x2 := next h1 (subAt rfl pc1 _ (by simp [x1,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x3 := put x2 (e+3) 24 (BitVec.ofNat w s-BitVec.ofNat w n)
  have pc2 : P[e+2]?=some (.sub 24 20 21) := h 2 (by change 2 < 140; decide)
  have h3 : run P η c 3=x3 := next h2 (subAt rfl pc2 _ (by simp [x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  by_cases hh : s < n
  · rw [if_pos hh]
    have sign : ((BitVec.ofNat w s)-(BitVec.ofNat w n)).msb=true := by rw [smallDiff _ _ sw nw]; simp [hh]
    let x4a := go x3 (e+5)
    have pc3a : P[e+3]?=some (.bltz 24 (e+5)) := h 3 (by change 3 < 140; decide)
    have h4a : run P η c 4=x4a := by
      have stepEq:=branchAt (c:=x3) (η:=η) (ep:=e+3) rfl pc3a true (by simpa [x3,x2,x1] using sign)
      rw [if_pos (show true=true by rfl)] at stepEq
      exact next h3 stepEq
    let x5a := put x4a (e+6) 19 (0)
    have pc5a : P[e+5]?=some (.add 19 0 0) := h 5 (by change 5 < 140; decide)
    have h5a : run P η c 5=x5a := next h4a (addAt rfl pc5a _ (by simp [x4a,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
    refine ⟨x5a,⟨h5a,rfl,?_,?_⟩,?_,?_,?_,?_⟩
    · intro i hi; simp [x5a,x4a,x3,x2,x1,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 19 by omega,show i ≠ 24 by omega]
    · intro j hj; interval_cases j
      · exact ⟨rfl,rfl,rfl⟩
      · rw [h1]; exact ⟨rfl,rfl,rfl⟩
      · rw [h2]; exact ⟨rfl,rfl,rfl⟩
      · rw [h3]; exact ⟨rfl,rfl,rfl⟩
      · rw [h4a]; exact ⟨rfl,rfl,rfl⟩
      · rw [h5a]; exact ⟨rfl,rfl,rfl⟩
    · constructor <;> simp [x5a,x4a,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,two_mul]
    · simp [x5a,x4a,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
    · simp [x5a,x4a,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
    · simp [x5a,x4a,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
  · rw [if_neg hh]
    have sign : ((BitVec.ofNat w s)-(BitVec.ofNat w n)).msb=false := by rw [smallDiff _ _ sw nw]; simp [hh]
    let x4b := go x3 (e+4)
    have pc3b : P[e+3]?=some (.bltz 24 (e+5)) := h 3 (by change 3 < 140; decide)
    have h4b : run P η c 4=x4b := by
      have stepEq:=branchAt (c:=x3) (η:=η) (ep:=e+3) rfl pc3b false (by simpa [x3,x2,x1] using sign)
      rw [if_neg (show false ≠ true by decide)] at stepEq
      exact next h3 stepEq
    let x5b := go x4b (done)
    have pc4b : P[e+4]?=some (.jmp done) := h 4 (by change 4 < 140; decide)
    have h5b : run P η c 5=x5b := next h4b (jumpAt rfl pc4b)
    refine ⟨x5b,⟨h5b,rfl,?_,?_⟩,?_,?_,?_,?_⟩
    · intro i hi; simp [x5b,x4b,x3,x2,x1,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 19 by omega,show i ≠ 24 by omega]
    · intro j hj; interval_cases j
      · exact ⟨rfl,rfl,rfl⟩
      · rw [h1]; exact ⟨rfl,rfl,rfl⟩
      · rw [h2]; exact ⟨rfl,rfl,rfl⟩
      · rw [h3]; exact ⟨rfl,rfl,rfl⟩
      · rw [h4b]; exact ⟨rfl,rfl,rfl⟩
      · rw [h5b]; exact ⟨rfl,rfl,rfl⟩
    · constructor <;> simp [x5b,x4b,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,two_mul]
    · simp [x5b,x4b,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
    · simp [x5b,x4b,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
    · simp [x5b,x4b,x3,x2,x1,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
private theorem pairArgs {w e done a b s n off : ℕ} {P : Program} (h : Links P e (scanTreeLevels e done))
    (η : ℕ→BitVec w) (c : Config w) (r : Header c a b s n)
    (hp : c.pc=e+6) (hoff : c.mem 19=BitVec.ofNat w off) :
    ∃ d, Basic P η c d 3 (e+9) ∧ Header d a b s n ∧ d.mem 16=BitVec.ofNat w (a+off) ∧ d.mem 17=BitVec.ofNat w (a+off+s) ∧ d.mem 18=BitVec.ofNat w (b+off) ∧ d.mem 19=c.mem 19 := by
  obtain ⟨hw,hz,ha,hb⟩:=r
  let x1 := put c (e+7) 16 (BitVec.ofNat w (a+off))
  have pc6 : P[e+6]?=some (.add 16 22 19) := h 6 (by change 6 < 140; decide)
  have h1 : run P η c 1=x1 := next (show run P η c 0=c by rfl) (addAt hp pc6 _ (by simp [hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x2 := put x1 (e+8) 17 (BitVec.ofNat w (a+off+s))
  have pc7 : P[e+7]?=some (.add 17 16 20) := h 7 (by change 7 < 140; decide)
  have h2 : run P η c 2=x2 := next h1 (addAt rfl pc7 _ (by simp [x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x3 := put x2 (e+9) 18 (BitVec.ofNat w (b+off))
  have pc8 : P[e+8]?=some (.add 18 23 19) := h 8 (by change 8 < 140; decide)
  have h3 : run P η c 3=x3 := next h2 (addAt rfl pc8 _ (by simp [x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  refine ⟨x3,⟨h3,rfl,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i hi; simp [x3,x2,x1,show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 18 by omega]
  · intro j hj; interval_cases j
    · exact ⟨rfl,rfl,rfl⟩
    · rw [h1]; exact ⟨rfl,rfl,rfl⟩
    · rw [h2]; exact ⟨rfl,rfl,rfl⟩
    · rw [h3]; exact ⟨rfl,rfl,rfl⟩
  · constructor <;> simp [x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul]
  · simp [x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
  · simp [x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
  · simp [x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
  · simp [x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
private theorem nodeNext {w e done a b s n off : ℕ} {P : Program} (h : Links P e (scanTreeLevels e done))
    (η : ℕ→BitVec w) (c : Config w) (r : Header c a b s n)
    (hp : c.pc=e+131) (hoff : c.mem 19=BitVec.ofNat w off) (sw : off+2*s < 2^(w-1)) (nw : n < 2^(w-1)) :
    ∃ d, Basic P η c d 4 (if off+2*s < n then e+6 else e+135) ∧ Header d a b s n ∧ d.mem 19=BitVec.ofNat w (off+2*s) ∧ d.mem 0=c.mem 0 := by
  obtain ⟨hw,hz,ha,hb⟩:=r
  let x1 := put c (e+132) 19 (BitVec.ofNat w (off+s))
  have pc131 : P[e+131]?=some (.add 19 19 20) := h 131 (by change 131 < 140; decide)
  have h1 : run P η c 1=x1 := next (show run P η c 0=c by rfl) (addAt hp pc131 _ (by simp [hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x2 := put x1 (e+133) 19 (BitVec.ofNat w (off+2*s))
  have pc132 : P[e+132]?=some (.add 19 19 20) := h 132 (by change 132 < 140; decide)
  have h2 : run P η c 2=x2 := next h1 (addAt rfl pc132 _ (by simp [x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x3 := put x2 (e+134) 24 (BitVec.ofNat w (off+2*s)-BitVec.ofNat w n)
  have pc133 : P[e+133]?=some (.sub 24 19 21) := h 133 (by change 133 < 140; decide)
  have h3 : run P η c 3=x3 := next h2 (subAt rfl pc133 _ (by simp [x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  by_cases hh : off+2*s < n
  · rw [if_pos hh]
    have sign : ((BitVec.ofNat w (off+2*s))-(BitVec.ofNat w n)).msb=true := by rw [smallDiff _ _ sw nw]; simp [hh]
    let x4a := go x3 (e+6)
    have pc134a : P[e+134]?=some (.bltz 24 (e+6)) := h 134 (by change 134 < 140; decide)
    have h4a : run P η c 4=x4a := by
      have stepEq:=branchAt (c:=x3) (η:=η) (ep:=e+134) rfl pc134a true (by simpa [x3,x2,x1] using sign)
      rw [if_pos (show true=true by rfl)] at stepEq
      exact next h3 stepEq
    refine ⟨x4a,⟨h4a,rfl,?_,?_⟩,?_,?_,?_⟩
    · intro i hi; simp [x4a,x3,x2,x1,show i ≠ 19 by omega,show i ≠ 24 by omega]
    · intro j hj; interval_cases j
      · exact ⟨rfl,rfl,rfl⟩
      · rw [h1]; exact ⟨rfl,rfl,rfl⟩
      · rw [h2]; exact ⟨rfl,rfl,rfl⟩
      · rw [h3]; exact ⟨rfl,rfl,rfl⟩
      · rw [h4a]; exact ⟨rfl,rfl,rfl⟩
    · constructor <;> simp [x4a,x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul]
    · simp [x4a,x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
    · simp [x4a,x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
  · rw [if_neg hh]
    have sign : ((BitVec.ofNat w (off+2*s))-(BitVec.ofNat w n)).msb=false := by rw [smallDiff _ _ sw nw]; simp [hh]
    let x4b := go x3 (e+135)
    have pc134b : P[e+134]?=some (.bltz 24 (e+6)) := h 134 (by change 134 < 140; decide)
    have h4b : run P η c 4=x4b := by
      have stepEq:=branchAt (c:=x3) (η:=η) (ep:=e+134) rfl pc134b false (by simpa [x3,x2,x1] using sign)
      rw [if_neg (show false ≠ true by decide)] at stepEq
      exact next h3 stepEq
    refine ⟨x4b,⟨h4b,rfl,?_,?_⟩,?_,?_,?_⟩
    · intro i hi; simp [x4b,x3,x2,x1,show i ≠ 19 by omega,show i ≠ 24 by omega]
    · intro j hj; interval_cases j
      · exact ⟨rfl,rfl,rfl⟩
      · rw [h1]; exact ⟨rfl,rfl,rfl⟩
      · rw [h2]; exact ⟨rfl,rfl,rfl⟩
      · rw [h3]; exact ⟨rfl,rfl,rfl⟩
      · rw [h4b]; exact ⟨rfl,rfl,rfl⟩
    · constructor <;> simp [x4b,x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul]
    · simp [x4b,x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
    · simp [x4b,x3,x2,x1,hoff,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega
private theorem levelSwap {w e done a b s n : ℕ} {P : Program} (h : Links P e (scanTreeLevels e done))
    (η : ℕ→BitVec w) (c : Config w) (r : Header c a b s n)
    (hp : c.pc=e+135) (h0 : c.mem 0=0) :
    ∃ d, Basic P η c d 5 e ∧ Header d b a (2*s) n ∧ d.mem 0=0 := by
  obtain ⟨hw,hz,ha,hb⟩:=r
  let x1 := put c (e+136) 24 (BitVec.ofNat w a)
  have pc135 : P[e+135]?=some (.add 24 22 0) := h 135 (by change 135 < 140; decide)
  have h1 : run P η c 1=x1 := next (show run P η c 0=c by rfl) (addAt hp pc135 _ (by simp [hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x2 := put x1 (e+137) 22 (BitVec.ofNat w b)
  have pc136 : P[e+136]?=some (.add 22 23 0) := h 136 (by change 136 < 140; decide)
  have h2 : run P η c 2=x2 := next h1 (addAt rfl pc136 _ (by simp [x1,h0,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x3 := put x2 (e+138) 23 (BitVec.ofNat w a)
  have pc137 : P[e+137]?=some (.add 23 24 0) := h 137 (by change 137 < 140; decide)
  have h3 : run P η c 3=x3 := next h2 (addAt rfl pc137 _ (by simp [x2,x1,h0,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x4 := put x3 (e+139) 20 (BitVec.ofNat w (2*s))
  have pc138 : P[e+138]?=some (.add 20 20 20) := h 138 (by change 138 < 140; decide)
  have h4 : run P η c 4=x4 := next h3 (addAt rfl pc138 _ (by simp [x3,x2,x1,h0,hw,hz,ha,hb,BitVec.ofNat_add,Nat.mul_add,two_mul,Nat.add_assoc] <;> first | abel | omega))
  let x5 := go x4 (e)
  have pc139 : P[e+139]?=some (.jmp e) := h 139 (by change 139 < 140; decide)
  have h5 : run P η c 5=x5 := next h4 (jumpAt rfl pc139)
  refine ⟨x5,⟨h5,rfl,?_,?_⟩,?_,?_⟩
  · intro i hi; simp [x5,x4,x3,x2,x1,show i ≠ 20 by omega,show i ≠ 22 by omega,show i ≠ 23 by omega,show i ≠ 24 by omega]
  · intro j hj; interval_cases j
    · exact ⟨rfl,rfl,rfl⟩
    · rw [h1]; exact ⟨rfl,rfl,rfl⟩
    · rw [h2]; exact ⟨rfl,rfl,rfl⟩
    · rw [h3]; exact ⟨rfl,rfl,rfl⟩
    · rw [h4]; exact ⟨rfl,rfl,rfl⟩
    · rw [h5]; exact ⟨rfl,rfl,rfl⟩
  · constructor <;> simp [x5,x4,x3,x2,x1,h0,hw,hz,ha,hb,BitVec.ofNat_add,two_mul]
  · simp [x5,x4,x3,x2,x1,h0,hw,hz,ha,hb,BitVec.ofNat_add,two_mul,Nat.add_assoc] <;> first | assumption | abel | omega

private structure Arena (w a b n : ℕ) : Prop where
  lowA : 25 ≤ a
  lowB : 25 ≤ b
  aw : a+n+4 < 2^(w-1)
  bw : b+n+4 < 2^(w-1)
  apart : scanApart a n b n
private theorem Arena.flip {w a b n : ℕ} (h : Arena w a b n) : Arena w b a n :=
  ⟨h.lowB,h.lowA,h.bw,h.aw,apartFlip h.apart⟩
private theorem nested {a p k n : ℕ} (h : p+k ≤ n) : ∀ i, inSpan (a+p) k i → inSpan a n i := by
  intro i hi; unfold inSpan at *; omega
private theorem subsetLast {a k i : ℕ} (h : inSpan (a+k) k i) : inSpan a (2*k) i := by
  unfold inSpan at *; omega
private theorem basicSlot {w t loc a s : ℕ} {P : Program} {η : ℕ→BitVec w} {c d : Config w}
    (h : Basic P η c d t loc) {f : List TextScan} (hs : ScanSlot c a s f) (lo : 25 ≤ a) : ScanSlot d a s f :=
  slotCongr hs (fun i hi=>h.high i (by unfold inSpan at hi; omega))
private theorem basicZero {w t loc a s : ℕ} {P : Program} {η : ℕ→BitVec w} {c d : Config w}
    (h : Basic P η c d t loc) (hs : ZeroRange c a s) (lo : 25 ≤ a) : ZeroRange d a s :=
  zeroCongr hs (fun i hi=>h.high i (by unfold inSpan at hi; omega))
private theorem basicLayer {w t loc a s : ℕ} {P : Program} {η : ℕ→BitVec w} {c d : Config w}
    (h : Basic P η c d t loc) {fs : List (List TextScan)} (hs : ScanLayer c a s fs) (lo : 25 ≤ a) : ScanLayer d a s fs :=
  layerCongr hs (fun i hi=>h.high i (by unfold inSpan at hi; omega))
private structure NodeResult {w : ℕ} (P : Program) (η : ℕ→BitVec w) (orig c d : Config w)
    (t e a b s n off : ℕ) (f g : List TextScan) : Prop where
  ran : run P η c t=d
  pc : d.pc=(if off+2*s < n then e+6 else e+135)
  time : t ≤ 110*s
  header : Header d a b s n
  position : d.mem 19=BitVec.ofNat w (off+2*s)
  zero : d.mem 0=0
  erase : ZeroRange d (a+off) (2*s)
  output : ScanSlot d (b+off) (2*s) (TextScan.merge f g)
  outside : Outside c d (a+off) (b+off) (2*s)
  trace : Trace P η orig c t n
private theorem oneNode (kernel : SnapshotTreePairSpec) {w e done a b s n off : ℕ} {P : Program}
    (linked : Links P e (scanTreeLevels e done)) (η : ℕ→BitVec w) (orig c : Config w)
    (geo : Arena w a b n) (view : Outside orig c a b n) (f g : List TextScan) (hp : c.pc=e+6)
    (hdr : Header c a b s n) (pos : c.mem 19=BitVec.ofNat w off) (fits : off+2*s ≤ n)
    (lf : ScanSlot c (a+off) s f) (rg : ScanSlot c (a+off+s) s g) (dest : ZeroRange c (b+off) (2*s))
    (bounds : AllFit w f) (bounds' : AllFit w g) :
    ∃ t d, NodeResult P η orig c d t e a b s n off f g := by
  obtain ⟨la,lb,aw,bw,ab⟩:=geo
  have lf0:=lf.fits; have rg0:=rg.fits
  obtain ⟨p,pre,ph,par,pbr,por,off0⟩:=pairArgs linked η c hdr hp pos
  have preView:=outTrans view (plainOut pre.high)
  have region : Links P (e+9) (scanTreePair (e+9) (e+131)) :=
    middle (x:=[.one 1,.sub 0 1 1,.sub 24 20 21,.bltz 24 (e+5),.jmp done,.add 19 0 0,.add 16 22 19,.add 17 16 20,.add 18 23 19]) linked
  obtain ⟨m,mt,mp,zero,_,emptyL,emptyR,out,fr,trail⟩:=kernel P (e+9) (e+131) region w η p
    (a+off) (a+off+s) (b+off) s f g pre.pc par pbr por
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (le_refl _)) (by unfold scanApart at *; omega) (by unfold scanApart at *; omega)
    (basicSlot pre lf (by omega)) (basicSlot pre rg (by omega))
    (emptySlot (by omega) (basicZero pre dest (by omega))) (by intro x hx; rcases List.mem_append.mp hx with hx | hx; exact bounds x hx; exact bounds' x hx)
  let mid:=run P η p m
  have high (i : ℕ) (hi : 16 ≤ i) (hi' : i < 25) : mid.mem i=p.mem i :=
    fr i hi (by unfold inSpan; omega) (by unfold inSpan; omega) (by unfold inSpan; omega)
  have hd : Header mid a b s n :=
    ⟨(high 20 (by decide) (by decide)).trans ph.width,(high 21 (by decide) (by decide)).trans ph.size,
      (high 22 (by decide) (by decide)).trans ph.src,(high 23 (by decide) (by decide)).trans ph.dst⟩
  have localOut : Outside p mid (a+off) (b+off) (2*s) := by
    intro i hi ha hb
    exact fr _ (by omega) (fun hh=>ha (subSpan hh (by omega))) (fun hh=>ha (subsetLast hh)) hb
  have midView:=outTrans preView (outWeaken localOut (nested fits) (nested fits))
  obtain ⟨d,final,fd,fp,fz⟩:=nodeNext linked η mid hd mp ((high 19 (by decide) (by decide)).trans (off0.trans pos))
    (by omega) (by omega)
  have eq : run P η c (3+m+4)=d := by rw [runAdd,runAdd P η c 3,pre.run]; exact final.run
  have traceA : Trace P η orig c 3 n:=shortTrace (by decide) view pre.io
  have traceB : Trace P η orig p m n := by
    intro j hj
    obtain ⟨i0,o0,c0,mSpace⟩:=trail j hj
    exact ⟨⟨i0,o0,c0⟩,spend mSpace (totalSpace preView) (by omega)⟩
  have traceC : Trace P η orig mid 4 n := shortTrace (by decide) midView final.io
  have reach : run P η c (3+m)=mid := by rw [runAdd,pre.run]
  refine ⟨3+m+4,d,eq,final.pc,by omega,fd,fp,fz.trans zero,?_,basicSlot final out (by omega),
    outTrans (plainOut pre.high) (outTrans localOut (plainOut final.high)),
    joinTrace reach (joinTrace pre.run traceA traceB) traceC⟩
  apply basicZero final _ (by omega)
  simpa only [two_mul] using zeroJoin (emptyIsZero emptyL) (emptyIsZero emptyR)

private abbrev Groups := List (List TextScan × List TextScan)
private def inputs : Groups → List (List TextScan)
  | [] => []
  | (f,g)::rest => f::g::inputs rest
private def outputs : Groups → List (List TextScan)
  | [] => []
  | (f,g)::rest => TextScan.merge f g::outputs rest
private theorem inputsLen (pairs : Groups) : (inputs pairs).length=2*pairs.length := by
  induction pairs with | nil => rfl | cons p ps ih => rcases p with ⟨f,g⟩; simp [inputs,ih]; omega
private theorem outputsLen (pairs : Groups) : (outputs pairs).length=pairs.length := by
  induction pairs with | nil => rfl | cons p ps ih => rcases p with ⟨f,g⟩; simp [outputs,ih]
private theorem mergeInputs (pairs : Groups) : TextScan.mergePairs (inputs pairs)=outputs pairs := by
  induction pairs with | nil => rfl | cons p ps ih => rcases p with ⟨f,g⟩; simp [inputs,outputs,TextScan.mergePairs,ih]
private theorem grouped : ∀ (fs : List (List TextScan)), fs.length%2=0 → ∃ ps, inputs ps=fs
  | [],_ => ⟨[],rfl⟩
  | [f],h => by simp at h
  | f::g::rest,h => by
    obtain ⟨ps,hp⟩:=grouped rest (by simp at h; omega)
    exact ⟨(f,g)::ps,by simp [inputs,hp]⟩
private theorem outputsFit {w : ℕ} (ps : Groups) :
    (∀ f∈inputs ps, AllFit w f) → ∀ g∈outputs ps, AllFit w g := by
  induction ps with
  | nil => simp [outputs]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    intro h g hg; simp only [outputs,List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact mergeFit _ _ (h _ (by simp [inputs])) (h _ (by simp [inputs]))
    · exact ih (fun f hf=>h f (by simp [inputs,hf])) _ hg
private structure WalkResult {w : ℕ} (P : Program) (η : ℕ→BitVec w) (orig c d : Config w)
    (t e a b s n off : ℕ) (ps : Groups) : Prop where
  reached : run P η c t=d
  pc : d.pc=e+135
  time : t ≤ 110*(n-off)
  header : Header d a b s n
  zero : d.mem 0=0
  erase : ZeroRange d (a+off) (n-off)
  output : ScanLayer d (b+off) (2*s) (outputs ps)
  outside : Outside c d (a+off) (b+off) (n-off)
  trace : Trace P η orig c t n
private theorem walkPairs (kernel : SnapshotTreePairSpec) {w e done a b s n : ℕ} {P : Program}
    (linked : Links P e (scanTreeLevels e done)) (η : ℕ→BitVec w) (orig : Config w)
    (geo : Arena w a b n) (positive : 0 < s) (ps : Groups) :
    ∀ (c : Config w) (off : ℕ), Outside orig c a b n →
    c.pc=(if ps.isEmpty then e+135 else e+6) → Header c a b s n →
    c.mem 19=BitVec.ofNat w off → c.mem 0=0 → off+ps.length*(2*s)=n →
    ScanLayer c (a+off) s (inputs ps) → ZeroRange c (b+off) (n-off) →
    (∀ f∈inputs ps, AllFit w f) → ∃ t d, WalkResult P η orig c d t e a b s n off ps := by
  induction ps with
  | nil =>
    intro c off view hp hdr _ hz boundary _ _ _
    simp at boundary
    subst off
    refine ⟨0,c,rfl,by simpa using hp,by omega,hdr,hz,?_,?_,outRfl _,?_⟩
    · simp [ZeroRange]
    · intro i f hi; simp [outputs] at hi
    · intro j hj
      have j0 : j=0 := Nat.eq_zero_of_le_zero hj
      subst j
      refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
      change usedCells c ≤ _
      exact (totalSpace view).trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by omega : 25+2*n ≤ 70+3*n)) (usedCells orig))
  | cons head ps ih =>
    rcases head with ⟨f,g⟩
    intro c off view hp hdr pos hz boundary encoded blank bounded
    have tailSize : off+2*s+ps.length*(2*s)=n := by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using boundary
    let cut:=off+2*s
    have cutOK : cut ≤ n := by dsimp [cut]; omega
    have part : n-off=2*s+(n-cut) := by dsimp [cut] at *; omega
    obtain ⟨lf,rg,tailLayer⟩ : ScanSlot c (a+off) s f ∧ ScanSlot c (a+off+s) s g ∧
        ScanLayer c (a+cut) s (inputs ps) := by
      obtain ⟨lf,tail⟩:=layerPull encoded
      obtain ⟨rg,tail⟩:=layerPull tail
      exact ⟨lf,rg,by simpa [cut,two_mul,Nat.add_assoc] using tail⟩
    rw [part] at blank
    obtain ⟨blankPair,blankTail⟩:=zeroSplit blank
    obtain ⟨t,d,node⟩:=oneNode kernel linked η orig c geo view f g (by simpa using hp) hdr pos cutOK lf rg blankPair
      (bounded _ (by simp [inputs])) (bounded _ (by simp [inputs]))
    have nextView:=outTrans view (outWeaken node.outside (nested cutOK) (nested cutOK))
    have endFlag : d.pc=(if ps.isEmpty then e+135 else e+6) := by
      rw [node.pc]
      cases ps with
      | nil => simp at tailSize; simp [tailSize]
      | cons x xs =>
        have gt : 0 < (x::xs).length*(2*s) := Nat.mul_pos (by simp) (by omega)
        simp only [List.isEmpty_cons, Bool.false_eq_true,if_false,if_pos (show off+2*s < n by omega)]
    have globalA:=geo.lowA; have globalB:=geo.lowB
    have secA (i : ℕ) (inside : inSpan (a+cut) (n-cut) i) : d.mem i=c.mem i := by
      have loc : inSpan a n i:=nested (by omega) i inside
      have other:=apartNo geo.apart loc
      apply node.outside i (by unfold inSpan at inside; omega) (by unfold inSpan at *; dsimp [cut] at *; omega)
      exact fun q=>other (nested cutOK _ q)
    have secB (i : ℕ) (inside : inSpan (b+cut) (n-cut) i) : d.mem i=c.mem i := by
      have loc : inSpan b n i:=nested (by omega) i inside
      have other:=apartNo (apartFlip geo.apart) loc
      apply node.outside i (by unfold inSpan at inside; omega) (fun q=>other (nested cutOK _ q))
      unfold inSpan at *; dsimp [cut] at *; omega
    have sizeTail : (inputs ps).length*s=n-cut := by
      rw [inputsLen]; have eq : 2*ps.length*s=ps.length*(2*s):=by ring
      rw [eq]; dsimp [cut] at *; omega
    obtain ⟨u,z,tail⟩:=ih d cut nextView endFlag node.header node.position node.zero tailSize
      (layerCongr tailLayer (fun i hi=>secA i (sizeTail▸hi)))
      (zeroCongr (by simpa only [cut,Nat.add_assoc] using blankTail) secB)
      (fun x hx=>bounded _ (by simp [inputs,hx]))
    have firstA (i : ℕ) (inside : inSpan (a+off) (2*s) i) : z.mem i=d.mem i := by
      have loc := nested (a:=a) cutOK i inside
      have other:=apartNo geo.apart loc
      apply tail.outside i (by unfold inSpan at inside; omega) (by unfold inSpan at *; dsimp [cut] at *; omega)
      exact fun q=>other (nested (by omega) _ q)
    have firstB (i : ℕ) (inside : inSpan (b+off) (2*s) i) : z.mem i=d.mem i := by
      have loc := nested (a:=b) cutOK i inside
      have other:=apartNo (apartFlip geo.apart) loc
      apply tail.outside i (by unfold inSpan at inside; omega) (fun q=>other (nested (by omega) _ q))
      unfold inSpan at *; dsimp [cut] at *; omega
    have zn:=zeroCongr node.erase firstA; have output:=slotCongr node.output firstB
    have localOut : Outside c z (a+off) (b+off) (n-off) := by
      apply outTrans (outWeaken node.outside (fun i hi=>subSpan hi (by omega)) (fun i hi=>subSpan hi (by omega)))
      apply outWeaken tail.outside <;> intro i hi <;> unfold inSpan at * <;> dsimp [cut] at * <;> omega
    refine ⟨t+u,z,by rw [runAdd,node.ran,tail.reached],tail.pc,by have := node.time; have := tail.time; omega,
      tail.header,tail.zero,?_,?_,localOut,joinTrace node.ran node.trace tail.trace⟩
    · rw [part]; apply zeroJoin zn; simpa [cut,Nat.add_assoc] using tail.erase
    · apply layerPush output; simpa [cut,Nat.add_assoc] using tail.output

private def finalBank (h a b : ℕ) := if h%2=0 then a else b
private theorem finalSwap (h a b : ℕ) : finalBank (h+1) a b=finalBank h b a := by
  by_cases even:h%2=0
  · simp [finalBank,even,show (h+1)%2 ≠ 0 by omega]
  · simp [finalBank,even,show (h+1)%2=0 by omega]
private structure TreeResult {w : ℕ} (P : Program) (η : ℕ→BitVec w) (orig c d : Config w)
    (t done a b n h : ℕ) (fs : List (List TextScan)) : Prop where
  reached : run P η c t=d
  pc : d.pc=done
  time : t ≤ 150*(1+n)*(h+1)
  src : d.mem 22=BitVec.ofNat w (finalBank h a b)
  dst : d.mem 23=BitVec.ofNat w (finalBank h b a)
  single : (TextScan.levels h fs).length=1
  data : ScanLayer d (finalBank h a b) n (TextScan.levels h fs)
  reclaimed : ZeroRange d (finalBank h b a) n
  outside : Outside c d a b n
  trace : Trace P η orig c t n
private theorem allLevels (kernel : SnapshotTreePairSpec) {w e done n : ℕ} {P : Program}
    (linked : Links P e (scanTreeLevels e done)) (η : ℕ→BitVec w) (orig : Config w) (h : ℕ) :
    ∀ (c : Config w) (a b s : ℕ) (fs : List (List TextScan)), Arena w a b n → Outside orig c a b n →
    c.pc=e → Header c a b s n → 0 < s → s*2^h=n → fs.length=2^h → ScanLayer c a s fs →
    ZeroRange c b n → (∀ f∈fs, AllFit w f) → ∃ t d, TreeResult P η orig c d t done a b n h fs := by
  induction h with
  | zero =>
    intro c a b s fs geo view hp hdr spos size count src clear _
    have sn:s=n:=by simpa using size
    have la:=geo.lowA; have lb:=geo.lowB; have aw:=geo.aw
    obtain ⟨d,gate,dh,_⟩:=levelGate linked η c hdr hp (by omega) (by omega)
    refine ⟨5,d,gate.run,by simpa [sn] using gate.pc,by omega,dh.src,dh.dst,by simpa [TextScan.levels] using count,?_,?_,
      plainOut gate.high,shortTrace (by decide) view gate.io⟩
    · simpa [TextScan.levels,finalBank,←sn] using basicLayer gate src la
    · exact basicZero gate clear lb
  | succ h ih =>
    intro c a b s fs geo view hp hdr spos size count src clear fits
    have la:=geo.lowA; have lb:=geo.lowB; have aw:=geo.aw
    have positive : 0 < 2^h:=Nat.two_pow_pos h
    have size' : 2*s*2^h=n := by rw [←size,pow_succ]; ring
    have smaller : s < n := by nlinarith only [size',spos,positive,Nat.mul_le_mul_left s positive]
    obtain ⟨p,gate,ph,z0,_,off0⟩:=levelGate linked η c hdr hp (by omega) (by omega)
    have preView:=outTrans view (plainOut gate.high)
    obtain ⟨ps,ip⟩:=grouped fs (by rw [count,pow_succ]; omega)
    have plen : ps.length=2^h := by
      have hh:=inputsLen ps; rw [ip,count,pow_succ] at hh; omega
    have pspos : ps ≠ [] := by intro eq; simp [eq] at plen; omega
    have sign : ps.isEmpty=false := List.isEmpty_eq_false_iff.mpr pspos
    obtain ⟨t,d,walk⟩:=walkPairs kernel linked η orig geo spos ps p 0 preView
      (by simpa [smaller,sign] using gate.pc) ph (by simpa using off0 smaller) z0
      (by rw [plen,Nat.zero_add,←size']; ring)
      (by simpa [ip] using basicLayer gate src la) (by simpa using basicZero gate clear lb)
      (fun f hf=>fits f (ip▸hf))
    have wo : Outside p d a b n := by simpa using walk.outside
    have dView:=outTrans preView wo
    obtain ⟨v,swap,vh,_⟩:=levelSwap linked η d walk.header walk.pc walk.zero
    have vo : Outside c v a b n := outTrans (plainOut gate.high) (outTrans wo (plainOut swap.high))
    have correct : TextScan.mergePairs fs=outputs ps := by rw [←ip,mergeInputs]
    obtain ⟨r,z,tail⟩:=ih v b a (2*s) (outputs ps) geo.flip (outFlip (outTrans view vo)) swap.pc vh
      (by omega) size' (by rw [outputsLen,plen]) (basicLayer swap (by simpa using walk.output) lb)
      (basicZero swap (by simpa using walk.erase) la) (outputsFit ps (fun f hf=>fits f (ip▸hf)))
    have eq1 : run P η c (5+t)=d := by rw [runAdd,gate.run,walk.reached]
    have eq2 : run P η c (5+t+5)=v := by rw [runAdd,eq1,swap.run]
    have tr1:=joinTrace gate.run (shortTrace (by decide) view gate.io) walk.trace
    have tr2:=joinTrace eq1 tr1 (shortTrace (by decide) dView swap.io)
    have work := walk.time; simp only [Nat.sub_zero] at work
    refine ⟨5+t+5+r,z,by rw [runAdd,eq2,tail.reached],tail.pc,?_,
      by rw [finalSwap]; exact tail.src,by rw [finalSwap]; exact tail.dst,?_,?_,?_,
      outTrans vo (outFlip tail.outside),joinTrace eq2 tr2 tail.trace⟩
    · have hlim:=tail.time
      calc
        _ ≤ 150*(1+n)*(h+1)+150*(1+n) := by omega
        _ = _ := by ring
    · change (TextScan.levels h (TextScan.mergePairs fs)).length=1
      rw [correct]; exact tail.single
    · rw [finalSwap]; change ScanLayer z (finalBank h b a) n (TextScan.levels h (TextScan.mergePairs fs))
      rw [correct]; exact tail.data
    · rw [finalSwap]; exact tail.reclaimed
private theorem levels (kernel : SnapshotTreePairSpec) : SnapshotTreeLevelsSpec := by
  intro P e done linked w η c a b h fs
  try dsimp only
  intro hp stride nword ra rb la lb aw bw apart count src clear fits
  obtain ⟨t,d,result⟩:=allLevels kernel linked η c h c a b 7 fs ⟨la,lb,aw,bw,apart⟩ (outRfl _)
    hp ⟨stride,nword,ra,rb⟩ (by decide) rfl count src clear fits
  refine ⟨t,result.time,?_⟩
  try dsimp only
  rw [result.reached]
  refine ⟨result.pc,result.src,result.dst,result.single,result.data,result.reclaimed,result.outside,?_⟩
  intro j hj
  obtain ⟨⟨input,output,coins⟩,space⟩:=result.trace _ hj
  exact ⟨input,output,coins,space⟩

theorem solution (h : SnapshotScanMergeSpec) : SnapshotTreePairSpec ∧ SnapshotTreeLevelsSpec :=
  ⟨treePair h,levels (treePair h)⟩
