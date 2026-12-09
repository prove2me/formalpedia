-- Prove2me | solution 1 for DynBrooks.installed_bank_capacity_guard
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:01:34.95678+00:00
-- url     : https://prove2.me/submissions/c0df51f8-9975-4a6f-9780-a8ed6814b964

import Definitions.hex_8c.hex_de.Def_DynBrooks_InstalledBankGuard

open DynBrooks DynApproxIdx.Main

private def destination : Instr → Option ℕ
  | .one i | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha

private theorem simpleReadNever {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X)
    (t : ℕ) (ht : t<X.length) : ¬ IsCompleted P (run P ω c t) := by
  rintro ⟨⟨a,hr⟩,_⟩
  rw [(straight ω c link hpc h _ (by omega)).1,link _ ht,List.getElem?_eq_getElem ht] at hr
  have hh : X[t] = .read a := Option.some.inj hr
  obtain ⟨d,_,he⟩ := h X[t] (List.getElem_mem ht)
  rw [hh] at he
  cases he

private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
open Classical in
private theorem fits_msb {w E z : ℕ} (hw : 0<w) (h : bankFits E w z) :
    (BitVec.ofNat w (E+(E+1)*(z+2))).msb = decide (¬bankFits E w (z+1)) := by
  have two : 2^w=2^(w-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
  have eq : E+(E+1)*(z+2) = (E+(E+1)*(z+1))+(E+1) := by ring
  have extra : E+1≤E+(E+1)*(z+1) := by nlinarith
  unfold bankFits at h ⊢
  have fit : E+(E+1)*(z+2)<2^w := by omega
  simp only [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  congr 1
  simp [Nat.add_assoc]

private def testSize : Program := [.one 0,.add 2 28 0,.add 4 2 0,.add 8 12 0,.mul 4 4 8,.add 4 4 12]
private def branchSize (atPC : ℕ) : Program := [.bltz 4 (atPC+2),.jmp (atPC+3),.halt]

private theorem guardShape (R B e : ℕ) :
    let X := packedLiteral 12 (sharedBankGuard R B)
    (PhysicalBankChanges.guard R B).emit e = X++(testSize++branchSize (e+X.length+6)) := by rfl

private theorem sizeFormula (R B : ℕ) : (PhysicalBankChanges.guard R B).size=(packedLiteral 12 (sharedBankGuard R B)).length+9 := rfl

private def work : Finset ℕ := {0,2,4,8,12}
private theorem testWrites : Writes work testSize := by repeat first | exact writesZero | apply writesCons rfl (by simp [work])

private structure Quiet {w} (s d : Config w) : Prop where
  frame : ∀ a∉work,d.mem a=s.mem a
  input : d.input=s.input
  output : d.output=s.output
  coins : d.coinPos=s.coinPos

private theorem Quiet.jump {w} {s d : Config w} (q : Quiet s d) (pc : ℕ) : Quiet s {d with pc:=pc} :=
  ⟨q.frame,q.input,q.output,q.coins⟩

private theorem Quiet.raw {w} {s d : Config w} (q : Quiet s d) :
    d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧
    (∀ a, a≠0 → a≠2 → a≠4 → a≠8 → a≠12 → d.mem a=s.mem a) ∧ usedCells d≤usedCells s+5 := by
  refine ⟨q.input,q.output,q.coins,fun a h0 h2 h4 h8 h12 => q.frame a (by simp [work,h0,h2,h4,h8,h12]),?_⟩
  let A := {i : ℕ | s.mem i≠0}
  have sub : {i : ℕ | d.mem i≠0} ⊆ A ∪ (work : Set ℕ) := by
    intro i hi; by_cases h : i∈work
    · exact Or.inr h
    · exact Or.inl (by simpa only [A,Set.mem_ofPred_eq,q.frame _ h] using hi)
  have card : work.card=5 := by decide
  simpa only [usedCells,A,Set.encard_coe_eq_coe_finsetCard,card,Nat.cast_ofNat] using (Set.encard_mono sub).trans (Set.encard_union_le A work)

private theorem compute {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (e E z : ℕ)
    (link : PackedCodeAt P e testSize) (pc : s.pc=e) (he : s.mem 12=BitVec.ofNat w E) (hz : s.mem 28=BitVec.ofNat w z) :
    (run P ω s 6).mem 4=BitVec.ofNat w (E+(E+1)*(z+2)) := by
  let s1 := s.assign 0 1
  let s2 := s1.assign 2 (BitVec.ofNat w (z+1))
  let s3 := s2.assign 4 (BitVec.ofNat w (z+2))
  let s4 := s3.assign 8 (BitVec.ofNat w (E+1))
  let s5 := s4.assign 4 (BitVec.ofNat w ((z+2)*(E+1)))
  let s6 := s5.assign 4 (BitVec.ofNat w ((z+2)*(E+1)+E))
  have i0 : P[e]?=some (.one 0) := by simpa [testSize] using link 0 (by decide)
  have i1 : P[e+1]?=some (.add 2 28 0) := by simpa [testSize] using link 1 (by decide)
  have i2 : P[e+2]?=some (.add 4 2 0) := by simpa [testSize] using link 2 (by decide)
  have i3 : P[e+3]?=some (.add 8 12 0) := by simpa [testSize] using link 3 (by decide)
  have i4 : P[e+4]?=some (.mul 4 4 8) := by simpa [testSize] using link 4 (by decide)
  have i5 : P[e+5]?=some (.add 4 4 12) := by simpa [testSize] using link 5 (by decide)
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,i0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]
    have hpc : s1.pc=e+1 := r1 ▸ (straight ω s link pc testWrites 1 (by decide)).1
    simp only [step,hpc,i1]
    simp [s2,s1,Config.assign,hz,BitVec.ofNat_add_ofNat]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]
    have hpc : s2.pc=e+2 := r2 ▸ (straight ω s link pc testWrites 2 (by decide)).1
    simp only [step,hpc,i2]
    simp [s3,s2,s1,Config.assign,BitVec.ofNat_add_ofNat]
  have r4 : run P ω s 4=s4 := by
    rw [next s 3,r3]
    have hpc : s3.pc=e+3 := r3 ▸ (straight ω s link pc testWrites 3 (by decide)).1
    simp only [step,hpc,i3]
    simp [s4,s3,s2,s1,Config.assign,he,BitVec.ofNat_add_ofNat]
  have r5 : run P ω s 5=s5 := by
    rw [next s 4,r4]
    have hpc : s4.pc=e+4 := r4 ▸ (straight ω s link pc testWrites 4 (by decide)).1
    simp only [step,hpc,i4]
    simp [s5,s4,s3,s2,s1,Config.assign,BitVec.ofNat_mul_ofNat]
  have r6 : run P ω s 6=s6 := by
    rw [next s 5,r5]
    have hpc : s5.pc=e+5 := r5 ▸ (straight ω s link pc testWrites 5 (by decide)).1
    simp only [step,hpc,i5]
    simp [s6,s5,s4,s3,s2,s1,Config.assign,he,BitVec.ofNat_add_ofNat]
  rw [r6]; simp only [s6,Config.assign,Function.update_self]; congr 1; ring

open Classical in
private theorem guardOK (P : Program) (e R B : ℕ) (link : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e))
    (w z : ℕ) (ω : ℕ → BitVec w) (s : Config w) (hw : 0<w) (pc : s.pc=e) (hz : s.mem 28=BitVec.ofNat w z)
    (old : bankFits (sharedBankGuard R B) w z) :
    let good := bankFits (sharedBankGuard R B) w (z+1)
    let l := (packedLiteral 12 (sharedBankGuard R B)).length
    let t := l+(if good then 8 else 7)
    (∀ i<t, ¬IsCompleted P (run P ω s i)) ∧ (∀ i≤t,Quiet s (run P ω s i)) ∧
    (if good then (run P ω s t).pc=e+(PhysicalBankChanges.guard R B).size
     else P[(run P ω s t).pc]?=some .halt ∧ (∀ j, run P ω s (t+j)=run P ω s t) ∧
       ∀ j, ¬IsCompleted P (run P ω s j)) := by
  classical
  let E := sharedBankGuard R B
  let X := packedLiteral 12 E
  let l := X.length
  let n := l+6
  let atPC := e+n
  let middle := run P ω s l
  let d := run P ω s n
  have split : PackedCodeAt P e (X++(testSize++branchSize atPC)) := by
    rw [guardShape] at link
    simpa only [X,E,l,n,atPC,Nat.add_assoc] using link
  have both : PackedCodeAt P e ((X++testSize)++branchSize atPC) := by simpa only [List.append_assoc] using split
  have lin := leftCode both
  have length : (X++testSize).length=n := by simp [testSize,n,l]
  have wX : Writes work X := writesLarger (literalWrites 12 E) (by intro a ha; simp only [work,Finset.mem_insert,Finset.mem_singleton] at ha ⊢; tauto)
  have wf := writesAdd wX testWrites
  have stay (i : ℕ) (hi : i≤n) : Quiet s (run P ω s i) := by
    obtain ⟨_,h,a,b,c⟩ := straight ω s lin pc wf i (by rwa [length])
    exact ⟨h,a,b,c⟩
  have safe (i : ℕ) (hi : i<n) : ¬IsCompleted P (run P ω s i) := simpleReadNever ω s lin pc wf i (by rwa [length])
  have mid := straight ω s (leftCode split) pc wX l le_rfl
  have vE : middle.mem 12=BitVec.ofNat w E := literalWord P ω 12 E (by decide) s (leftCode split) pc
  have vz : middle.mem 28=BitVec.ofNat w z := (mid.2.1 28 (by simp [work])).trans hz
  have v4 := compute P ω middle (e+l) E z (leftCode (rightCode split)) mid.1 vE vz
  have expand : d=run P ω middle 6 := forward s l 6
  have sign : (d.mem 4).msb=decide (¬bankFits E w (z+1)) := by rw [expand,v4]; exact fits_msb hw old
  have atD : d.pc=atPC := (straight ω s lin pc wf n (by rw [length])).1
  have tail : PackedCodeAt P atPC (branchSize atPC) := by simpa only [length,atPC] using rightCode both
  have b0 : P[atPC]?=some (.bltz 4 (atPC+2)) := by simpa [branchSize] using tail 0 (by change 0<3; decide)
  have b1 : P[atPC+1]?=some (.jmp (atPC+3)) := by simpa [branchSize] using tail 1 (by change 1<3; decide)
  have b2 : P[atPC+2]?=some .halt := by simpa [branchSize] using tail 2 (by change 2<3; decide)
  have notD : ¬IsCompleted P d := by rintro ⟨⟨a,lookup⟩,_⟩; rw [atD,b0] at lookup; cases lookup
  have qD : Quiet s d := stay n le_rfl
  by_cases good : bankFits E w (z+1)
  · change (∀ i<l+if bankFits E w (z+1) then 8 else 7, _) ∧ _
    have g : bankFits (sharedBankGuard R B) w (z+1) := good
    simp only [if_pos g,if_pos good]
    have sg : (d.mem 4).msb=false := by rw [sign,decide_eq_false_iff_not]; exact not_not_intro good
    let d1 := {d with pc:=atPC+1}
    let d2 := {d1 with pc:=atPC+3}
    have r1 : run P ω s (n+1)=d1 := by rw [next]; change step P ω d=_; simp only [step,atD,b0,sg,Bool.false_eq_true,if_false,d1]
    have r2 : run P ω s (n+2)=d2 := by rw [next s (n+1),r1]; simp only [step,show d1.pc=atPC+1 from rfl,b1,d2]
    have endAt : l+8=n+2 := rfl
    refine ⟨?_,?_,?_⟩
    · intro i hi; by_cases earlier : i<n
      · exact safe _ earlier
      · rcases (by omega : i=n ∨ i=n+1) with rfl|rfl
        · exact notD
        · rw [r1]; rintro ⟨⟨a,lookup⟩,_⟩; change P[atPC+1]?=_ at lookup; rw [b1] at lookup; cases lookup
    · intro i hi; change i≤l+8 at hi; by_cases earlier : i≤n
      · exact stay _ earlier
      · rcases (by omega : i=n+1 ∨ i=n+2) with rfl|rfl
        · rw [r1]; exact qD.jump _
        · rw [r2]; exact (qD.jump _).jump _
    · change (run P ω s (l+8)).pc=_
      rw [endAt,r2,sizeFormula]; change atPC+3=e+(l+9); dsimp [atPC,n]; omega
  · change (∀ i<l+if bankFits E w (z+1) then 8 else 7, _) ∧ _
    have g : ¬bankFits (sharedBankGuard R B) w (z+1) := good
    simp only [if_neg g,if_neg good]
    have sg : (d.mem 4).msb=true := by rw [sign,decide_eq_true_eq]; exact good
    let y := {d with pc:=atPC+2}
    have r1 : run P ω s (n+1)=y := by rw [next]; change step P ω d=_; simp only [step,atD,b0,sg,if_true,y]
    have endAt : l+7=n+1 := rfl
    have stopped : P[y.pc]?=some .halt := b2
    have stableStep : step P ω y=y := by simp [step,stopped]
    have stable (j : ℕ) : run P ω y j=y := by induction j with | zero => rfl | succ j ih => rw [next,ih,stableStep]
    have clear : ¬IsCompleted P y := by rintro ⟨⟨a,lookup⟩,_⟩; rw [stopped] at lookup; cases lookup
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hi; by_cases earlier : i<n
      · exact safe _ earlier
      · have : i=n := by omega
        subst i; exact notD
    · intro i hi; change i≤l+7 at hi; by_cases earlier : i≤n
      · exact stay _ earlier
      · have : i=n+1 := by omega
        subst i; rw [r1]; exact qD.jump _
    · change P[(run P ω s (l+7)).pc]?=_; rw [endAt,r1]; exact stopped
    · intro j; change run P ω s (l+7+j)=run P ω s (l+7)
      rw [endAt,forward s (n+1) j,r1,stable]
    · intro i; by_cases earlier : i<n
      · exact safe _ earlier
      · by_cases eq : i=n
        · subst i; exact notD
        · have eqn : i=(n+1)+(i-(n+1)) := by omega
          rw [eqn,forward s (n+1),r1,stable]; exact clear

theorem solution : InstalledBankGuardSpec := by
  classical
  refine ⟨?_,?_⟩
  · intro P e R B code w z ω s hw pc hz old
    obtain ⟨safe,frame,finish⟩ := guardOK P e R B code w z ω s hw pc hz old
    exact ⟨safe,fun i hi => (frame i hi).raw,finish⟩
  · intro R B b e done w P ω s cells st hw pc link
    dsimp only; intro empty nz exhausted
    let k := (s.mem 6).toNat
    let u := s.mem 10
    have orig : (b,k)∉cells.support := fun h => (Finsupp.mem_support_iff.mp h) empty
    have plus : (cells.update (b,k) u).support.card=cells.support.card+1 := by rw [Finsupp.support_update_ne_zero cells (b,k) nz,Finset.card_insert_of_notMem orig]
    have guard : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e) := by
      let rest := (RelocatableBankBlock.chain [PhysicalBankChanges.identify R B,PhysicalBankChanges.counterUpdate R b true,
        RelocatableBankBlock.zero (PhysicalBankChanges.row R B) (RelocatableBankBlock.chain [PhysicalBankChanges.allocate R B,
          PhysicalBankChanges.payloadUpdate R B b,PhysicalBankChanges.repairAll R B (PhysicalBankChanges.row R B)])
          (RelocatableBankBlock.seq (PhysicalBankChanges.payloadUpdate R B b) (PhysicalBankChanges.repair R B b (PhysicalBankChanges.row R B)))])
      have all : PackedCodeAt P e ((PhysicalBankChanges.insert R B b).emit e ++ (PhysicalBankChanges.finish R B done).emit (e+(PhysicalBankChanges.insert R B b).size)) := link
      have first : PackedCodeAt P e (((PhysicalBankChanges.guard R B).emit e) ++ rest.emit (e+(PhysicalBankChanges.guard R B).size)) := leftCode all
      exact leftCode first
    have bad : ¬bankFits (sharedBankGuard R B) w (cells.support.card+1) := plus ▸ exhausted
    have h := (guardOK P e R B guard w cells.support.card ω s (by omega) pc st.sizeWord st.capacity).2.2
    simp only [if_neg bad] at h
    refine ⟨h.2.2,Or.inl ⟨h.2.2,?_⟩⟩
    rintro ⟨_,cap⟩; exact exhausted cap
