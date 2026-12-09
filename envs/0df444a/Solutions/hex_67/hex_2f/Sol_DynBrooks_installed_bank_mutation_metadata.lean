-- Prove2me | solution 1 for DynBrooks.installed_bank_mutation_metadata
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:27:02.755782+00:00
-- url     : https://prove2.me/submissions/60ff2ce1-160a-41bb-a6a9-c6bb94743b13

import Definitions.hex_d6.hex_53.Def_DynBrooks_InstalledBankMetadata

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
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
private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private def selectA (R B : ℕ) : Program := [.one 0,.bor (bucket R B) 6 0,.load 18 (bucket R B)]
private def selectB (R B : ℕ) : Program := [.udiv (row R B) 18 14]
private theorem idShape (R B e : ℕ) : (identify R B).emit e=selectA R B++(packedLiteral 14 (2*sharedBankStride B)++selectB R B) := by
  simp [identify,selectA,selectB,RelocatableBankBlock.chain,RelocatableBankBlock.seq,RelocatableBankBlock.literal,RelocatableBankBlock.simple]
private theorem idSize (R B : ℕ) : (identify R B).size=3+(packedLiteral 14 (2*sharedBankStride B)).length+1 := by
  simpa only [idShape,List.length_append,show (selectA R B).length=3 from rfl,show (selectB R B).length=1 from rfl,Nat.add_assoc] using ((identify R B).length 0).symm

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem idExec {w} (R B e : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w) (pages : List ℕ)
    (hw : 0<w) (pc : s.pc=e) (link : PackedCodeAt P e ((identify R B).emit e))
    (fit : bankFits (sharedBankGuard R B) w pages.length) :
    let k := (s.mem 6).toNat
    let q := directorySlot k
    (s.mem q).toNat=2*sharedBankStride B*pageNumber pages q →
    let d := run P ω s (identify R B).size
    (d.mem (bucket R B)).toNat=q ∧ (d.mem (row R B)).toNat=pageNumber pages q ∧
    (∀ a, a≠0 → a≠14 → a≠18 → a≠row R B → a≠bucket R B → d.mem a=s.mem a) ∧
    ∀ u ≤ (identify R B).size, (run P ω s u).pc=e+u := by
  dsimp only; intro dir
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let Q := s.mem 6 ||| (1 : BitVec w)
  let a := bucket R B
  let r := row R B
  let h := 2*sharedBankStride B
  let L := packedLiteral 14 h
  have ab : 32 ≤ a := by dsimp [a,bucket,packedPageField,sharedBankBase]; omega
  have rb : 32 ≤ r := by dsimp [r,row,packedPageField,sharedBankBase]; omega
  have dist : a≠r := by dsimp [a,r,row,bucket,packedPageField]; omega
  have ae : a%2=0 := by simp [a,bucket,packedPageField]
  have qo : q%2=1 := slot_odd k
  have qword : Q.toNat=q := by simp [Q,q,k,directorySlot,BitVec.toNat_one hw]
  have bodies : PackedCodeAt P e (selectA R B++(L++selectB R B)) := idShape R B e ▸ link
  have p := leftCode bodies
  have rest : PackedCodeAt P (e+3) (L++selectB R B) := rightCode bodies
  have p0 : P[e]?=some (.one 0) := by simpa [selectA] using p 0 (by simp [selectA])
  have p1 : P[e+1]?=some (.bor a 6 0) := by simpa [selectA,a] using p 1 (by simp [selectA])
  have p2 : P[e+2]?=some (.load 18 a) := by simpa [selectA,a] using p 2 (by simp [selectA])
  let s1 := s.assign 0 1
  let s2 := s1.assign a Q
  let s3 := s2.assign 18 (s.mem q)
  have run1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,p0,s1]
  have one : s1.mem 0=1 := by simp [s1,Config.assign]
  have key : s1.mem 6=s.mem 6 := by simp [s1,Config.assign]
  have pc1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have pc2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have run2 : run P ω s 2=s2 := by rw [next s 1,run1]; simp only [step,pc1,p1,one,key]; rfl
  have slot : s2.mem a=Q := by simp [s2,Config.assign]
  have old : s2.mem q=s.mem q := by
    simp [s2,s1,Config.assign,Function.update_of_ne (by omega : q≠a),Function.update_of_ne (by omega : q≠0)]
  have run3 : run P ω s 3=s3 := by rw [next s 2,run2]; simp only [step,pc2,p2,slot,qword,old]; rfl
  have pc3 : s3.pc=e+3 := by change s2.pc+1=_; omega
  have ptr : s3.mem 18=s.mem q := by simp [s3,Config.assign]
  have bucket3 : s3.mem a=Q := by simpa [s3,Config.assign,Function.update_of_ne (by omega : a≠18)] using slot
  let d := run P ω s3 L.length
  have t := straight ω s3 (leftCode rest) pc3 (literalWrites 14 h) L.length le_rfl
  have info : d.mem 14=BitVec.ofNat w h := literalWord P ω 14 h (by decide) s3 (leftCode rest) pc3
  have wa : d.mem a=Q := (t.2.1 a (by simp [show a≠0 by omega,show a≠14 by omega])).trans bucket3
  have wp : d.mem 18=s.mem q := (t.2.1 18 (by decide)).trans ptr
  have stepPC : d.pc=e+3+L.length := t.1
  have op : P[d.pc]?=some (.udiv r 18 14) := by rw [stepPC]; simpa [selectB,r] using rightCode rest 0 (by simp [selectB])
  have positive : 0<h := by dsimp [h,sharedBankStride]; omega
  have room' := room fit
  have pow : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hFit : h<2^w := by dsimp [h]; nlinarith only [room',pow]
  have divWord : ((s.mem q)/(BitVec.ofNat w h)).toNat=pageNumber pages q := by
    rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hFit,dir]
    exact Nat.mul_div_cancel_left _ positive
  let endS := d.assign r ((s.mem q)/(BitVec.ofNat w h))
  have final : run P ω s (identify R B).size=endS := by
    rw [idSize,forward,forward,run3]; change step P ω d=_
    simp only [step,op,wp,info,endS,BitVec.udiv_eq]
  rw [final]
  let S : Finset ℕ := {0,14,18,r,a}
  have writes : Writes S (selectA R B++(L++selectB R B)) := by
    apply writesAdd
    · repeat first | exact writesZero | apply writesCons rfl (by simp [S,a])
    · apply writesAdd (writesLarger (literalWrites 14 h) ?_)
      · repeat first | exact writesZero | apply writesCons rfl (by simp [S,r])
      · intro j hj; simpa [S] using (show j=0 ∨ j=14 from by simpa using hj).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
  have len : (selectA R B++(L++selectB R B)).length=(identify R B).size := by
    rw [← idShape R B 0]; exact (identify R B).length 0
  refine ⟨?_,?_,?_,?_⟩
  · have x : endS.mem a=d.mem a := by simp [endS,Config.assign,dist]
    rw [x,wa,qword]
  · change (endS.mem r).toNat=pageNumber pages q
    simpa only [endS,Config.assign,Function.update_self] using divWord
  · intro j j0 j14 j18 jr ja
    change j≠r at jr; change j≠a at ja
    have f := (straight ω s bodies pc writes (identify R B).size (le_of_eq len.symm)).2.1 j
      (by simp [S,j0,j14,j18,jr,ja])
    exact final ▸ f
  · intro u hu; exact (straight ω s bodies pc writes u (hu.trans (le_of_eq len.symm))).1

private def countInstr (grow : Bool) (a : ℕ) : Instr := if grow then .add a a 0 else .sub a a 0
private def countWord {w : ℕ} (grow : Bool) (v : BitVec w) : BitVec w := if grow then v+1 else v-1

private theorem nextCount {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a : ℕ) (g : Bool)
    (ip : P[s.pc]?=some (countInstr g a)) (one : s.mem 0=1) :
    step P ω s=s.assign a (countWord g (s.mem a)) := by
  cases g <;> simp only [step,ip,countInstr,countWord,Bool.false_eq_true,if_false,if_true,one]

private theorem countsExec {w} (R b e : ℕ) (g : Bool) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (pc : s.pc=e) (link : PackedCodeAt P e ((counterUpdate R b g).emit e)) :
    let a := packedCountReg R b
    let x := counterUpdate R b g
    let d := run P ω s x.size
    d.mem 28=countWord g (s.mem 28) ∧ d.mem a=countWord g (s.mem a) ∧
    (∀ j, j≠0 → j≠28 → j≠a → d.mem j=s.mem j) ∧ ∀ u ≤ x.size, (run P ω s u).pc=e+u := by
  let a := packedCountReg R b
  let X : Program := [.one 0,countInstr g 28,countInstr g a]
  have high : 32 ≤ a := by dsimp [a,packedCountReg,packedCoreReg]; omega
  have shape : (counterUpdate R b g).emit e=X := by cases g <;> rfl
  have len : (counterUpdate R b g).size=3 := by cases g <;> rfl
  have has := shape ▸ link
  have op0 : P[e]?=some (.one 0) := by simpa [X] using has 0 (by simp [X])
  have op1 : P[e+1]?=some (countInstr g 28) := by simpa [X] using has 1 (by simp [X])
  have op2 : P[e+2]?=some (countInstr g a) := by simpa [X] using has 2 (by simp [X])
  let s1 := s.assign 0 1
  let s2 := s1.assign 28 (countWord g (s.mem 28))
  let s3 := s2.assign a (countWord g (s.mem a))
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,op0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1,nextCount (g:=g) s1 28 (by rwa [p1]) (by simp [s1,Config.assign])]
    have same : s1.mem 28=s.mem 28 := by simp [s1,Config.assign]
    rw [same]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2,nextCount (g:=g) s2 a (by rwa [p2]) (by simp [s2,s1,Config.assign])]
    have same : s2.mem a=s.mem a := by simp [s2,s1,Config.assign,show a≠28 by omega,show a≠0 by omega]
    rw [same]
  dsimp only; rw [len,r3]
  refine ⟨?_,?_,?_,?_⟩
  · simp [s3,s2,Config.assign,show 28≠a by omega]
  · change s3.mem a=countWord g (s.mem a); simp [s3,Config.assign]
  · intro j h0 h28 ha; change j≠a at ha; simp [s3,s2,s1,Config.assign,h0,h28,ha]
  · intro u hu
    have writes : Writes ({0,28,a} : Finset ℕ) X := by
      cases g <;> repeat first | exact writesZero | apply writesCons rfl (by simp)
    exact (straight ω s has pc writes u hu).1

private def zeroRun (xs : List ℕ) : Program := xs.map fun i => .sub i i i

private theorem zeroEffect {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (xs : List ℕ) :
    ∀ (e : ℕ) (s : Config w), PackedCodeAt P e (zeroRun xs) → s.pc=e →
    ∀ a, (run P ω s xs.length).mem a=if a∈xs then 0 else s.mem a := by
  induction xs with
  | nil => intro e s _ _ a; rfl
  | cons x xs ih =>
    intro e s link pc a
    have has : PackedCodeAt P e ([.sub x x x]++zeroRun xs) := link
    have first : P[s.pc]?=some (.sub x x x) := by rw [pc]; simpa using leftCode has 0 (by simp)
    let d := s.assign x 0
    have head : run P ω s 1=d := by change step P ω s=_; simp [step,first,d]
    have dpc : d.pc=e+1 := by simp [d,Config.assign,pc]
    have tail := ih (e+1) d (rightCode has) dpc a
    rw [List.length_cons,Nat.add_comm,forward,head,tail]
    by_cases h : a∈xs <;> by_cases q : a=x <;> simp [h,q,d,Config.assign]

private theorem finishExec {w} (R B e done : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (pc : s.pc=e) (link : PackedCodeAt P e ((finish R B done).emit e)) :
    let r := row R B
    let q := bucket R B
    let l := last R B
    let p := parent R B
    let d := run P ω s 5
    d.pc=done ∧ d.mem r=0 ∧ d.mem q=0 ∧ d.mem l=0 ∧ d.mem p=0 ∧
    (∀ a, a≠r → a≠q → a≠l → a≠p → d.mem a=s.mem a) ∧
    (∀ u<5, (run P ω s u).pc=e+u) := by
  let xs := [row R B,bucket R B,last R B,parent R B]
  let d := run P ω s 4
  have has : PackedCodeAt P e (zeroRun xs++[.jmp done]) := link
  have eff : ∀ a,d.mem a=if a∈xs then 0 else s.mem a := zeroEffect P ω xs e s (leftCode has) pc
  let work : Finset ℕ := xs.toFinset
  have writes : Writes work (zeroRun xs) := by
    intro op hop
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hop
    exact ⟨j,List.mem_toFinset.mpr hj,rfl⟩
  have tickPC (u : ℕ) (hu : u ≤ 4) : (run P ω s u).pc=e+u := (straight ω s (leftCode has) pc writes u hu).1
  have op : P[d.pc]?=some (.jmp done) := by rw [show d.pc=e+4 from tickPC 4 le_rfl]; simpa only [show (zeroRun xs).length=4 from rfl,Nat.add_zero,List.getElem?_cons_zero] using rightCode has 0 (by simp)
  have last : run P ω s 5={d with pc:=done} := by rw [next s 4]; change step P ω d=_; simp only [step,op]
  dsimp only; rw [last]
  refine ⟨rfl,?_,?_,?_,?_,?_,fun u hu => tickPC u (by omega)⟩
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · intro a ar aq al ap; rw [eff,if_neg (by simp [xs,ar,aq,al,ap])]

theorem solution : InstalledBankMetadataSpec :=
  ⟨fun R B e _ P ω s pages => idExec R B e P ω s pages,
   fun R b e _ g P ω s => countsExec R b e g P ω s,
   fun R B e done _ P ω s => finishExec R B e done P ω s⟩
