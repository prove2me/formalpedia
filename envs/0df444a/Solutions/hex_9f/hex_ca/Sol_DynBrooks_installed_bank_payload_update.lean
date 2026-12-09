-- Prove2me | solution 1 for DynBrooks.installed_bank_payload_update
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:22:22.553009+00:00
-- url     : https://prove2.me/submissions/d0795e92-bd1a-46a7-a6d5-adb9125acbda

import Definitions.hex_80.hex_4b.Def_DynBrooks_InstalledBankPayload

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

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

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem pbound (pages : List ℕ) (k : ℕ) : pageNumber pages k ≤ pages.length := by
  by_cases hm : k∈pages
  · simpa [pageNumber,hm] using List.idxOf_lt_length_of_mem hm
  · simp [pageNumber,hm]

private theorem payloadField {w base stride : ℕ} (mem : ℕ → BitVec w) (pages : List ℕ)
    (dir : ∀j,(mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j)) (b k : ℕ) :
    payloadAddress mem base b k = packedPageField base stride (pageNumber pages (directorySlot k)) (4*b+k%2) := by
  rw [payloadAddress,dir]; unfold packedPageField payloadLane; ring

private theorem highField {R B i f : ℕ} : 32 ≤ packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
  unfold packedPageField sharedBankBase; omega

private theorem evenField (base stride i f : ℕ) : packedPageField base stride i f%2=0 := by
  simp [packedPageField]

private theorem rawDisjoint {R B b b' : ℕ} (hb : b<B) (hb' : b'<B) (j r k : ℕ) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) j (4*b'+k%2)≠
    packedPageField (sharedBankBase R B) (sharedBankStride B) r (4*b+2) := by
  have sm := Nat.mod_lt k (by decide : 0<2)
  apply disjointFields
  · unfold sharedBankStride; omega
  · unfold sharedBankStride; omega
  · omega

private theorem shape (R B b e : ℕ) :
    (payloadUpdate R B b).emit e=packedLiteral 8 (payloadLane (sharedBankBase R B) b)++
      (bankPayloadPutBlock++bankPageMinimumBlock) := by
  simp only [payloadUpdate,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,RelocatableBankBlock.seq,
    RelocatableBankBlock.simple,RelocatableBankBlock.literal,List.append_nil]

private theorem size (R B b : ℕ) :
    (payloadUpdate R B b).size=(packedLiteral 8 (payloadLane (sharedBankBase R B) b)).length+8+17 := by
  simpa only [shape,List.length_append,show bankPayloadPutBlock.length=8 from rfl,show bankPageMinimumBlock.length=17 from rfl,Nat.add_assoc]
    using ((payloadUpdate R B b).length 0).symm

theorem solution (hput : PackedPutSpec) (hmin : RawBankPageMinimumSpec) : InstalledBankPayloadSpec := by
  intro R B b hb P e w ω s cells pages
  dsimp only; intro hw pc link view dir present fit
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let lane := payloadLane base b
  let L := packedLiteral 8 lane
  let d1 := run P ω s L.length
  let d2 := run P ω d1 8
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let r := pageNumber pages q
  let a := packedPageField base stride r (4*b+k%2)
  let m := packedPageField base stride r (4*b+2)
  let after := cells.update (b,k) (s.mem 10)
  have link' : PackedCodeAt P e (L++(bankPayloadPutBlock++bankPageMinimumBlock)) := shape R B b e ▸ link
  have pre := leftCode link'
  have rest := rightCode link'
  have s1 := straight ω s pre pc (literalWrites 8 lane) L.length le_rfl
  have fr1 (j : ℕ) (h0 : j≠0) (h8 : j≠8) : d1.mem j=s.mem j := s1.2.1 j (by simp [h0,h8])
  have d1six : d1.mem 6=s.mem 6 := fr1 6 (by decide) (by decide)
  have d1ten : d1.mem 10=s.mem 10 := fr1 10 (by decide) (by decide)
  have height : 16 ≤ base := by dsimp [base,sharedBankBase]; omega
  have stepSize : 4*B ≤ stride := by dsimp [stride,sharedBankStride]; omega
  have rowBound := pbound pages q
  have hf : 4*b+2<stride := by dsimp [stride,sharedBankStride]; omega
  have mFits : m<2^w := fieldBound fit (by dsimp [r]; omega) hf
  have laneSmall : lane ≤ m := by dsimp [lane,m,packedPageField,payloadLane]; omega
  have laneFits : lane<2^w := lt_of_le_of_lt laneSmall mFits
  have w8 : (d1.mem 8).toNat=lane := by
    change ((run P ω s L.length).mem 8).toNat=lane
    rw [literalWord P ω 8 lane (by decide) s pre pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt laneFits]
  have od1 (j : ℕ) : d1.mem (directorySlot j)=s.mem (directorySlot j) := by
    have := slot_odd j; exact fr1 _ (by omega) (by omega)
  have dir1 (j : ℕ) : (d1.mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j) := by
    rw [od1]; exact dir j
  have view1 : BankPayloadView base B d1 cells := by
    intro b' hb' k' hk
    have h := view b' hb' k' hk
    have n := payloadField (base:=base) s.mem pages dir b' k'
    have g : 32 ≤ payloadAddress s.mem base b' k' := n ▸ highField
    have same : payloadAddress d1.mem base b' k'=payloadAddress s.mem base b' k' := by simp only [payloadAddress,od1]
    dsimp only; rw [same,fr1 _ (by omega) (by omega)]; exact h
  have addr : payloadAddress d1.mem base b (d1.mem 6).toNat=a := by rw [d1six]; exact payloadField _ _ dir1 _ _
  have s2 := hput P (e+L.length) base B stride b pages (leftCode rest)
    (by omega) hb stepSize w ω d1 cells hw s1.1 w8 view1 dir1 (by rwa [d1six])
  dsimp only at s2
  rw [addr,d1six,d1ten] at s2
  obtain ⟨_,value,view2,_,s2tick⟩ := s2
  have f2 := (s2tick 8 le_rfl).2.1
  have pc2 := (s2tick 8 le_rfl).1
  have abig : 32 ≤ a := highField
  have mbig : 32 ≤ m := highField
  have evenA : a%2=0 := evenField _ _ _ _
  have evenM : m%2=0 := evenField _ _ _ _
  have six : d2.mem 6=s.mem 6 := (f2 6 (by decide) (by decide) (by decide) (by omega)).trans d1six
  have od2 (j : ℕ) : d2.mem (directorySlot j)=d1.mem (directorySlot j) := by
    have := slot_odd j; exact f2 _ (by omega) (by omega) (by omega) (by omega)
  have dir2 (j : ℕ) : (d2.mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j) := by rw [od2]; exact dir1 j
  have w82 : (d2.mem 8).toNat=lane := (congrArg BitVec.toNat (f2 8 (by decide) (by decide) (by decide) (by omega))).trans w8
  have rawAddr : (d2.mem (directorySlot (d2.mem 6).toNat)).toNat+payloadLane base b+4=m := by
    rw [six,dir2]; dsimp [m,r,q,k,lane,packedPageField,payloadLane]; ring
  have raw := hmin P (e+L.length+8) (rightCode rest) w base B b ω d2 after hw height hb pc2 w82 view2
  dsimp only at raw
  have bound : (d2.mem (directorySlot (d2.mem 6).toNat)).toNat+payloadLane base b+4<2^w := rawAddr ▸ mFits
  specialize raw bound
  rw [rawAddr,six] at raw
  obtain ⟨minimum,_,_,f3,_,t3⟩ := raw
  let d3 := run P ω d2 17
  have od3 (j : ℕ) : d3.mem (directorySlot j)=d2.mem (directorySlot j) := by
    have := slot_odd j; exact f3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have view3 : BankPayloadView base B d3 after := by
    intro b' hb' k' hk
    have old := view2 b' hb' k' hk
    have formula := payloadField (base:=base) d2.mem pages dir2 b' k'
    have high : 32 ≤ payloadAddress d2.mem base b' k' := formula ▸ highField
    have other : payloadAddress d2.mem base b' k'≠m := by rw [formula]; exact rawDisjoint hb hb' _ _ _
    have same : payloadAddress d3.mem base b' k'=payloadAddress d2.mem base b' k' := by simp only [payloadAddress,od3]
    dsimp only; rw [same,f3 _ (by omega) (by omega) (by omega) (by omega) (by omega) other]; exact old
  have total : run P ω s (payloadUpdate R B b).size=d3 := by rw [size,forward,forward]
  rw [total]
  refine ⟨view3,?_,minimum,?_,?_⟩
  · have ne : a≠m := rawDisjoint hb hb _ _ _
    exact (f3 a (by omega) (by omega) (by omega) (by omega) (by omega) ne).trans value
  · intro j h0 h2 h4 h8 h12 h14 nA nM
    exact (f3 j h0 h2 h4 h12 h14 nM).trans ((f2 j h0 h2 h4 nA).trans (fr1 j h0 h8))
  · intro u hu
    have ticks : (payloadUpdate R B b).size=L.length+8+17 := size _ _ _
    by_cases h : u ≤ L.length
    · exact (straight ω s pre pc (literalWrites 8 lane) u h).1
    · by_cases mid : u ≤ L.length+8
      · let j := u-L.length
        have uj : u=L.length+j := by dsimp [j]; omega
        have j8 : j ≤ 8 := by omega
        rw [uj,forward]
        simpa only [Nat.add_assoc] using (s2tick j j8).1
      · let j := u-(L.length+8)
        have uj : u=L.length+8+j := by dsimp [j]; omega
        have j17 : j ≤ 17 := by omega
        rw [uj,forward,forward]
        simpa only [Nat.add_assoc] using (t3 j j17).1
