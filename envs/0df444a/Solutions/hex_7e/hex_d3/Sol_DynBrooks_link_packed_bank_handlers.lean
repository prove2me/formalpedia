-- Prove2me | solution 1 for DynBrooks.link_packed_bank_handlers
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:26:50.244757+00:00
-- url     : https://prove2.me/submissions/13586a58-3ac5-40de-9744-845f82b6f00a

import Definitions.hex_11.hex_3c.Def_DynBrooks_PackedBankHandlers

open DynBrooks DynApproxIdx.Main

private def bounded (span : ℕ) (code : ℕ → BankInstr → Program) (start : ℕ) (L : BankProgram) : Prop :=
  ∀ (i : ℕ) (op : BankInstr), L[i]?=some op → (packedLinkChunk span code (start+i) op).length ≤ span

private theorem boundsTail {span start : ℕ} {code : ℕ → BankInstr → Program} {op : BankInstr}
    {L : BankProgram} (hb : bounded span code start (op::L)) : bounded span code (start+1) L := by
  intro i x h
  have hh := hb (i+1) x (by simpa using h)
  simpa only [Nat.succ_add, Nat.add_succ] using hh

private theorem linkedLength {span start : ℕ} {code : ℕ → BankInstr → Program} {L : BankProgram}
    (hb : bounded span code start L) : (packedLinkFrom span code start L).length=span*L.length := by
  induction L generalizing start with
  | nil => simp [packedLinkFrom]
  | cons op L ih =>
    have head := hb 0 op (by simp)
    simp only [Nat.add_zero] at head
    have tail := ih (boundsTail hb)
    simp only [packedLinkFrom,List.length_append,List.length_replicate,tail,List.length_cons,Nat.mul_succ]
    omega

private theorem linkedAt {span start : ℕ} {code : ℕ → BankInstr → Program} {L : BankProgram}
    (hb : bounded span code start L) {i : ℕ} {op : BankInstr} (hop : L[i]?=some op) :
    PackedCodeAt (packedLinkFrom span code start L) (span*i) (packedLinkChunk span code (start+i) op) := by
  induction L generalizing start i with
  | nil => simp at hop
  | cons x L ih =>
    have head := hb 0 x (by simp)
    simp only [Nat.add_zero] at head
    intro k hk
    cases i with
    | zero =>
      have he : x=op := by simpa using hop
      subst x
      simp only [Nat.add_zero] at hk ⊢
      simp only [packedLinkFrom,Nat.mul_zero,Nat.zero_add]
      rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left hk]
    | succ i =>
      have ht : L[i]?=some op := by simpa using hop
      have hyp := ih (boundsTail hb) ht
      have hc : start+(i+1) = start+1+i := by omega
      rw [hc] at hk ⊢
      have h := hyp k hk
      simp only [packedLinkFrom,Nat.mul_succ]
      have hlen : ((packedLinkChunk span code start x) ++
          List.replicate (span-(packedLinkChunk span code start x).length) Instr.halt).length=span := by
        simp; omega
      rw [List.getElem?_append_right (by rw [hlen]; omega),hlen]
      simpa only [show span*i+span+k-span=span*i+k by omega] using h

private theorem sizes {L : BankProgram} (H : PackedBankHandlers L) : bounded H.span H.code 0 L := by
  intro pc op h
  simp only [Nat.zero_add]
  cases op with
  | core ins => simpa [packedLinkChunk] using H.width
  | fetch b key dst | put b key dst | count b dst | pop b => exact H.size pc _ h trivial

private theorem atChunk {L : BankProgram} (H : PackedBankHandlers L) {i : ℕ} {op : BankInstr}
    (hop : L[i]?=some op) :
    PackedCodeAt (linkPackedBanks H) (H.span*i) (packedLinkChunk H.span H.code i op) := by
  simpa only [Nat.zero_add,linkPackedBanks] using linkedAt (sizes H) hop

private theorem outside {L : BankProgram} (H : PackedBankHandlers L) {i : ℕ} (h : L[i]? = none) :
    (linkPackedBanks H)[H.span*i]?=none := by
  apply List.getElem?_eq_none_iff.mpr
  rw [linkPackedBanks,linkedLength (sizes H)]
  exact Nat.mul_le_mul_left _ (List.getElem?_eq_none_iff.mp h)

private theorem readAt {L : BankProgram} (H : PackedBankHandlers L) (pc : ℕ) :
    (∃ i, (linkPackedBanks H)[H.span*pc]?=some (.read i)) ↔
      ∃ i, L[pc]?=some (.core (.read i)) := by
  cases ho : L[pc]? with
  | none => simp [outside H ho]
  | some op =>
    have hc := atChunk H ho
    cases op with
    | core ins =>
      have h := hc 0 (by simp [packedLinkChunk])
      simp only [Nat.add_zero,packedLinkChunk,List.getElem?_cons_zero] at h
      rw [h]
      cases ins <;> simp [Instr.linkPacked]
    | fetch b key dst | put b key dst | count b dst | pop b =>
      obtain ⟨hl,hn⟩ := H.entry pc _ ho trivial
      have h := hc 0 hl
      simp only [Nat.add_zero,packedLinkChunk] at h
      rw [h]
      simp [hn]

private theorem updated {w R : ℕ} {f g : ℕ → BitVec w}
    (h : ∀ a<R, g (packedCoreReg a) = f a) (i : ℕ) (x : BitVec w) (a : ℕ) (ha : a<R) :
    Function.update g (packedCoreReg i) x (packedCoreReg a) = Function.update f i x a := by
  by_cases he : a=i
  · subst a; simp
  · have hd : packedCoreReg a ≠ packedCoreReg i := by unfold packedCoreReg; omega
    rw [Function.update_of_ne hd,Function.update_of_ne he,h a ha]

private theorem viewAssign {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L)
    {b : BankConfig w} {s : Config w} (hw : H.w₀ ≤ w) (v : PackedRegData H.registers H.valid b s)
    (i : ℕ) (hi : i<H.registers) (x : BitVec w) :
    PackedRegData H.registers H.valid {b with cpu:=b.cpu.assign i x} (s.assign (packedCoreReg i) x) :=
  ⟨updated v.regs i x,H.preserve hw v.cells i hi x,v.input,v.output,v.coins⟩

private theorem coreFields {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L) (hd : L.direct)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (op : Instr)
    (hw : H.w₀ ≤ w) (v : PackedRegData H.registers H.valid b s) (hpc : s.pc = H.span*b.cpu.pc)
    (ho : L[b.cpu.pc]? = some (.core op)) (P : Program) (hhead : P[s.pc]?=some (op.linkPacked H.span)) :
    PackedRegData H.registers H.valid (bankStep L ω b) (step P ω s) ∧
      ((step P ω s).pc = H.span*(bankStep L ω b).cpu.pc ∨
        (step P ω s).pc = s.pc+1 ∧ (bankStep L ω b).cpu.pc=b.cpu.pc+1) := by
  have hb := H.bound _ _ ho
  have hm : BankInstr.core op ∈ L := List.mem_of_getElem? ho
  cases op with
  | one i =>
    have hi : i<H.registers := by simp only [Instr.linkRegBound] at hb; omega
    simp only [bankStep,ho,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,
      Instr.linkPacked,hhead]
    exact ⟨viewAssign H hw v i hi 1,Or.inr ⟨rfl,rfl⟩⟩
  | add i j k | sub i j k | mul i j k | udiv i j k | umod i j k | band i j k | bor i j k
  | bxor i j k | shl i j k | shr i j k =>
    simp only [Instr.linkRegBound] at hb
    have hi : i<H.registers := by omega
    have hj := v.regs j (by omega)
    have hk := v.regs k (by omega)
    simp only [bankStep,ho,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,
      hhead,Instr.linkPacked,hj,hk]
    exact ⟨viewAssign H hw v i hi _,Or.inr ⟨rfl,rfl⟩⟩
  | load i j => exact False.elim ((hd i j).1 hm)
  | store i j => exact False.elim ((hd i j).2 hm)
  | bltz i loc =>
    have hi : i<H.registers := by simp only [Instr.linkRegBound] at hb; omega
    simp only [bankStep,ho,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,
      hhead,Instr.linkPacked,v.regs i hi]
    cases hs : (b.cpu.mem i).msb
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨⟨v.regs,v.cells,v.input,v.output,v.coins⟩,Or.inr (by constructor <;> first | rfl | trivial)⟩
    · simp only [if_true]
      exact ⟨⟨v.regs,v.cells,v.input,v.output,v.coins⟩,Or.inl (by first | rfl | trivial)⟩
  | jmp loc =>
    simp only [bankStep,ho,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,
      hhead,Instr.linkPacked]
    exact ⟨⟨v.regs,v.cells,v.input,v.output,v.coins⟩,Or.inl (by first | rfl | trivial)⟩
  | coin i =>
    have hi : i<H.registers := by simp only [Instr.linkRegBound] at hb; omega
    simp only [bankStep,ho,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,
      hhead,Instr.linkPacked,v.coins]
    let va := viewAssign H hw v i hi (ω b.cpu.coinPos)
    exact ⟨⟨va.regs,va.cells,va.input,va.output,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩
  | read i =>
    have hi : i<H.registers := by simp only [Instr.linkRegBound] at hb; omega
    simp only [bankStep,ho,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,
      hhead,Instr.linkPacked,v.input]
    cases hs : b.cpu.input with
    | nil => exact ⟨v,Or.inl hpc⟩
    | cons x xs =>
      let va := viewAssign H hw v i hi (BitVec.ofNat w x)
      exact ⟨⟨va.regs,va.cells,rfl,va.output,va.coins⟩,Or.inr ⟨rfl,rfl⟩⟩
  | write i =>
    have hi : i<H.registers := by simp only [Instr.linkRegBound] at hb; omega
    simp only [bankStep,ho,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,
      hhead,Instr.linkPacked,v.regs i hi,v.output]
    exact ⟨⟨v.regs,v.cells,v.input,rfl,v.coins⟩,Or.inr (by constructor <;> first | rfl | trivial)⟩
  | halt =>
    simp only [bankStep,ho,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,
      hhead,Instr.linkPacked]
    exact ⟨v,Or.inl hpc⟩

private def boundary {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L)
    (b : BankConfig w) (s : Config w) : Prop :=
  s.pc=H.span*b.cpu.pc ∧ PackedRegData H.registers H.valid b s

private theorem completion {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L)
    {b : BankConfig w} {s : Config w} (hr : boundary H b s) :
    IsCompleted (linkPackedBanks H) s ↔ BankCompleted L b := by
  unfold IsCompleted BankCompleted
  rw [hr.1,hr.2.input,readAt H]

private def nativeProgress {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) : Prop :=
  let b' := bankStep L ω b
  let P := linkPackedBanks H
  b'.cells=b.cells ∧ ∃ t : ℕ, 0<t ∧ t≤2 ∧ boundary H b' (run P ω s t) ∧
    (∀ u<t, ¬IsCompleted P (run P ω s u)) ∧ ∀ u≤t,
      LeReal (usedCells (run P ω s u)) (H.C*(1+b.cells.support.card))

private theorem nativeNone {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (hw : H.w₀ ≤ w)
    (v : boundary H b s) (hn : ¬BankCompleted L b) (ho : L[b.cpu.pc]?=none) :
    nativeProgress H ω b s := by
  let P := linkPackedBanks H
  have hp : P[s.pc]?=none := by rw [v.1]; exact outside H ho
  have hs : step P ω s=s := by unfold step; rw [hp]
  have hb : bankStep L ω b = b := by simp [bankStep,ho]
  have hz : ¬IsCompleted P s := fun h => hn ((completion H v).mp h)
  have hspace := H.space hw v.2.cells
  change _ ∧ ∃ t : ℕ, 0<t ∧ t≤2 ∧ boundary H (bankStep L ω b) (run P ω s t) ∧ _ ∧ _
  rw [hb]
  refine ⟨rfl,1,by decide,by decide,?_,?_,?_⟩
  · change boundary H b (step P ω s)
    rwa [hs]
  · intro u hu
    have hu' : u=0 := by omega
    subst u
    exact hz
  · intro u hu
    rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
    · exact hspace
    · change LeReal (usedCells (step P ω s)) _
      rwa [hs]

private theorem nativeCore {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L) (hd : L.direct)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (op : Instr)
    (hw : H.w₀ ≤ w) (v : boundary H b s) (hn : ¬BankCompleted L b)
    (ho : L[b.cpu.pc]?=some (.core op)) : nativeProgress H ω b s := by
  let P := linkPackedBanks H
  let b' := bankStep L ω b
  let d := step P ω s
  have hc := atChunk H ho
  have hhead : P[s.pc]?=some (op.linkPacked H.span) := by
    rw [v.1]
    simpa [packedLinkChunk] using hc 0 (by simp [packedLinkChunk])
  have hjump : P[s.pc+1]?=some (.jmp (H.span*(b.cpu.pc+1))) := by
    rw [v.1]
    simpa [packedLinkChunk] using hc 1 (by simp [packedLinkChunk])
  obtain ⟨vd,hdpc⟩ := coreFields H hd ω b s op hw v.2 v.1 ho P hhead
  have hcells : b'.cells=b.cells := by simp [b',bankStep,ho]
  have hz : ¬IsCompleted P s := fun h => hn ((completion H v).mp h)
  have hspace := H.space hw v.2.cells
  have hdspace : LeReal (usedCells d) (H.C*(1+b.cells.support.card)) := by
    rw [← hcells]
    exact H.space hw vd.cells
  change _ ∧ ∃ t : ℕ, 0<t ∧ t≤2 ∧ boundary H b' (run P ω s t) ∧ _ ∧ _
  refine ⟨hcells,?_⟩
  rcases hdpc with halign | ⟨hmid,hnext⟩
  · refine ⟨1,by decide,by decide,⟨halign,vd⟩,?_,?_⟩
    · intro u hu
      have hu' : u=0 := by omega
      subst u; exact hz
    · intro u hu
      rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
      · exact hspace
      · exact hdspace
  · have hj : P[d.pc]?=some (.jmp (H.span*(b.cpu.pc+1))) := by rw [hmid,hjump]
    have hjstep : step P ω d={d with pc:=H.span*(b.cpu.pc+1)} := by unfold step; rw [hj]
    have hm : ¬ IsCompleted P d := by
      rintro ⟨⟨i,hi⟩,_⟩
      rw [hj] at hi
      cases hi
    refine ⟨2,by decide,by decide,?_,?_,?_⟩
    · change boundary H b' (step P ω d)
      rw [hjstep]
      exact ⟨congrArg (H.span*·) hnext.symm,⟨vd.regs,vd.cells,vd.input,vd.output,vd.coins⟩⟩
    · intro u hu
      rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
      · exact hz
      · exact hm
    · intro u hu
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl
      · exact hspace
      · exact hdspace
      · change LeReal (usedCells (step P ω d)) _
        rw [hjstep]
        exact hdspace

private def advancement {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) : Prop :=
  let b' := bankStep L ω b
  let j := b.cells.support.card
  let j' := b'.cells.support.card
  let P := linkPackedBanks H
  let cap := bankFits H.E w j ∧ bankFits H.E w j'
  ((∀ n, ¬ IsCompleted P (run P ω s n)) ∧ ¬cap) ∨
  ∃ t : ℕ, 0<t ∧ boundary H b' (run P ω s t) ∧ (∀ u<t, ¬IsCompleted P (run P ω s u)) ∧
    (cap → (t : ℝ) ≤ H.C*((Nat.clog 2 (max j j'+2) : ℝ)+1)^2 ∧
      ∀ u≤t, LeReal (usedCells (run P ω s u)) (H.C*(1+max j j')))

private theorem fromNative {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (h : nativeProgress H ω b s) :
    advancement H ω b s := by
  obtain ⟨he,t,ht,hsmall,hr,hn,hs⟩ := h
  refine Or.inr ⟨t,ht,hr,hn,fun _ => ⟨?_,?_⟩⟩
  · have hsmall' : (t : ℝ) ≤ 2 := by exact_mod_cast hsmall
    have hC := H.factor
    have a : ∀ n : ℕ, (1 : ℝ) ≤ ((n : ℝ)+1)^2 := by
      intro n
      nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
    exact hsmall'.trans (hC.trans (le_mul_of_one_le_right (by linarith) (a _)))
  · simpa only [he,max_self] using hs

private theorem fromBank {w : ℕ} {L : BankProgram} (H : PackedBankHandlers L)
    (ω : ℕ → BitVec w) (b : BankConfig w) (s : Config w) (op : BankInstr)
    (hw : H.w₀ ≤ w) (hr : boundary H b s) (ho : L[b.cpu.pc]?=some op) (hd : isPackedBankOp op) :
    advancement H ω b s := by
  have hc : PackedCodeAt (linkPackedBanks H) s.pc (H.code b.cpu.pc op) := by
    rw [hr.1]
    have h := atChunk H ho
    cases op with
    | core _ => contradiction
    | _ => exact h
  rcases H.execute ω b s op _ hw ho hd hr.1 hr.2 hc with h | ⟨t,ht,hpc,hv,hfirst,hcap⟩
  · exact Or.inl h
  · exact Or.inr ⟨t,ht,⟨hpc,hv⟩,hfirst,hcap⟩

theorem solution (L : BankProgram) (hd : L.direct) (H : PackedBankHandlers L) (w : ℕ)
    (hw : H.w₀ ≤ w) : Nonempty (BankStepEncoding L (linkPackedBanks H) H.E H.C w) := by
  refine ⟨{ rel := boundary H
            init := ?_
            feed := ?_
            output := fun hr => hr.2.output
            completed := completion H
            boundarySpace := fun hr => H.space hw hr.2.cells
            advance := ?_ }⟩
  · intro inp
    exact ⟨by simp [bankInit,initConfig],⟨fun _ _ => rfl,H.zero w hw,rfl,rfl,rfl⟩⟩
  · intro b s hr xs
    exact ⟨hr.1,⟨hr.2.regs,hr.2.cells,rfl,hr.2.output,hr.2.coins⟩⟩
  · intro ω b s hr hn
    change advancement H ω b s
    cases ho : L[b.cpu.pc]? with
    | none => exact fromNative H ω b s (nativeNone H ω b s hw hr hn ho)
    | some op =>
      cases op with
      | core ins => exact fromNative H ω b s (nativeCore H hd ω b s ins hw hr hn ho)
      | _ => exact fromBank H ω b s _ hw hr ho trivial
