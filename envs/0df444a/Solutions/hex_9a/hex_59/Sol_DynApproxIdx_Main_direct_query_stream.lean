-- Prove2me | solution 1 for DynApproxIdx.Main.direct_query_stream
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:17:29.636166+00:00
-- url     : https://prove2.me/submissions/3f53f8b9-affe-4253-8abc-579bb39773a4

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM

open DynApproxIdx.Main DynBrooks

private def Frame {w : ℕ} (a b : Config w) : Prop :=
  b.coinPos = a.coinPos ∧ ∀ r, r≠0 → r≠1 → r≠3 → b.mem r = a.mem r

private theorem reflFrame {w : ℕ} (a : Config w) : Frame a a :=
  ⟨rfl,fun _ _ _ _ => rfl⟩

private theorem transFrame {w : ℕ} {a b d : Config w} (h : Frame a b) (g : Frame b d) : Frame a d :=
  ⟨g.1.trans h.1,fun r h0 h1 h3 => (g.2 r h0 h1 h3).trans (h.2 r h0 h1 h3)⟩

private theorem spaceFrame {w : ℕ} {a b : Config w} (h : Frame a b) : usedCells b ≤ usedCells a+3 := by
  let S := {i : ℕ | a.mem i ≠ 0}
  have sub : {i : ℕ | b.mem i ≠ 0} ⊆ insert 0 (insert 1 (insert 3 S)) := by
    intro i hi
    by_cases h0 : i=0
    · exact Or.inl h0
    by_cases h1 : i=1
    · exact Or.inr (Or.inl h1)
    by_cases h3 : i=3
    · exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr (fun hz => hi ((h.2 i h0 h1 h3).trans hz))))
  calc
    _ ≤ (insert 0 (insert 1 (insert 3 S))).encard := Set.encard_mono sub
    _ ≤ (insert 1 (insert 3 S)).encard+1 := Set.encard_insert_le _ _
    _ ≤ ((insert 3 S).encard+1)+1 := by gcongr; exact Set.encard_insert_le _ _
    _ ≤ ((S.encard+1)+1)+1 := by gcongr; exact Set.encard_insert_le _ _
    _ = _ := by change _ = S.encard + 3; rw [add_assoc,add_assoc]; rfl

private structure Seg {w : ℕ} (R : Program) (ω : ℕ → BitVec w) (a : Config w) (n : ℕ) (b : Config w) : Prop where
  last : run R ω a n = b
  ready : ∀ t < n, ¬IsCompleted R (run R ω a t)
  frame : ∀ t ≤ n, Frame a (run R ω a t)

private theorem addRun {w : ℕ} (R : Program) (ω : ℕ → BitVec w) (a : Config w) (t z : ℕ) :
    run R ω a (t+z) = run R ω (run R ω a t) z := by
  rw [Nat.add_comm t z,run,Function.iterate_add_apply]
  rfl

private theorem chain {w n m : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Seg R ω a n b) (g : Seg R ω b m c) : Seg R ω a (n+m) c := by
  refine ⟨by rw [addRun,h.last,g.last],?_,?_⟩
  · intro t ht
    by_cases e : t < n
    · exact h.ready _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      exact g.ready _ (by omega)
  · intro t ht
    by_cases e : t ≤ n
    · exact h.frame _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      have hframe := h.frame n le_rfl
      rw [h.last] at hframe
      exact transFrame hframe (g.frame _ (by omega))

private theorem tick {w : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (move : step R ω a = b) (ready : ¬IsCompleted R a) (frame : Frame a b) :
    Seg R ω a 1 b := by
  refine ⟨move,?_,?_⟩
  · intro t lt; have : t=0 := by omega
    subst t; exact ready
  · intro t ht; interval_cases t
    · exact reflFrame _
    · change Frame a (step R ω a)
      rw [move]; exact frame

private theorem subFrame {w : ℕ} (a : Config w) (r : ℕ) (v : BitVec w) (hr : r=0 ∨ r=1 ∨ r=3) :
    Frame a (a.assign r v) := by
  refine ⟨rfl,?_⟩
  intro i h0 h1 h3
  have hn : i≠r := by rcases hr with h|h|h <;> omega
  simp [Config.assign,Function.update_of_ne hn]

private theorem jump {w : ℕ} {R : Program} (ω : ℕ → BitVec w) (a : Config w) (pc : ℕ)
    (inst : R[a.pc]? = some (.jmp pc)) : Seg R ω a 1 {a with pc := pc} :=
  tick (by simp [step,inst]) (by simp [IsCompleted,inst]) (reflFrame a)

private theorem halfSign {w n : ℕ} (h : n<2^(w-1)) : (BitVec.ofNat w n).msb = false := by
  have high := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  simp [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n<2^w),h]

private theorem dec_succ {w : ℕ} (hw : 0<w) (n : ℕ) :
    BitVec.ofNat w (n+1)-1=BitVec.ofNat w n := by
  have h : 1<2^w := (Nat.one_lt_pow_iff (by omega : w≠0)).mpr (by decide)
  simpa using (BitVec.ofNat_sub_ofNat_of_le (w:=w) (n+1) 1 h (by omega))

private theorem testDecrease {w : ℕ} {R : Program} (ω : ℕ → BitVec w) (c : Config w)
    (r e target n : ℕ) (hr : r=0 ∨ r=1) (hw : 0<w) (hn : n<2^(w-1)) (hpc : c.pc=e)
    (counter : c.mem r=BitVec.ofNat w n) (one : c.mem 2=1)
    (zeroInst : R[e]?=some (.sub r r 2)) (branchInst : R[e+1]?=some (.bltz r target)) :
    let a := c.assign r (c.mem r-1)
    Seg R ω c 2 {a with pc := if n=0 then target else e+2} := by
  let a := c.assign r (c.mem r-1)
  have st : Seg R ω c 1 a := tick (by simp [step,hpc,zeroInst,one,a])
    (by simp [IsCompleted,hpc,zeroInst]) (subFrame _ _ _ (by rcases hr with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
  have apc : a.pc=e+1 := by simp [a,Config.assign,hpc]
  have ar : a.mem r=BitVec.ofNat w n-1 := by simp [a,Config.assign,counter]
  have sign : (a.mem r).msb=decide (n=0) := by
    rw [ar]
    cases n with
    | zero =>
      change ((0 : BitVec w)-1).msb = true
      rw [zero_sub]
      exact (congrArg BitVec.msb (BitVec.neg_one_eq_allOnes (w:=w))).trans (BitVec.msb_allOnes hw)
    | succ n =>
      rw [dec_succ hw,halfSign (by omega)]
      simp
  have second : Seg R ω a 1 {a with pc := if n=0 then target else e+2} :=
    tick (by by_cases h : n=0 <;> simp [step,apc,branchInst,sign,h,Nat.add_assoc])
      (by simp [IsCompleted,apc,branchInst]) (reflFrame a)
  exact chain st second

private theorem readDiscard {w : ℕ} {R : Program} (ω : ℕ → BitVec w) (a : Config w)
    (x : ℕ) (rest : List ℕ) (input : a.input=x::rest) (ins : R[a.pc]?=some (.read 3)) :
    Seg R ω a 1 {a.assign 3 (BitVec.ofNat w x) with input:=rest} :=
  tick (by simp [step,ins,input]) (by simp [IsCompleted,input]) (subFrame a 3 (BitVec.ofNat w x) (Or.inr (Or.inr rfl)))

private theorem emit {w : ℕ} {R : Program} (ω : ℕ → BitVec w) (a : Config w)
    (ins : R[a.pc]?=some (.write 1)) :
    Seg R ω a 1 {a with pc:=a.pc+1,output:=a.output++[(a.mem 1).toNat]} :=
  tick (by simp [step,ins]) (by simp [IsCompleted,ins]) (reflFrame a)

private theorem discardLoop {w : ℕ} {R : Program} (ω : ℕ → BitVec w) (e : ℕ)
    (I0 : R[e]?=some (.sub 0 0 2)) (I1 : R[e+1]?=some (.bltz 0 (e+4)))
    (I2 : R[e+2]?=some (.read 3)) (I3 : R[e+3]?=some (.jmp e))
    (hw : 0<w) (pat tail : List ℕ) (c : Config w)
    (hm : pat.length<2^(w-1)) (hpc : c.pc=e) (h0 : c.mem 0=BitVec.ofNat w pat.length)
    (h2 : c.mem 2=1) (hin : c.input=pat++tail) :
    ∃ d, Seg R ω c (4*pat.length+2) d ∧ d.pc=e+4 ∧ d.input=tail ∧ d.output=c.output ∧
      d.mem 1=c.mem 1 ∧ d.mem 2=1 := by
  induction pat generalizing c with
  | nil =>
    have st := testDecrease ω c 0 e (e+4) 0 (Or.inl rfl) hw hm hpc h0 h2 I0 I1
    refine ⟨_,st,rfl,?_,rfl,?_,?_⟩
    · simpa [Config.assign] using hin
    · simp [Config.assign]
    · simpa [Config.assign] using h2
  | cons x xs ih =>
    let a := {c.assign 0 (c.mem 0-1) with pc:=e+2}
    let b := {(a.assign 3 (BitVec.ofNat w x)) with input:=xs++tail}
    let d := {b with pc:=e}
    have st : Seg R ω c 2 a := by
      simpa only [List.length_cons, Nat.succ_ne_zero,if_false] using
        testDecrease ω c 0 e (e+4) (x::xs).length (Or.inl rfl) hw hm hpc h0 h2 I0 I1
    have rd : Seg R ω a 1 b := readDiscard ω a x (xs++tail) hin (by exact I2)
    have jp : Seg R ω b 1 d := jump ω b e (by simpa [b,a,Config.assign,Nat.add_assoc] using I3)
    have acc : Seg R ω c 4 d := chain (chain st rd) jp
    have hcnt : d.mem 0=BitVec.ofNat w xs.length := by
      simp [d,b,a,Config.assign,h0]
      exact dec_succ hw _
    have hone : d.mem 2=1 := by simp [d,b,a,Config.assign,h2]
    have hqs : d.mem 1=c.mem 1 := by simp [d,b,a,Config.assign]
    obtain ⟨last,suf,pc,inputs,outputs,keep,one⟩ := ih d (by simp at hm; omega) rfl hcnt hone rfl
    refine ⟨last,?_,pc,inputs,outputs,keep.trans hqs,one⟩
    convert chain acc suf using 1
    simp only [List.length_cons]
    omega

private theorem writeLoop {w : ℕ} {R : Program} (ω : ℕ → BitVec w) (e : ℕ)
    (I0 : R[e]?=some (.sub 1 1 2)) (I1 : R[e+1]?=some (.bltz 1 (e+4)))
    (I2 : R[e+2]?=some (.write 1)) (I3 : R[e+3]?=some (.jmp e))
    (hw : 0<w) (q : ℕ) (c : Config w)
    (hq : q<2^(w-1)) (hpc : c.pc=e) (h1 : c.mem 1=BitVec.ofNat w q) (h2 : c.mem 2=1) :
    ∃ d, Seg R ω c (4*q+2) d ∧ d.pc=e+4 ∧ d.input=c.input ∧
      d.output=c.output++(List.range q).reverse := by
  induction q generalizing c with
  | zero =>
    have st := testDecrease ω c 1 e (e+4) 0 (Or.inr rfl) hw hq hpc h1 h2 I0 I1
    exact ⟨_,st,rfl,rfl,by simp [Config.assign]⟩
  | succ q ih =>
    let a := {c.assign 1 (c.mem 1-1) with pc:=e+2}
    let b := {a with pc:=a.pc+1,output:=a.output++[(a.mem 1).toNat]}
    let d := {b with pc:=e}
    have st : Seg R ω c 2 a := by
      simpa only [Nat.succ_ne_zero,if_false] using
        testDecrease ω c 1 e (e+4) (q+1) (Or.inr rfl) hw hq hpc h1 h2 I0 I1
    have wr : Seg R ω a 1 b := emit ω a I2
    have jp : Seg R ω b 1 d := jump ω b e (by simpa [b,a,Nat.add_assoc] using I3)
    have acc : Seg R ω c 4 d := chain (chain st wr) jp
    have hval : a.mem 1=BitVec.ofNat w q := by
      simp [a,Config.assign,h1]
      exact dec_succ hw _
    have hword : q<2^w := by
      have := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
      omega
    have hvalNat : (a.mem 1).toNat=q := by simp [hval,Nat.mod_eq_of_lt hword]
    have hone : d.mem 2=1 := by simp [d,b,a,Config.assign,h2]
    obtain ⟨last,suf,pc,inputs,outputs⟩ := ih d (by omega) rfl hval hone
    refine ⟨last,?_,pc,inputs,?_⟩
    · convert chain acc suf using 1
      omega
    · change last.output=(c.output++[(a.mem 1).toNat])++(List.range q).reverse at outputs
      rw [hvalNat] at outputs
      simpa [List.range_succ,List.append_assoc] using outputs

theorem solution : DirectStreamSpec := by
  intro R e block w ω c pat tail q hw hm hq hpc h0 h1 h2 hin
  obtain ⟨first,read,pc1,input1,out1,keep,one⟩ := discardLoop ω e
    (by simpa [directStream] using block 0 (by decide))
    (by simpa [directStream] using block 1 (by decide))
    (by simpa [directStream] using block 2 (by decide))
    (by simpa [directStream] using block 3 (by decide)) hw pat tail c hm hpc h0 h2 hin
  obtain ⟨last,write,pc2,input2,out2⟩ := writeLoop ω (e+4)
    (by simpa [directStream] using block 4 (by decide))
    (by simpa [directStream,Nat.add_assoc] using block 5 (by decide))
    (by simpa [directStream,Nat.add_assoc] using block 6 (by decide))
    (by simpa [directStream,Nat.add_assoc] using block 7 (by decide))
    hw q first hq pc1 (keep.trans h1) one
  have join : Seg R ω c (4*(pat.length+q)+4) last := by
    convert chain read write using 1
    omega
  dsimp only
  rw [join.last]
  refine ⟨by simpa [Nat.add_assoc] using pc2,input2.trans input1,?_,join.ready,?_⟩
  · rw [out2,out1]
  · intro z hz
    have h := join.frame z hz
    exact ⟨h.1,h.2,spaceFrame h⟩
