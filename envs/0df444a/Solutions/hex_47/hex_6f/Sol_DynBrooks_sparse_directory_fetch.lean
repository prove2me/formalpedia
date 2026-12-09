-- Prove2me | solution 1 for DynBrooks.sparse_directory_fetch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:16:32.357573+00:00
-- url     : https://prove2.me/submissions/0001d5ed-6d7e-4653-9c7e-8eec9537aa91

import Definitions.hex_48.hex_ff.Def_DynBrooks_BankDirectory

open DynBrooks DynApproxIdx.Main

private def regs (dst : ℕ) : Finset ℕ := {0,2,4,dst}

private theorem slot_odd (k : ℕ) : directorySlot k % 2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem disjoint_dir (k dst : ℕ) (even : dst%2 = 0) : directorySlot k ∉ regs dst := by
  have := slot_odd k
  simp [regs]
  omega

private theorem disjoint_data {base dst : ℕ} (ht : 10 ≤ dst) (hd : dst < 2*base)
    {w : ℕ} (mem : ℕ → BitVec w) (b k : ℕ) : payloadAddress mem base b k ∉ regs dst := by
  simp [regs,payloadAddress,payloadLane]
  omega

private structure Frame {w : ℕ} (c d : Config w) (R : Finset ℕ) (t : ℕ) : Prop where
  pc : d.pc = c.pc+t
  mem : ∀ i ∉ R, d.mem i = c.mem i
  input : d.input = c.input
  output : d.output = c.output
  coins : d.coinPos = c.coinPos
  written : d.written ⊆ R ∪ c.written

private theorem Frame.start {w : ℕ} (c : Config w) (R : Finset ℕ) : Frame c c R 0 :=
  ⟨rfl, fun _ _ => rfl, rfl,rfl,rfl,Finset.subset_union_right⟩

private theorem Frame.assign {w t : ℕ} {c d : Config w} {R : Finset ℕ} (h : Frame c d R t)
    (i : ℕ) (hi : i ∈ R) (v : BitVec w) : Frame c (d.assign i v) R (t+1) := by
  refine ⟨by simp [Config.assign,h.pc,Nat.add_assoc],?_,h.input,h.output,h.coins,?_⟩
  · intro j hj
    have ne : j ≠ i := fun e => hj (e ▸ hi)
    simpa [Config.assign,Function.update_of_ne ne] using h.mem j hj
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union.mpr (Or.inl hi),h.written⟩

private theorem Frame.space {w t : ℕ} {c d : Config w} {R : Finset ℕ} (h : Frame c d R t) :
    usedCells d ≤ usedCells c + R.card := by
  let S := {i : ℕ | c.mem i ≠ 0}
  have sub : {i : ℕ | d.mem i ≠ 0} ⊆ S ∪ (R : Set ℕ) := by
    intro i hi
    by_cases hr : i ∈ R
    · exact Or.inr hr
    · exact Or.inl (by simpa [S,h.mem i hr] using hi)
  simpa [usedCells,S] using (Set.encard_mono sub).trans (Set.encard_union_le S R)

private theorem Frame.view {w t dst base banks : ℕ} {c d : Config w} {cells}
    (h : Frame c d (regs dst) t) (hd : 10 ≤ dst) (bound : dst < 2*base) (even : dst%2=0)
    (view : BankPayloadView base banks c cells) : BankPayloadView base banks d cells := by
  intro b hb k hk
  have he : payloadAddress d.mem base b k = payloadAddress c.mem base b k := by
    unfold payloadAddress
    rw [h.mem _ (disjoint_dir k dst even)]
  dsimp only
  rw [he,h.mem _ (disjoint_data hd bound _ _ _)]
  exact view b hb k hk

private theorem clock_next {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P η c (t+1) = step P η (run P η c t) := Function.iterate_succ_apply' _ _ _

theorem solution : SparseFetchSpec := by
  intro P entry dst base banks bank block hd even bound hb w ω c cells hw hpc hlane view
  let X := c.mem 6
  let K := X.toNat
  let Z := X ||| 1
  let parity := X &&& 1
  let page := c.mem (directorySlot K)
  let A := payloadAddress c.mem base bank K
  have hk : K < 2^w := X.toNat_lt_twoPow_of_le le_rfl
  have viewK := view bank hb K hk
  have hdir : Z.toNat = directorySlot K := by simp [Z,K,directorySlot,BitVec.toNat_one hw]
  have hpar : parity.toNat = K%2 := by simp [parity,K,BitVec.toNat_one hw]
  have address : ((page + (parity+parity)) + c.mem 8).toNat = A := by
    have hex : page+(parity+parity)+c.mem 8 =
        BitVec.ofNat w (page.toNat + (parity.toNat+parity.toNat) + (c.mem 8).toNat) := by
      simp only [← BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat,BitVec.setWidth_eq]
    have hn : page.toNat + (parity.toNat+parity.toNat) + (c.mem 8).toNat = A := by
      simp only [A,payloadAddress,← hlane,← hpar,page]
      omega
    rw [hex,hn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt viewK.1]
  have safe6 : 6 ∉ regs dst := by simp [regs]; omega
  have safe8 : 8 ∉ regs dst := by simp [regs]; omega
  have f0 := Frame.start c (regs dst)
  have i0 : P[entry]? = some (.one 0) := by
    simpa [bankFetchBlock] using block 0 (by decide)
  have i1 : P[entry+1]? = some (.bor 2 6 0) := by
    simpa [bankFetchBlock] using block 1 (by decide)
  have i2 : P[entry+2]? = some (.load 2 2) := by
    simpa [bankFetchBlock] using block 2 (by decide)
  have i3 : P[entry+3]? = some (.band 4 6 0) := by
    simpa [bankFetchBlock] using block 3 (by decide)
  have i4 : P[entry+4]? = some (.add 4 4 4) := by
    simpa [bankFetchBlock] using block 4 (by decide)
  have i5 : P[entry+5]? = some (.add 2 2 4) := by
    simpa [bankFetchBlock] using block 5 (by decide)
  have i6 : P[entry+6]? = some (.add 2 2 8) := by
    simpa [bankFetchBlock] using block 6 (by decide)
  have i7 : P[entry+7]? = some (.load dst 2) := by
    simpa [bankFetchBlock] using block 7 (by decide)

  let s1 := c.assign 0 (1)
  have f1 : Frame c s1 (regs dst) 1 := f0.assign 0 (by simp [regs]) _
  let s2 := s1.assign 2 (Z)
  have f2 : Frame c s2 (regs dst) 2 := f1.assign 2 (by simp [regs]) _
  let s3 := s2.assign 2 (page)
  have f3 : Frame c s3 (regs dst) 3 := f2.assign 2 (by simp [regs]) _
  let s4 := s3.assign 4 (parity)
  have f4 : Frame c s4 (regs dst) 4 := f3.assign 4 (by simp [regs]) _
  let s5 := s4.assign 4 (parity+parity)
  have f5 : Frame c s5 (regs dst) 5 := f4.assign 4 (by simp [regs]) _
  let s6 := s5.assign 2 (page+(parity+parity))
  have f6 : Frame c s6 (regs dst) 6 := f5.assign 2 (by simp [regs]) _
  let s7 := s6.assign 2 (page+(parity+parity)+c.mem 8)
  have f7 : Frame c s7 (regs dst) 7 := f6.assign 2 (by simp [regs]) _
  let s8 := s7.assign dst (c.mem A)
  have f8 : Frame c s8 (regs dst) 8 := f7.assign dst (by simp [regs]) _

  have r1 : run P ω c 1 = s1 := by
    change step P ω c = _
    simp [step,hpc,i0,s1]
  have r2 : run P ω c 2 = s2 := by
    rw [clock_next P ω c 1,r1]
    have v6 : s1.mem 6 = c.mem 6 := f1.mem 6 safe6
    have v0 : s1.mem 0 = 1 := by simp [s1,Config.assign]
    simp [step,f1.pc,hpc,i1,v6,v0,s2,Z,X]
  have r3 : run P ω c 3 = s3 := by
    rw [clock_next P ω c 2,r2]
    have v2 : s2.mem 2 = Z := by simp [s2,Config.assign]
    simp [step,f2.pc,hpc,i2,v2,s3,hdir,f2.mem _ (disjoint_dir K dst even),page]
  have r4 : run P ω c 4 = s4 := by
    rw [clock_next P ω c 3,r3]
    have v6 : s3.mem 6 = c.mem 6 := f3.mem 6 safe6
    have v0 : s3.mem 0 = 1 := by simp [s3,s2,s1,Config.assign]
    simp [step,f3.pc,hpc,i3,v6,v0,s4,parity,X]
  have r5 : run P ω c 5 = s5 := by
    rw [clock_next P ω c 4,r4]
    have v4 : s4.mem 4 = parity := by simp [s4,Config.assign]
    simp [step,f4.pc,hpc,i4,v4,s5]
  have r6 : run P ω c 6 = s6 := by
    rw [clock_next P ω c 5,r5]
    have v2 : s5.mem 2 = page := by simp [s5,s4,s3,Config.assign]
    have v4 : s5.mem 4 = parity+parity := by simp [s5,Config.assign]
    simp [step,f5.pc,hpc,i5,v2,v4,s6]
  have r7 : run P ω c 7 = s7 := by
    rw [clock_next P ω c 6,r6]
    have v2 : s6.mem 2 = page+(parity+parity) := by simp [s6,Config.assign]
    have v8 : s6.mem 8 = c.mem 8 := f6.mem 8 safe8
    simp [step,f6.pc,hpc,i6,v2,v8,s7]
  have r8 : run P ω c 8 = s8 := by
    rw [clock_next P ω c 7,r7]
    have v2 : s7.mem 2 = page+(parity+parity)+c.mem 8 := by simp [s7,Config.assign]
    have readA : s7.mem A = c.mem A := f7.mem A (disjoint_data hd bound c.mem bank K)
    simp [step,f7.pc,hpc,i7,v2,s8,address,readA]

  refine ⟨?_,?_⟩
  · rw [r8]
    simpa [s8,Config.assign] using viewK.2
  · intro z hz
    have h : Frame c (run P ω c z) (regs dst) z := by
      interval_cases z <;> (try simp only [r1,r2,r3,r4,r5,r6,r7,r8]) <;> assumption
    have rn : (regs dst).card = 4 := by
      simp [regs,show 0≠dst by omega,show 2≠dst by omega,show 4≠dst by omega]
    refine ⟨h.pc.trans (by rw [hpc]),h.view hd bound even view,?_,h.input,h.output,h.coins,?_,?_⟩
    · intro a h0 h2 h4 hx
      exact h.mem a (by simp [regs,h0,h2,h4,hx])
    · simpa [regs] using h.written
    · simpa [rn] using h.space

