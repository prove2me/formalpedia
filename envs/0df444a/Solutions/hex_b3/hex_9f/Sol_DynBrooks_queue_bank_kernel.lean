-- Prove2me | solution 1 for DynBrooks.queue_bank_kernel
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:20:10.973611+00:00
-- url     : https://prove2.me/submissions/c5a84eee-219e-48be-bcb8-7bd997a7abce

import Definitions.hex_f4.hex_59.Def_DynBrooks_QueueBankKernel

open DynBrooks

private theorem nextBank {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (n : ℕ) :
    bankRun L ω c (n+1) = bankStep L ω (bankRun L ω c n) :=
  Function.iterate_succ_apply' _ _ _

private theorem coreAdd {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (i j k : ℕ) (h : L[c.cpu.pc]? = some (.core (.add i j k))) :
    bankStep L ω c = {c with cpu:=c.cpu.assign i (c.cpu.mem j + c.cpu.mem k)} := by
  simp [bankStep, h, step, List.getElem?_map, BankInstr.coreOpcode]

private theorem fetchStep {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (b : ℕ) (key : BankKey) (dst : ℕ) (h : L[c.cpu.pc]? = some (.fetch b key dst)) :
    bankStep L ω c = {c with cpu:=c.cpu.assign dst (c.cells (b,key.eval c.cpu))} := by
  simp [bankStep,h]

private theorem putStep {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (b : ℕ) (key : BankKey) (src : ℕ) (h : L[c.cpu.pc]? = some (.put b key src)) :
    bankStep L ω c = ⟨{c.cpu with pc:=c.cpu.pc+1},c.cells.update (b,key.eval c.cpu) (c.cpu.mem src)⟩ := by
  simp [bankStep,h]

private theorem bankSpace {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (key : ℕ × ℕ) (v : BitVec w) :
    (f.update key v).support.card ≤ f.support.card+1 :=
  (Finset.card_le_card (Finsupp.support_update_subset f key (b:=v))).trans (Finset.card_insert_le _ _)

private theorem eraseSpace {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (key : ℕ × ℕ) :
    (f.update key 0).support.card ≤ f.support.card := by
  rw [Finsupp.support_update_zero]
  exact Finset.card_erase_le

private theorem readWrite {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b a : ℕ) (x : QueueSlot w)
    (i : ℕ) : queueRead (queueWrite f b a x) b i = if i=a then x else queueRead f b i := by
  cases x
  by_cases h : i=a
  · subst i; simp [queueRead,queueWrite,Finsupp.update_apply]
  · simp [queueRead,queueWrite,Finsupp.update_apply,h]

private theorem pushContents {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b h : ℕ) (v : QueueSlot w)
    (xs : List (QueueSlot w)) (H : ∀ a, queueRead f b a = if h ≤ a then (xs[a-h]?).getD default else default)
    (i : ℕ) : queueRead (queueWrite f b (h+xs.length) v) b i =
       if h ≤ i then ((xs++[v])[i-h]?).getD default else default := by
  rw [readWrite]
  by_cases hi : h ≤ i
  · rw [if_pos hi]
    rcases lt_trichotomy i (h+xs.length) with hl | rfl | hg
    · simpa [if_neg (ne_of_lt hl),List.getElem?_append_left (by omega : i-h<xs.length),hi] using H i
    · simp
    · have hskip : ¬ i-h-xs.length=0 := by omega
      simp [if_neg (ne_of_gt hg),H,hi,List.getElem?_append_right (by omega : xs.length ≤ i-h),
        List.getElem?_eq_none (by omega : xs.length ≤ i-h),hskip]
  · have hn : i ≠ h+xs.length := by omega
    simp [hn,H,hi]

private theorem popContents {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b h : ℕ) (v : QueueSlot w)
    (xs : List (QueueSlot w)) (H : ∀ a, queueRead f b a = if h ≤ a then ((v::xs)[a-h]?).getD default else default)
    (i : ℕ) : queueRead (queueWrite f b h default) b i =
      if h+1 ≤ i then (xs[i-(h+1)]?).getD default else default := by
  rw [readWrite]
  rcases lt_trichotomy i h with hl | rfl | hg
  · simp [H,show ¬ h ≤ i by omega,show ¬ h+1 ≤ i by omega]
  · simp
  · have he : i-h = i-(h+1)+1 := by omega
    simp [if_neg (ne_of_gt hg),H,show h ≤ i by omega,show h+1 ≤ i by omega,he]

theorem solution : QueueBankKernelSpec := by
  intro L entry b w ω c head hpc
  constructor
  · intro jobs hrep hwidth link
    obtain ⟨h0,h1,h2,h3,hcells⟩ := hrep
    have haddr : (c.cpu.mem 1).toNat = head+jobs.length := by
      rw [h1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have l0 : L[entry+0]? = some (.put b (.reg 1) 4) := link 0 (by simp [queuePush])
    let c1 : BankConfig w := ⟨{c.cpu with pc:=c.cpu.pc+1},c.cells.update (b,(c.cpu.mem 1).toNat) (c.cpu.mem 4)⟩
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      apply putStep b (.reg 1) 4
      change L[c.cpu.pc+0]? = _
      rw [hpc]
      exact l0
    have l1 : L[entry+1]? = some (.put (b+1) (.reg 1) 5) := link 1 (by simp [queuePush])
    let c2 : BankConfig w := ⟨{c1.cpu with pc:=c1.cpu.pc+1},c1.cells.update ((b+1),(c1.cpu.mem 1).toNat) (c1.cpu.mem 5)⟩
    have r2 : bankRun L ω c 2 = c2 := by
      rw [show 2 = 1+1 from rfl, nextBank, r1]
      apply putStep (b+1) (.reg 1) 5
      change L[c.cpu.pc+1]? = _
      rw [hpc]
      exact l1
    have l2 : L[entry+2]? = some (.put (b+2) (.reg 1) 6) := link 2 (by simp [queuePush])
    let c3 : BankConfig w := ⟨{c2.cpu with pc:=c2.cpu.pc+1},c2.cells.update ((b+2),(c2.cpu.mem 1).toNat) (c2.cpu.mem 6)⟩
    have r3 : bankRun L ω c 3 = c3 := by
      rw [show 3 = 2+1 from rfl, nextBank, r2]
      apply putStep (b+2) (.reg 1) 6
      change L[c.cpu.pc+2]? = _
      rw [hpc]
      exact l2
    have l3 : L[entry+3]? = some (.core (.add 1 1 2)) := link 3 (by simp [queuePush])
    let c4 : BankConfig w := {c3 with cpu:=c3.cpu.assign 1 (c3.cpu.mem 1 + c3.cpu.mem 2)}
    have r4 : bankRun L ω c 4 = c4 := by
      rw [show 4 = 3+1 from rfl, nextBank, r3]
      apply coreAdd 1 1 2
      change L[c.cpu.pc+3]? = _
      rw [hpc]
      exact l3
    dsimp only
    rw [r4]
    have hup : c4.cells = queueWrite c.cells b (head+jobs.length) (queuePayload c) := by
      simp [c4, c3, c2, c1,queueWrite,queuePayload,haddr]
    refine ⟨⟨?_,?_,?_,?_,?_⟩,hup,?_,?_⟩
    · simpa [c4, c3, c2, c1,Config.assign] using h0
    · simp [c4, c3, c2, c1,Config.assign,h1,h2,BitVec.ofNat_add,add_assoc]
    · simpa [c4, c3, c2, c1,Config.assign] using h2
    · simpa [c4, c3, c2, c1,Config.assign] using h3
    · rw [hup]
      exact pushContents c.cells b head (queuePayload c) jobs hcells
    · refine ⟨?_,rfl,rfl,rfl,?_⟩
      · change c.cpu.pc+4 = entry+4
        rw [hpc]
      · intro a ha
        have hn0 : a ≠ 0 := by omega
        have hn1 : a ≠ 1 := by omega
        have hn4 : a ≠ 4 := by omega
        have hn5 : a ≠ 5 := by omega
        have hn6 : a ≠ 6 := by omega
        simp [c4, c3, c2, c1,Config.assign,hn1]
    · have s1 : c1.cells.support.card ≤ c.cells.support.card+1 := bankSpace _ _ _
      have s2 : c2.cells.support.card ≤ c1.cells.support.card+1 := bankSpace _ _ _
      have s3 : c3.cells.support.card ≤ c2.cells.support.card+1 := bankSpace _ _ _
      intro i hi
      interval_cases i
      · change c.cells.support.card ≤ c.cells.support.card+3; omega
      · rw [r1]
        omega
      · rw [r2]
        omega
      · rw [r3]
        omega
      · rw [r4]
        change c3.cells.support.card ≤ c.cells.support.card+3
        omega
  · intro x xs hrep hwidth link
    obtain ⟨h0,h1,h2,h3,hcells⟩ := hrep
    have haddr : (c.cpu.mem 0).toNat = head := by
      rw [h0,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have l0 : L[entry+0]? = some (.fetch b (.reg 0) 4) := link 0 (by simp [queuePop])
    let c1 : BankConfig w := {c with cpu:=c.cpu.assign 4 (c.cells (b,(c.cpu.mem 0).toNat))}
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      apply fetchStep b (.reg 0) 4
      change L[c.cpu.pc+0]? = _
      rw [hpc]
      exact l0
    have l1 : L[entry+1]? = some (.fetch (b+1) (.reg 0) 5) := link 1 (by simp [queuePop])
    let c2 : BankConfig w := {c1 with cpu:=c1.cpu.assign 5 (c1.cells ((b+1),(c1.cpu.mem 0).toNat))}
    have r2 : bankRun L ω c 2 = c2 := by
      rw [show 2 = 1+1 from rfl, nextBank, r1]
      apply fetchStep (b+1) (.reg 0) 5
      change L[c.cpu.pc+1]? = _
      rw [hpc]
      exact l1
    have l2 : L[entry+2]? = some (.fetch (b+2) (.reg 0) 6) := link 2 (by simp [queuePop])
    let c3 : BankConfig w := {c2 with cpu:=c2.cpu.assign 6 (c2.cells ((b+2),(c2.cpu.mem 0).toNat))}
    have r3 : bankRun L ω c 3 = c3 := by
      rw [show 3 = 2+1 from rfl, nextBank, r2]
      apply fetchStep (b+2) (.reg 0) 6
      change L[c.cpu.pc+2]? = _
      rw [hpc]
      exact l2
    have l3 : L[entry+3]? = some (.put b (.reg 0) 3) := link 3 (by simp [queuePop])
    let c4 : BankConfig w := ⟨{c3.cpu with pc:=c3.cpu.pc+1},c3.cells.update (b,(c3.cpu.mem 0).toNat) (c3.cpu.mem 3)⟩
    have r4 : bankRun L ω c 4 = c4 := by
      rw [show 4 = 3+1 from rfl, nextBank, r3]
      apply putStep b (.reg 0) 3
      change L[c.cpu.pc+3]? = _
      rw [hpc]
      exact l3
    have l4 : L[entry+4]? = some (.put (b+1) (.reg 0) 3) := link 4 (by simp [queuePop])
    let c5 : BankConfig w := ⟨{c4.cpu with pc:=c4.cpu.pc+1},c4.cells.update ((b+1),(c4.cpu.mem 0).toNat) (c4.cpu.mem 3)⟩
    have r5 : bankRun L ω c 5 = c5 := by
      rw [show 5 = 4+1 from rfl, nextBank, r4]
      apply putStep (b+1) (.reg 0) 3
      change L[c.cpu.pc+4]? = _
      rw [hpc]
      exact l4
    have l5 : L[entry+5]? = some (.put (b+2) (.reg 0) 3) := link 5 (by simp [queuePop])
    let c6 : BankConfig w := ⟨{c5.cpu with pc:=c5.cpu.pc+1},c5.cells.update ((b+2),(c5.cpu.mem 0).toNat) (c5.cpu.mem 3)⟩
    have r6 : bankRun L ω c 6 = c6 := by
      rw [show 6 = 5+1 from rfl, nextBank, r5]
      apply putStep (b+2) (.reg 0) 3
      change L[c.cpu.pc+5]? = _
      rw [hpc]
      exact l5
    have l6 : L[entry+6]? = some (.core (.add 0 0 2)) := link 6 (by simp [queuePop])
    let c7 : BankConfig w := {c6 with cpu:=c6.cpu.assign 0 (c6.cpu.mem 0 + c6.cpu.mem 2)}
    have r7 : bankRun L ω c 7 = c7 := by
      rw [show 7 = 6+1 from rfl, nextBank, r6]
      apply coreAdd 0 0 2
      change L[c.cpu.pc+6]? = _
      rw [hpc]
      exact l6
    dsimp only
    rw [r7]
    have hu : queueRead c.cells b head = x := by simpa using hcells head
    have hup : c7.cells = queueWrite c.cells b head default := by
      simp [c7, c6, c5, c4, c3, c2, c1,queueWrite,Config.assign,haddr,h3]
      rfl
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,hup,?_,?_⟩
    · simp [c7, c6, c5, c4, c3, c2, c1,Config.assign,h0,h2,BitVec.ofNat_add]
    · simpa [c7, c6, c5, c4, c3, c2, c1,Config.assign,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h1
    · simpa [c7, c6, c5, c4, c3, c2, c1,Config.assign] using h2
    · simpa [c7, c6, c5, c4, c3, c2, c1,Config.assign] using h3
    · rw [hup]
      exact popContents c.cells b head x xs hcells
    · simpa [c7, c6, c5, c4, c3, c2, c1,Config.assign,queuePayload,queueRead,haddr] using hu
    · refine ⟨?_,rfl,rfl,rfl,?_⟩
      · change c.cpu.pc+7 = entry+7
        rw [hpc]
      · intro a ha
        have hn0 : a ≠ 0 := by omega
        have hn1 : a ≠ 1 := by omega
        have hn4 : a ≠ 4 := by omega
        have hn5 : a ≠ 5 := by omega
        have hn6 : a ≠ 6 := by omega
        simp [c7, c6, c5, c4, c3, c2, c1,Config.assign,hn0,hn4,hn5,hn6]
    · have s4 : c4.cells.support.card ≤ c3.cells.support.card := by
        change (c3.cells.update _ (c3.cpu.mem 3)).support.card ≤ _
        have hz : c3.cpu.mem 3 = 0 := by simpa [c3,c2,c1,Config.assign] using h3
        rw [hz]; exact eraseSpace _ _
      have s5 : c5.cells.support.card ≤ c4.cells.support.card := by
        change (c4.cells.update _ (c4.cpu.mem 3)).support.card ≤ _
        have hz : c4.cpu.mem 3 = 0 := by simpa [c4,c3,c2,c1,Config.assign] using h3
        rw [hz]; exact eraseSpace _ _
      have s6 : c6.cells.support.card ≤ c5.cells.support.card := by
        change (c5.cells.update _ (c5.cpu.mem 3)).support.card ≤ _
        have hz : c5.cpu.mem 3 = 0 := by simpa [c5,c4,c3,c2,c1,Config.assign] using h3
        rw [hz]; exact eraseSpace _ _
      have s3 : c3.cells = c.cells := rfl
      intro i hi
      interval_cases i
      · exact le_rfl
      · rw [r1]
      · rw [r2]
      · rw [r3]
      · rw [r4]
        rw [← s3]; omega
      · rw [r5]
        rw [← s3]; omega
      · rw [r6]
        rw [← s3]; omega
      · rw [r7]
        change c6.cells.support.card ≤ c.cells.support.card
        rw [← s3]; omega
