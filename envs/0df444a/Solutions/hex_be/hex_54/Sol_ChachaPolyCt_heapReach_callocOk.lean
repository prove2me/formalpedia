-- Prove2me | solution 1 for ChachaPolyCt.heapReach_callocOk
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-13T22:26:07.703647+00:00
-- url     : https://prove2.me/submissions/c8a4c63b-95c8-4ffd-b39f-df1f257007f2

import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach

section
open Arm64 Arm64.Process ChachaPolyCt

namespace Q758

/-! The proposed repair: `PlacementView` also compares the status. -/

def PlacementView' (s₁ s₂ : State) : Prop :=
  PlacementView s₁ s₂ ∧ s₁.status = s₂.status

def KernelOk' (k : State → State) : Prop :=
  (∀ s, Syscall.standard s (k s)) ∧
  (∀ s₁ s₂, AtPlacementCall s₁ → PlacementView' s₁ s₂ →
    (k s₁).regs.read 0 = (k s₂).regs.read 0 ∧ (k s₁).status = (k s₂).status)

/-! ## Every modeled syscall has a successor -/

theorem total_sched (s : State) : ∃ s', execSchedGetaffinityRel s s' := by
  unfold execSchedGetaffinityRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · by_cases h : (s.readReg32 Reg.x1 * 8#32).toNat < 1
    · refine ⟨(s.writeReg64 Reg.x0 (-EINVAL)).advancePC, 1, Nat.le_refl 1, by omega, ?_⟩
      rw [if_pos h]
    · refine ⟨(s.writeReg64 Reg.x0 (-ENOMEM)).advancePC, 1, Nat.le_refl 1, by omega, ?_⟩
      rw [if_neg h]
      exact Or.inl rfl

theorem total_clock (s : State) : ∃ s', execClockGettimeRel s s' := by
  unfold execClockGettimeRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, ⟨0, 0⟩, rfl⟩

theorem total_getrandom (s : State) : ∃ s', execGetrandomRel s s' := by
  unfold execGetrandomRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, List.replicate (s.readReg64 Reg.x1).toNat 0#8, List.length_replicate, rfl⟩

theorem ite_two {α : Type} {c : Prop} [Decidable c] {R : α → α → Prop} {a b x y : α}
    (h₁ : c → R a b) (h₂ : ¬ c → R x y) : R (if c then a else x) (if c then b else y) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact h₁ h
  · rw [if_neg h, if_neg h]; exact h₂ h

/-! ## The two placing calls, made deterministic -/

open Classical in
noncomputable def kmmap (s : State) : State :=
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64 then
    s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := s.readReg64 Reg.x0
    let size := Arm64.pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ 2 ^ 48) then
      s.setStatus (.Exception "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      s.setStatus (.Exception "MAP_FIXED on frozen memory")
    else
      let reclaimed := s.mem.countRw addr size
      execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed
  else
    let size := Arm64.pageAlignUp len
    if _h : ∃ base, ValidMmapAddr s.mem base size then
      execMmapAt s (@Classical.epsilon (BitVec 64) ⟨0⟩ fun base => ValidMmapAddr s.mem base size)
        size prot
    else s.setStatus .OutOfMemory

theorem kmmap_rel (s : State) : execMmapRel s (kmmap s) := by
  unfold execMmapRel kmmap
  dsimp only
  by_cases c1 : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
      (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64) = true
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : ((s.readReg64 Reg.x1).toNat == 0) = true
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : (s.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
  · rw [if_pos c3, if_pos c3]
    by_cases c4 : ((s.readReg64 Reg.x0).toNat % PAGE_SIZE != 0 ||
        decide ((s.readReg64 Reg.x0).toNat < MMAP_MIN_ADDR) ||
        !decide ((s.readReg64 Reg.x0).toNat + Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = true
    · rw [if_pos c4, if_pos c4]
    rw [if_neg c4, if_neg c4]
    by_cases c5 : (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
        (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
    · rw [if_pos c5, if_pos c5]
    rw [if_neg c5, if_neg c5]
  · rw [if_neg c3, if_neg c3]
    by_cases h : ∃ base, ValidMmapAddr s.mem base (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)
    · rw [dif_pos h]
      exact Or.inl ⟨_, Classical.epsilon_spec h, rfl⟩
    · rw [dif_neg h]
      exact Or.inr ⟨h, rfl⟩

def kmremap (s : State) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    s.setStatus (.Exception "unmodeled mremap flags")
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    s.setStatus (.Exception "unmodeled mremap (old_size == 0)")
  else
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC

theorem kmremap_rel (s : State) : execMremapRel s (kmremap s) := by
  unfold execMremapRel kmremap
  dsimp only
  by_cases c1 : (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE) = true
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
      (s.readReg64 Reg.x2).toNat == 0 || !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)) = true
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : ((s.readReg64 Reg.x1).toNat == 0 ||
      !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true
  · rw [if_pos c3, if_pos c3]
  rw [if_neg c3, if_neg c3]
  exact Or.inl rfl

theorem total_std (s : State) : ∃ s', Syscall.standard s s' := by
  have key : ∀ p ∈ Syscall.standardTable, ∀ t : State, ∃ t', p.2 t t' := by
    intro p hp
    unfold Syscall.standardTable Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable
      Syscall.allocTable Syscall.signalsTable Syscall.timeTable Syscall.randomTable
      Syscall.miscTable at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' rcases hp with rfl | hp
    all_goals try subst hp
    all_goals intro t
    all_goals first
      | exact ⟨_, rfl⟩
      | exact total_sched t
      | exact total_clock t
      | exact total_getrandom t
      | exact ⟨_, kmmap_rel t⟩
      | exact ⟨_, kmremap_rel t⟩
  unfold Syscall.standard Syscall.dispatch
  split
  · rename_i _ h heq
    exact key _ (List.mem_of_find?_eq_some heq) s
  · exact ⟨_, rfl⟩

theorem std_mmap (s : State) (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.standard s (kmmap s) := by
  unfold Syscall.standard Syscall.dispatch
  rw [h]
  have hfind : Syscall.standardTable.find? (·.1 == 222#64) = some (SYS_MMAP, execMmapRel) := by rfl
  rw [hfind]
  exact kmmap_rel s

theorem std_mremap (s : State) (h : s.readReg64 Reg.x8 = 216#64) :
    Syscall.standard s (kmremap s) := by
  unfold Syscall.standard Syscall.dispatch
  rw [h]
  have hfind : Syscall.standardTable.find? (·.1 == 216#64) = some (SYS_MREMAP, execMremapRel) := by
    rfl
  rw [hfind]
  exact kmremap_rel s

noncomputable def kern (s : State) : State :=
  if s.readReg64 Reg.x8 = 222#64 then kmmap s
  else if s.readReg64 Reg.x8 = 216#64 then kmremap s
  else Classical.choose (total_std s)

theorem allPerm_congr (m₁ m₂ : Memory) (h : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool)
    (n : Nat) : ∀ a, m₁.allPerm p a n = m₂.allPerm p a n := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; simp only [Mem.allPerm, h, ih]

theorem countPerm_congr (m₁ m₂ : Memory) (h : ∀ a, m₁.perm a = m₂.perm a)
    (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m₁.countPerm p a n = m₂.countPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.countPerm, h, ih]

theorem mmapAt_congr (s₁ s₂ : State) (h0 : s₁.regs.read 0 = s₂.regs.read 0)
    (hst : s₁.status = s₂.status) (hp : s₁.physMemAvail = s₂.physMemAvail)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (b₁ b₂ : Memory) (r : Nat) :
    (execMmapAt s₁ base size prot b₁ r).regs.read 0 =
      (execMmapAt s₂ base size prot b₂ r).regs.read 0 ∧
    (execMmapAt s₁ base size prot b₁ r).status = (execMmapAt s₂ base size prot b₂ r).status := by
  unfold execMmapAt
  rw [hp]
  split
  · dsimp only
    split
    · exact ⟨rfl, hst⟩
    · exact ⟨rfl, hst⟩
  split
  · exact ⟨h0, rfl⟩
  · exact ⟨rfl, hst⟩

def R (u v : State) : Prop := u.regs.read 0 = v.regs.read 0 ∧ u.status = v.status

theorem kmmap_congr (s₁ s₂ : State) (h : PlacementView' s₁ s₂) :
    (kmmap s₁).regs.read 0 = (kmmap s₂).regs.read 0 ∧ (kmmap s₁).status = (kmmap s₂).status := by
  obtain ⟨⟨hr, hperm, _, hphys, _⟩, hst⟩ := h
  have h0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := hr 0 (Or.inl (by decide))
  have h1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := hr 1 (Or.inl (by decide))
  have h2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := hr 2 (Or.inl (by decide))
  have h3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := hr 3 (Or.inl (by decide))
  have h5 : s₁.readReg64 Reg.x5 = s₂.readReg64 Reg.x5 := hr 5 (Or.inl (by decide))
  have h00 : s₁.regs.read 0 = s₂.regs.read 0 := hr 0 (Or.inl (by decide))
  have hvalid : ∀ size, (fun base => ValidMmapAddr s₁.mem base size) =
      (fun base => ValidMmapAddr s₂.mem base size) := by
    intro size
    funext base
    unfold ValidMmapAddr Mem.canMap
    rw [allPerm_congr _ _ hperm]
  have hex : ∀ size, (∃ base, ValidMmapAddr s₁.mem base size) =
      (∃ base, ValidMmapAddr s₂.mem base size) := fun size => congrArg Exists (hvalid size)
  unfold kmmap
  dsimp only
  simp only [h0, h1, h2, h3, h5, Mem.countRw, countPerm_congr _ _ hperm,
    allPerm_congr _ _ hperm, hvalid, hex]
  refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ⟨rfl, hst⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ?_) fun _ => ?_
  · refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
    exact ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => mmapAt_congr _ _ h00 hst hphys _ _ _ _ _ _
  · by_cases h : ∃ base, ValidMmapAddr s₂.mem base (Arm64.pageAlignUp (s₂.readReg64 Reg.x1).toNat)
    · have h' : ∃ base, ValidMmapAddr s₁.mem base (Arm64.pageAlignUp (s₁.readReg64 Reg.x1).toNat) := by
        rw [h1, hex]; exact h
      rw [dif_pos h', dif_pos h]
      exact mmapAt_congr _ _ h00 hst hphys _ _ _ _ _ _
    · have h' : ¬ ∃ base, ValidMmapAddr s₁.mem base (Arm64.pageAlignUp (s₁.readReg64 Reg.x1).toNat) := by
        rw [h1, hex]; exact h
      rw [dif_neg h', dif_neg h]
      exact ⟨h00, rfl⟩

theorem kmremap_congr (s₁ s₂ : State) (h : PlacementView' s₁ s₂) :
    (kmremap s₁).regs.read 0 = (kmremap s₂).regs.read 0 ∧
      (kmremap s₁).status = (kmremap s₂).status := by
  obtain ⟨⟨hr, _, _, _, _⟩, hst⟩ := h
  have h0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := hr 0 (Or.inl (by decide))
  have h1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := hr 1 (Or.inl (by decide))
  have h2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := hr 2 (Or.inl (by decide))
  have h3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := hr 3 (Or.inl (by decide))
  have h00 : s₁.regs.read 0 = s₂.regs.read 0 := hr 0 (Or.inl (by decide))
  unfold kmremap
  dsimp only
  simp only [h0, h1, h2, h3]
  refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ⟨rfl, hst⟩) fun _ => ?_
  exact ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ⟨rfl, hst⟩

/-- Under the repaired view a deterministic kernel exists. -/
theorem exists_kernelOk' : ∃ k, KernelOk' k := by
  refine ⟨kern, fun s => ?_, fun s₁ s₂ hat h => ?_⟩
  · unfold kern
    split
    · exact std_mmap s ‹_›
    split
    · exact std_mremap s ‹_›
    · exact Classical.choose_spec (total_std s)
  · have h8 : s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8 := h.1.1 8 (Or.inr (by decide))
    have hat' : s₁.readReg64 Reg.x8 = 222#64 ∨ s₁.readReg64 Reg.x8 = 216#64 := hat
    unfold kern
    rw [← h8]
    rcases hat' with e | e
    · simp only [e, if_true]
      exact kmmap_congr s₁ s₂ h
    · simp only [e, show (216#64 : BitVec 64) ≠ 222#64 by decide, if_false, if_true]
      exact kmremap_congr s₁ s₂ h

end Q758


/-- Session 10: with `PlacementView` comparing the status, the witness kernel satisfies `KernelOk`. -/
theorem ChachaPolyCt.exists_kernelOk : ∃ k, KernelOk k := by
  obtain ⟨k, h1, h2⟩ := Q758.exists_kernelOk'
  exact ⟨k, h1, fun s₁ s₂ hat hv => h2 s₁ s₂ hat ⟨hv, hv.2.2.2.2⟩⟩

end

section
/-! q811: the start state (auxv in the image's `.bss`), the frame that rewrites its `AT_RANDOM` pointer,
and a run interpreter sound for every `KernelOk` kernel (it executes `brk` only; none is reached here). -/

open Arm64 ChachaPolyCt

namespace Q811

/-! ## Memory -/

/-- Data bytes off the frozen segments: `libc.auxv = 0x1010e80`, `libc.page_size = 4096`, the GOT's
file bytes, and the `auxv` vector `[(AT_RANDOM, rnd), (AT_NULL, 0)]` at `0x1010e80`. -/
def dataByte (rnd : Nat) (a : Nat) : BitVec 8 :=
  if a = 0x1010f80 then 0x80#8
  else if a = 0x1010f81 then 0x0e#8
  else if a = 0x1010f82 then 0x01#8
  else if a = 0x1010f83 then 0x01#8
  else if a = 0x1010fa9 then 0x10#8
  else if a = 0x1010e80 then 25#8
  else if 0x1010e88 ≤ a ∧ a < 0x1010e90 then BitVec.ofNat 8 (rnd >>> (8 * (a - 0x1010e88)))
  else if 0x100fe10 ≤ a ∧ a < 0x100fe78 then scriptElfAt (0xde10 + (a - 0x100fe10))
  else 0#8

/-- Read-write memory: a stack area and the image's writable pages. -/
def RwSet (a : Nat) : Bool := (0x10000 ≤ a && a < 0x50000) || (0x100f000 ≤ a && a < 0x1012000)

def mkMem (rnd : Nat) : Memory :=
  ⟨fun a =>
    let n := a.toNat
    if 0x1000000 ≤ n && n < 0x1001000 then
      some (some (⟨true, false, false⟩, {}), scriptElfAt (n - 0x1000000))
    else if 0x1001000 ≤ n && n < 0x100f000 then
      some (some (⟨true, false, true⟩, {}), scriptElfAt (n - 0x1001000))
    else if RwSet n then some (some (Perm.rw, {}), dataByte rnd n) else none⟩

theorem mem_ro (rnd : Nat) (a : BitVec 64) (h1 : 0x1000000 ≤ a.toNat) (h2 : a.toNat < 0x1001000) :
    (mkMem rnd).perm a = some ⟨true, false, false⟩ ∧ (mkMem rnd).metaReadable a = true ∧
      (mkMem rnd).read8 a = scriptElfAt (a.toNat - 0x1000000) := by
  have hc : (0x1000000 ≤ a.toNat && a.toNat < 0x1001000) = true := by simp [h1, h2]
  simp only [Mem.perm, Mem.metaReadable, Mem.read8, mkMem, hc, if_true]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

theorem mem_rx (rnd : Nat) (a : BitVec 64) (h1 : 0x1001000 ≤ a.toNat) (h2 : a.toNat < 0x100f000) :
    (mkMem rnd).perm a = some ⟨true, false, true⟩ ∧ (mkMem rnd).metaReadable a = true ∧
      (mkMem rnd).read8 a = scriptElfAt (a.toNat - 0x1001000) := by
  have hc0 : (0x1000000 ≤ a.toNat && a.toNat < 0x1001000) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
  have hc : (0x1001000 ≤ a.toNat && a.toNat < 0x100f000) = true := by simp [h1, h2]
  simp only [Mem.perm, Mem.metaReadable, Mem.read8, mkMem, hc0, hc, if_true, Bool.false_eq_true,
    if_false]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

theorem mem_rw (rnd : Nat) (a : BitVec 64) (h : RwSet a.toNat = true) :
    (mkMem rnd).perm a = some Perm.rw ∧ (mkMem rnd).metaReadable a = true ∧
      (mkMem rnd).read8 a = dataByte rnd a.toNat := by
  have h' := h
  unfold RwSet at h'
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hc0 : (0x1000000 ≤ a.toNat && a.toNat < 0x1001000) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hc1 : (0x1001000 ≤ a.toNat && a.toNat < 0x100f000) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [Mem.perm, Mem.metaReadable, Mem.read8, mkMem, hc0, hc1, h, Bool.false_eq_true,
    if_false, if_true]
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

theorem perm_indep (r1 r2 : Nat) (a : BitVec 64) : (mkMem r1).perm a = (mkMem r2).perm a := by
  simp only [Mem.perm, mkMem]
  by_cases h1 : (0x1000000 ≤ a.toNat && a.toNat < 0x1001000) = true
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : (0x1001000 ≤ a.toNat && a.toNat < 0x100f000) = true
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : RwSet a.toNat = true
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3]

theorem vmMeta_indep (r1 r2 : Nat) (a : BitVec 64) : (mkMem r1).vmMeta a = (mkMem r2).vmMeta a := by
  simp only [Mem.vmMeta, mkMem]
  by_cases h1 : (0x1000000 ≤ a.toNat && a.toNat < 0x1001000) = true
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : (0x1001000 ≤ a.toNat && a.toNat < 0x100f000) = true
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : RwSet a.toNat = true
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3]

theorem read8_indep (r1 r2 : Nat) (a : BitVec 64)
    (h : ¬ (0x1010e88 ≤ a.toNat ∧ a.toNat < 0x1010e90)) :
    (mkMem r1).read8 a = (mkMem r2).read8 a := by
  simp only [Mem.read8, mkMem]
  by_cases h1 : (0x1000000 ≤ a.toNat && a.toNat < 0x1001000) = true
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : (0x1001000 ≤ a.toNat && a.toNat < 0x100f000) = true
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : RwSet a.toNat = true
  · rw [if_pos h3, if_pos h3]
    simp only [dataByte]
    by_cases e1 : a.toNat = 0x1010f80
    · rw [if_pos e1, if_pos e1]
    rw [if_neg e1, if_neg e1]
    by_cases e2 : a.toNat = 0x1010f81
    · rw [if_pos e2, if_pos e2]
    rw [if_neg e2, if_neg e2]
    by_cases e3 : a.toNat = 0x1010f82
    · rw [if_pos e3, if_pos e3]
    rw [if_neg e3, if_neg e3]
    by_cases e4 : a.toNat = 0x1010f83
    · rw [if_pos e4, if_pos e4]
    rw [if_neg e4, if_neg e4]
    by_cases e5 : a.toNat = 0x1010fa9
    · rw [if_pos e5, if_pos e5]
    rw [if_neg e5, if_neg e5]
    by_cases e6 : a.toNat = 0x1010e80
    · rw [if_pos e6, if_pos e6]
    rw [if_neg e6, if_neg e6, if_neg h, if_neg h]
  · rw [if_neg h3, if_neg h3]

theorem elfAt_eq (k : Nat) (h : k < scriptElfLen) : scriptElf.getD k 0#8 = scriptElfAt k := by
  simp [scriptElf, List.getD_eq_getElem?_getD, h]

theorem toNat_add_ofNat (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-! ## States -/

def sp0 : BitVec 64 := 0x40100#64

/-- The entry state of `malloc(1)` with seed pointer `rnd`. -/
def mkState (rnd : Nat) : State :=
  { regs := ((RegFile.empty.write 0 1#64).write 30 0x1006160#64)
    sp := sp0
    pc := mallocAddr
    mem := mkMem rnd
    tpidrEl0 := 0x1011150#64
    dit := true
    status := .Running
    os := { brkStart := 0x1012000#64, brk := 0x1012000#64, physMemAvail := 1099511627776 } }

/-- The start state (seed at `0x21000`, mapped). -/
def sI : State := mkState 0x21000
/-- After other code rewrote the seed pointer to `0`. -/
def sF : State := mkState 0

def lo : BitVec 64 := 0x3e000#64

theorem c1000000 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := by decide

def mkEnv : HeapEnv :=
  ⟨fun a => 0x3e000 ≤ a.toNat ∧ a.toNat < 0x40100, by
    intro a ha hi
    unfold InImage InRange at hi
    rw [c1000000] at hi
    omega⟩

theorem loaded (rnd : Nat) : ImageLoaded (mkState rnd) := by
  refine ⟨?_, ?_⟩
  · intro r hr hfr i hi
    simp only [scriptImg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [fileBytes, List.length_map, List.length_range] at hi
      have e : ((0x1000000#64 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x1000000 + i :=
        toNat_add_ofNat _ _ (by rw [c1000000]; omega)
      have hm := mem_ro rnd (0x1000000#64 + BitVec.ofNat 64 i) (by omega) (by omega)
      refine ⟨hm.1, hm.2.1, ?_⟩
      show (mkMem rnd).read8 _ = _
      rw [hm.2.2, e]
      simp [fileBytes, List.getD_eq_getElem?_getD, hi]
    · simp only [fileBytes, List.length_map, List.length_range] at hi
      have c : (0x1001000#64 : BitVec 64).toNat = 0x1001000 := by decide
      have e : ((0x1001000#64 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x1001000 + i :=
        toNat_add_ofNat _ _ (by rw [c]; omega)
      have hm := mem_rx rnd (0x1001000#64 + BitVec.ofNat 64 i) (by omega) (by omega)
      refine ⟨hm.1, hm.2.1, ?_⟩
      show (mkMem rnd).read8 _ = _
      rw [hm.2.2, e]
      simp [fileBytes, List.getD_eq_getElem?_getD, hi]
    · exact absurd hfr (by decide)
    · exact absurd hfr (by decide)
  · intro i hi
    have hi' : i < 0x68 := hi
    have e : (gotAddr + BitVec.ofNat 64 i).toNat = 0x100fe10 + i :=
      toNat_add_ofNat gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)
    have hm := mem_rw rnd (gotAddr + BitVec.ofNat 64 i) (by rw [e]; unfold RwSet; simp; omega)
    refine ⟨hm.1, hm.2.1, ?_⟩
    show (mkMem rnd).read8 _ = _
    rw [hm.2.2, e]
    unfold dataByte gotOff
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e' : 0xde10 + (0x100fe10 + i - 0x100fe10) = 0xde10 + i := by omega
    rw [e', elfAt_eq _ (by unfold scriptElfLen; omega)]

theorem rd (rnd : Nat) (a : BitVec 64) (h : RwSet a.toNat = true) :
    (mkMem rnd).read8 a = dataByte rnd a.toNat := (mem_rw rnd a h).2.2

theorem rdz (rnd : Nat) (a : BitVec 64) (h : RwSet a.toNat = true)
    (h' : a.toNat ≠ 0x1010f80 ∧ a.toNat ≠ 0x1010f81 ∧ a.toNat ≠ 0x1010f82 ∧ a.toNat ≠ 0x1010f83 ∧
      a.toNat ≠ 0x1010fa9 ∧ a.toNat ≠ 0x1010e80 ∧ ¬ (0x1010e88 ≤ a.toNat ∧ a.toNat < 0x1010e90) ∧
      ¬ (0x100fe10 ≤ a.toNat ∧ a.toNat < 0x100fe78)) :
    (mkMem rnd).read8 a = 0#8 := by
  rw [rd rnd a h]
  unfold dataByte
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8]

theorem isRw (rnd : Nat) (a : BitVec 64) (h : RwSet a.toNat = true) : IsRw (mkMem rnd) a :=
  ⟨(mem_rw rnd a h).1, (mem_rw rnd a h).2.1⟩

theorem readable (rnd : Nat) (a : BitVec 64) (h : RwSet a.toNat = true) :
    IsReadable (mkMem rnd) a := ⟨⟨_, (mem_rw rnd a h).1, rfl⟩, (mem_rw rnd a h).2.1⟩

set_option maxRecDepth 200000 in
theorem word_libc8 (rnd : Nat) : readLe (mkMem rnd) (libcAddr + 8#64) 8 = 0x1010e80 := by
  simp only [readLe]
  repeat rw [rd rnd _ (by decide)]
  simp [dataByte, libcAddr]

set_option maxRecDepth 200000 in
theorem word_libc48 (rnd : Nat) : readLe (mkMem rnd) (libcAddr + 48#64) 8 = 4096 := by
  simp only [readLe]
  repeat rw [rd rnd _ (by decide)]
  rfl

set_option maxRecDepth 200000 in
theorem word_aux :
    readLe (mkMem 0x21000) (0x1010e80#64 + BitVec.ofNat 64 0) 8 = 25 ∧
    readLe (mkMem 0x21000) (0x1010e80#64 + BitVec.ofNat 64 8) 8 = 0x21000 ∧
    readLe (mkMem 0x21000) (0x1010e80#64 + BitVec.ofNat 64 16) 8 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [readLe]
    repeat rw [rd _ _ (by decide)]
    rfl

theorem image_mapped (rnd : Nat) (a : BitVec 64) (ha : InImage a) :
    ((mkMem rnd).perm a).isSome = true := by
  unfold InImage InRange at ha
  rw [c1000000] at ha
  by_cases h : a.toNat < 0x1001000
  · rw [(mem_ro rnd a ha.1 h).1]; rfl
  by_cases h' : a.toNat < 0x100f000
  · rw [(mem_rx rnd a (by omega) h').1]; rfl
  · rw [(mem_rw rnd a (by unfold RwSet; simp; omega)).1]; rfl

theorem heapInit : HeapInit sI := by
  obtain ⟨w0, w8, w16⟩ := word_aux
  refine ⟨rfl, ⟨rfl, ?_, ?_⟩, ?_, ?_, word_libc48 _,
    ⟨0x1010e80#64, [(25, 0x21000)], word_libc8 _, by decide, ?_, w16, ?_, ?_, ?_⟩,
    fun a ha => image_mapped _ a ha, rfl,
    (by show 0x1012000 ≤ (0x1012000#64 : BitVec 64).toNat; decide)⟩
  · intro a ha
    unfold InWritableImage InRange at ha
    simp only [BitVec.toNat_ofNat] at ha
    exact isRw _ a (by unfold RwSet; simp; omega)
  · intro a ha
    unfold InVmlock InRange vmlockAddr at ha
    simp only [BitVec.toNat_ofNat] at ha
    exact rdz _ a (by unfold RwSet; simp; omega) (by omega)
  · intro a ha
    have hr : (0x1011000 ≤ a.toNat ∧ a.toNat < 0x1011008) ∨
        (0x1011218 ≤ a.toNat ∧ a.toNat < 0x10115b8) := by
      unfold HeapStatic InRange mallocCtxAddr mallocLockAddr mallocReplacedAddr at ha
      simp only [BitVec.toNat_ofNat] at ha
      omega
    refine ⟨isRw _ a (by unfold RwSet; simp; omega), rdz _ a (by unfold RwSet; simp; omega) ?_⟩
    omega
  · exact rdz _ _ (by decide) (by decide)
  · intro i hi
    have : i = 0 := by simpa using hi
    subst this
    exact ⟨w0, w8, by show (25 : Nat) ≠ 0; decide⟩
  · intro j hj
    have hj' : j < 32 := by simpa using hj
    have e : (0x1010e80#64 + BitVec.ofNat 64 j).toNat = 0x1010e80 + j :=
      toNat_add_ofNat 0x1010e80#64 j (by show 0x1010e80 + j < 2 ^ 64; omega)
    exact readable _ _ (by rw [e]; unfold RwSet; simp; omega)
  · exact ⟨0x21000, List.mem_singleton.mpr rfl⟩
  · intro rnd h
    have : rnd = 0x21000 := (Prod.mk.inj (List.mem_singleton.mp h)).2
    subst this
    refine ⟨by decide, fun j hj => ?_⟩
    have e : (BitVec.ofNat 64 (0x21000 + j)).toNat = 0x21000 + j := by
      rw [BitVec.toNat_ofNat]; omega
    exact readable _ _ (by rw [e]; unfold RwSet; simp; omega)

theorem envOk : HeapEnvOk mkEnv sI := by
  obtain ⟨w0, w8, w16⟩ := word_aux
  refine ⟨?_, ?_⟩
  · intro a ha
    change (_ ∧ _) at ha
    show ((mkMem _).perm a).isSome = true
    rw [(mem_rw _ a (by unfold RwSet; simp; omega)).1]; rfl
  · intro auxv k rnd h8 htags
    change readLe (mkMem _) _ 8 = _ at h8
    rw [word_libc8] at h8
    have haux : auxv = 0x1010e80#64 := by
      apply BitVec.eq_of_toNat_eq; rw [← h8]; rfl
    subst haux
    have hk : k ≤ 1 := by
      refine Classical.byContradiction fun hk => ?_
      have := htags 1 (by omega)
      exact this w16
    have e : (0x1010e80#64 : BitVec 64).toNat = 0x1010e80 := by decide
    refine ⟨fun a ha => ?_, fun h25 hrnd a ha => ?_⟩
    · unfold InRange at ha
      rw [e] at ha
      show ¬ (_ ∧ _)
      omega
    · have hk0 : k = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h | h
        · exact h
        · subst h
          change readLe (mkMem _) (0x1010e80#64 + BitVec.ofNat 64 16) 8 = 25 at h25
          rw [w16] at h25
          exact absurd h25 (by decide)
      subst hk0
      change readLe (mkMem _) (0x1010e80#64 + BitVec.ofNat 64 8) 8 = rnd at hrnd
      rw [w8] at hrnd
      subst hrnd
      unfold InRange at ha
      have : (BitVec.ofNat 64 0x21000).toNat = 0x21000 := by decide
      rw [this] at ha
      show ¬ (_ ∧ _)
      omega

theorem mappedWithin : MappedWithin sI.mem 2 0x52000 := by
  refine ⟨[(0x10000, 0x40000), (0x1000000, 0x12000)], by decide, by decide, fun a _ ha => ?_⟩
  change ((mkMem _).perm a).isSome = true at ha
  have key : (0x10000 ≤ a.toNat ∧ a.toNat < 0x50000) ∨
      (0x1000000 ≤ a.toNat ∧ a.toNat < 0x1012000) := by
    by_cases h1 : 0x1000000 ≤ a.toNat ∧ a.toNat < 0x100f000
    · right; omega
    by_cases h2 : RwSet a.toNat = true
    · unfold RwSet at h2; simp at h2; omega
    · exfalso
      have hc0 : (0x1000000 ≤ a.toNat && a.toNat < 0x1001000) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      have hc1 : (0x1001000 ≤ a.toNat && a.toNat < 0x100f000) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [Mem.perm, mkMem, hc0, hc1, Bool.false_eq_true, if_false] at ha
      rw [Bool.not_eq_true] at h2
      simp [h2] at ha
  rcases key with h | h
  · exact ⟨_, List.mem_cons_self, h.1, h.2⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.1, h.2⟩

def R0 : Nat := 300000
def b0 : Nat := 2 ^ 21
def n0 : Nat := 16
def t0 : Nat := 2 ^ 24

theorem budget : b0 + heapInitReserve + vaReserveBytes n0 ≤ sI.physMemAvail := by decide

theorem vaFits : HeapVaFits R0 n0 t0 2 0x52000 := by
  unfold HeapVaFits VaFits maxMapBytes vaReserveCount vaReserveBytes Arm64.pageAlignUp R0 n0 t0
  decide

set_option maxRecDepth 200000 in
/-- The frame: only the seed pointer's 8 bytes (image `.bss`, not a named static) change. -/
theorem frame : HeapFrame mkEnv [] sI sF := by
  refine ⟨fun a => ⟨perm_indep 0 0x21000 a, vmMeta_indep 0 0x21000 a⟩, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  all_goals try (simp only [sF, sI, mkState]; done)
  · show sF.os.physMemAvail = sI.os.physMemAvail
    simp only [sF, sI, mkState]
  intro a _ _ hst
  show (mkMem 0).read8 a = (mkMem 0x21000).read8 a
  apply read8_indep
  intro h
  rcases hst with hi | hs | hf
  · exact hi (by unfold InImage InRange; rw [c1000000]; omega)
  · unfold HeapStatic InRange mallocCtxAddr mallocLockAddr mallocReplacedAddr at hs
    simp only [BitVec.toNat_ofNat] at hs
    omega
  · unfold FrozenStatic InGot InRange gotAddr gotLen libcAddr InVmlock vmlockAddr InThreadDesc
      threadDescAddr at hf
    simp only [BitVec.toNat_ofNat] at hf
    rcases hf with hf | hf | hf | hf
    · omega
    · omega
    · unfold InRange at hf; simp only [BitVec.toNat_ofNat] at hf; omega
    · have h1 := hf.1
      unfold InRange at h1; simp only [BitVec.toNat_ofNat] at h1; omega

/-! ## The interpreter -/

section Kernel

variable {k : State → State}

def stdC (s : State) : Option State :=
  if s.readReg64 Reg.x8 = 214#64 then some (execBrk s) else none

theorem stdC_k (hk : KernelOk k) (s r : State) (h : stdC s = some r) : k s = r := by
  unfold stdC at h
  split at h
  · rename_i h8
    have hs := hk.1 s
    unfold Syscall.standard Syscall.dispatch at hs
    rw [h8, show Syscall.standardTable.find? (·.1 == 214#64) =
      some (214#64, SvcRel.ofFn execBrk) from rfl] at hs
    exact hs.trans (Option.some.inj h)
  · exact absurd h (by simp)

def stepC (s : State) : Option State :=
  if s.status = .Running then
    match Program.pureMem.fetchMem s.mem s.pc with
    | none => none
    | some i =>
      if i = .system false 0#16 then (stdC s).map (wrapSvcState s) else some (execInstPure i s)
  else none

theorem stepC_sound (hk : KernelOk k) (s t : State) (h : stepC s = some t) :
    Step (kernelProgram k) s t := by
  unfold stepC at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hr
  split at h
  · exact absurd h (by simp)
  rename_i i hf
  have hf' : (kernelProgram k).fetchMem s.mem s.pc = some i := hf
  split at h
  · rename_i hi
    obtain ⟨r, hr', rfl⟩ := Option.map_eq_some_iff.mp h
    subst hi
    exact Step.exec_svc hr hf' ⟨r, (stdC_k hk s r hr').symm, rfl⟩
  · rename_i hi
    rw [← Option.some.inj h]
    exact Step.exec hr hf' hi

def isStop (s0 s : State) : Bool :=
  decide (s.status = .Running) && decide (s.pc = s0.regs.read 30) && decide (s.sp = s0.sp)

/-- Run until the state stops running (`none` if the call returns first, a step is not computed,
or the step budget runs out). -/
def runX (s0 : State) : Nat → State → Option State
  | 0, _ => none
  | n + 1, s => if isStop s0 s then none else if s.status ≠ .Running then some s else
      match stepC s with
      | none => none
      | some t => runX s0 n t

/-- Along a computed run, demonic reachability of the call's return passes on. -/
theorem runX_sound (hk : KernelOk k) (s0 : State) (n : Nat) : ∀ s t tr, runX s0 n s = some t →
    StepReachesTrace (kernelProgram k) (fun u _ => CallStop s0 u) s tr →
    ∃ tr', StepReachesTrace (kernelProgram k) (fun u _ => CallStop s0 u) t tr' := by
  induction n with
  | zero => intro s t tr h; exact absurd h (by simp [runX])
  | succ n ih =>
    intro s t tr h hr
    unfold runX at h
    split at h
    · exact absurd h (by simp)
    rename_i hs
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨tr, hr⟩
    rename_i hrun
    have hrun' : s.status = .Running := Classical.byContradiction hrun
    split at h
    · exact absurd h (by simp)
    rename_i u hu
    have hstep := stepC_sound hk s u hu
    cases hr with
    | here hd =>
      rcases hd with ⟨a, b, c⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
      · exact absurd (by simp [isStop, a, b, c]) hs
      · rw [hrun'] at hc; cases hc
      · rw [hrun'] at hc; cases hc
    | step _ _ hnext => exact ih u t _ h (hnext u hstep)

end Kernel

end Q811
end

section
/-! q811: `ChachaPolyCt.heapReach_mallocOk` is false. From a `HeapReach` start state whose `auxv`
vector lies in the image's `.bss`, other code (a `HeapFrame`) rewrites the `AT_RANDOM` pointer to `0`;
the first `malloc(1)` then faults in `get_random_secret`'s `memcpy`, so its return is not reached. -/

open Arm64 ChachaPolyCt

namespace Q811

def mkArgs : HeapArgs :=
  { sec := Secrets.none, L := [], R := R0, b := b0, n := n0,
    t := t0, req := 1, req2 := 1, idx := 0, stackLo := lo }

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem envOkF : EnvOk sF := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    unfold InWritableImage InRange at ha
    simp only [BitVec.toNat_ofNat] at ha
    exact isRw _ a (by unfold RwSet; simp; omega)
  · intro a ha
    unfold InVmlock InRange vmlockAddr at ha
    simp only [BitVec.toNat_ofNat] at ha
    exact rdz _ a (by unfold RwSet; simp; omega) (by omega)

end Q811

end

section
/-! q811: `calloc(1, 1)` and `realloc(NULL, 1)` from the same rewritten state reach the same first-time
initialization and fault in the same `memcpy`: `heapReach_callocOk` and `heapReach_realloc_nullOk`
are false. -/

open Arm64 ChachaPolyCt

namespace Q811

theorem frameOf (s : State) (hm : s.mem = mkMem 0) (hb : s.os.brk = sI.os.brk)
    (hbs : s.os.brkStart = sI.os.brkStart) (hp : s.os.physMemAvail = sI.os.physMemAvail)
    (ht : s.tpidrEl0 = sI.tpidrEl0) : HeapFrame mkEnv [] sI s := by
  have hf := frame
  refine ⟨fun a => ?_, fun a h1 h2 h3 => ?_, hb, hbs, hp, ht⟩
  · rw [hm]; exact hf.1 a
  · rw [hm]; exact hf.2.1 a h1 h2 h3

theorem envOkOf (s : State) (hm : s.mem = mkMem 0) (ht : s.tpidrEl0 = tpAddr) : EnvOk s := by
  refine ⟨ht, ?_, ?_⟩
  · rw [hm]; exact envOkF.2.1
  · rw [hm]; exact envOkF.2.2

theorem loadedOf (s : State) (hm : s.mem = mkMem 0) : ImageLoaded s := by
  have h := loaded 0
  unfold ImageLoaded at h ⊢
  rw [hm]
  exact h

theorem callPreOf (prog : Program) (s : State) (hm : s.mem = mkMem 0) (hsp : s.sp = sp0)
    (hr : HeapReach prog mkEnv [] R0 b0 n0 t0 s) : HeapCallPre (HeapReach prog) mkEnv mkArgs s := by
  have e : mkArgs.stackLo.toNat = 0x3e000 := by decide
  have e' : s.sp.toNat = 0x40100 := by rw [hsp]; decide
  refine ⟨hr, fun a h => h.elim, fun h => h, fun h => h, ⟨?_, ?_, ?_⟩, ?_⟩
  · show 0x3e000 + 8192 ≤ s.sp.toNat
    omega
  · show s.sp.toNat ≤ 2 ^ 48
    omega
  · intro a ha
    unfold stackBelow at ha
    rw [e, e'] at ha
    rw [hm]
    refine ⟨isRw _ a (by unfold RwSet; simp; omega), ?_⟩
    unfold InImage InRange
    rw [c1000000]
    omega
  · intro a ha
    unfold stackBelow at ha
    rw [e, e'] at ha
    show _ ∧ _
    omega

/-- A computed run that ends in a fault refutes the call's demonic reachability of its return. -/
theorem dead {k : State → State} (hk : KernelOk k) (s0 : State) (n : Nat) (t : State)
    (hrun : runX s0 n s0 = some t) (hst : t.status = .Exception "permission fault") (tr : List Effect)
    (hreach : StepReachesTrace (kernelProgram k) (fun u _ => CallStop s0 u) s0 tr) : False := by
  obtain ⟨tr', h'⟩ := runX_sound hk s0 n s0 t tr hrun hreach
  cases h' with
  | here hd =>
    rcases hd with ⟨a, _, _⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [hst] at a; cases a
    · rw [hst] at hc; cases hc
    · rw [hst] at hc; cases hc
  | step hrun' _ _ => rw [hst] at hrun'; cases hrun'

/-! ## `calloc(1, 1)` -/

def stC : State :=
  { sF with pc := callocAddr, regs := ((RegFile.empty.write 0 1#64).write 1 1#64).write 30 0x1004d9c#64 }

theorem reachC (prog : Program) : HeapReach prog mkEnv [] R0 b0 n0 t0 stC :=
  HeapReach.frame (HeapReach.init heapInit envOk budget mappedWithin vaFits)
    (frameOf stC rfl (by simp only [stC, sF, sI, mkState]) (by simp only [stC, sF, sI, mkState])
      (by simp only [stC, sF, sI, mkState]) (by simp only [stC, sF, sI, mkState]))

def chkC : Bool :=
  match runX stC 200 stC with
  | some t => decide (t.status = .Exception "permission fault")
  | none => false

set_option maxRecDepth 100000 in
theorem chkC_true : chkC = true := by decide +kernel

theorem faultsC : ∃ t, runX stC 200 stC = some t ∧ t.status = .Exception "permission fault" := by
  have h := chkC_true
  unfold chkC at h
  split at h
  · rename_i t ht
    exact ⟨t, ht, of_decide_eq_true h⟩
  · exact absurd h (by decide)

theorem stC_notStop : ¬ CallStop stC stC := by
  rintro (⟨_, hp, _⟩ | ⟨c, hc⟩ | ⟨c, hc⟩)
  · exact absurd hp (by decide)
  · cases hc
  · cases hc

theorem not_callocOk {k : State → State} (hk : KernelOk k) :
    ¬ HeapCallocOk (kernelProgram k) (HeapReach (kernelProgram k)) := by
  intro H
  have hld : ImageLoaded stC := loadedOf stC rfl
  have hP : EnvOk stC ∧ stC.dit = true ∧ stC.sp.toNat % 16 = 0 ∧
      stC.regs.read 30 ∈ returnSites callocAddr ∧
      (HeapCallPre (HeapReach (kernelProgram k)) mkEnv mkArgs stC ∧
        stC.regs.read 0 = BitVec.ofNat 64 mkArgs.req ∧
        ¬ mkArgs.sec.regs 1 ∧ stC.regs.read 1 = BitVec.ofNat 64 mkArgs.req2 ∧
        mkArgs.req < 2 ^ 64 ∧ mkArgs.req2 < 2 ^ 64 ∧
        1 ≤ mkArgs.req * mkArgs.req2 ∧ mkArgs.req * mkArgs.req2 ≤ mkArgs.R ∧
        mallocPhysCost (mkArgs.req * mkArgs.req2) ≤ mkArgs.b ∧
        mapCountCost (mkArgs.req * mkArgs.req2) ≤ mkArgs.n ∧
        mapByteCost (mkArgs.req * mkArgs.req2) ≤ mkArgs.t) :=
    ⟨envOkOf stC rfl rfl, rfl, by decide, by decide,
      callPreOf _ stC rfl rfl (reachC _), by decide, fun h => h, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨hreach, _⟩ := (H mkEnv).1 mkArgs stC stC rfl rfl hld hld stC_notStop stC_notStop
    hP hP (lowEq_refl _ _)
  obtain ⟨t, hrun, hst⟩ := faultsC
  exact dead hk stC 200 t hrun hst [] hreach

/-! ## `realloc(NULL, 1)` -/

end Q811

/-- The negation of `ChachaPolyCt.heapReach_callocOk`. -/
theorem Q811.not_heapReach_callocOk :
    ¬ ∀ k, KernelOk k → HeapCallocOk (kernelProgram k) (HeapReach (kernelProgram k)) := by
  intro h
  obtain ⟨k, hk⟩ := ChachaPolyCt.exists_kernelOk
  exact Q811.not_callocOk hk (h k hk)

end

theorem solution :
    ¬ (∀ k, ChachaPolyCt.KernelOk k →
      ChachaPolyCt.HeapCallocOk (ChachaPolyCt.kernelProgram k)
        (ChachaPolyCt.HeapReach (ChachaPolyCt.kernelProgram k))) :=
  Q811.not_heapReach_callocOk
