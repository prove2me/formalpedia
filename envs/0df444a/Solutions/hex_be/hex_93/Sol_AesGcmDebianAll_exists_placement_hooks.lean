-- Prove2me | solution 1 for AesGcmDebianAll.exists_placement_hooks
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:48:33.820009+00:00
-- url     : https://prove2.me/submissions/3b3e942a-82aa-4ee1-b40d-d8fb1b57e7fb

import Definitions.hex_51.hex_35.Def_Musl_ExternHooks
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_b0.hex_63.Def_Glibc_Getauxval
import Definitions.hex_c0.hex_23.Def_Glibc_Getenv
import Definitions.hex_43.hex_39.Def_Glibc_Strtoul

section
/-! Shared lemmas for the `memcpy` and `CRYPTO_memcmp` hooks: writing bytes given by a function of
the address (`writeFn`), the heaps `fHeap` it produces, reading a byte string out of `↦ₛ`/`↦ᵣ`. -/

open Arm64

namespace AesGcmDebianAllNonvac.Hk

/-! ## Single-byte writes -/

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Memory.read8 Memory.write8
  by_cases h : x = a <;> simp [h]

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp [Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

theorem isAnon_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon x = m.isAnon x := by
  unfold Memory.isAnon Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

/-! ## Writing `f x` at each address `x` of a region -/

/-- Writes `f x` at each `x` of `[a, a + n)`. -/
def writeFn (f : BitVec 64 → BitVec 8) : Memory → BitVec 64 → Nat → Memory
  | m, _, 0 => m
  | m, a, n + 1 => writeFn f (m.write8 a (f a)) (a + 1#64) n

theorem inRegion_succ (a x : BitVec 64) (n : Nat) :
    InRegion a (n + 1) x ↔ x = a ∨ InRegion (a + 1#64) n x := by
  unfold InRegion
  bv_omega

theorem wf_read8 (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).read8 x = if InRegion a n x then f x else m.read8 x := by
  induction n with
  | zero => intro m a x; simp [writeFn, InRegion]
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, read8_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · subst h2
        simp [(inRegion_succ x x n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

theorem wf_perm (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).perm x = m.perm x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, perm_write8]

theorem wf_isAnon (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).isAnon x = m.isAnon x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, isAnon_write8]

theorem wf_isLazyFree (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).isLazyFree x = if InRegion a n x then false else m.isLazyFree x := by
  induction n with
  | zero => intro m a x; simp [writeFn, InRegion]
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, isLazyFree_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

/-! ## Heaps -/

/-- The heap owning `[a, a + n)` read-write with byte `f x` at `x`. -/
def fHeap (f : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.rw (f x)) else none }

theorem empty_union (h : Heap) : Heap.empty.union h = h := rfl

theorem empty_disjoint (h : Heap) : Heap.empty.Disjoint h := by
  refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
    fun _ => Or.inl rfl⟩
  intro γ k oa v h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

theorem ofNat_succ (a : BitVec 64) (i : Nat) :
    a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fHeap_holds (f : BitVec 64 → BitVec 8) : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    bs.length ≤ 2 ^ 64 →
    (∀ (i : Nat) (hi : i < bs.length), f (a + BitVec.ofNat 64 i) = bs[i]) →
    (pointsToBytes a bs).holds (fHeap f a bs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro a _ _
    show fHeap f a 0 = Heap.empty
    unfold fHeap Heap.empty
    congr
  | cons b bs ih =>
    intro a hn hf
    have hb : f a = b := by
      have := hf 0 (by simp)
      simpa using this
    refine ⟨Heap.singleton a b, fHeap f (a + 1#64) bs.length, ?_, ?_, rfl,
      ih (a + 1#64) (by simp at hn; omega) (fun i hi => by
        rw [ofNat_succ]
        exact hf (i + 1) (by simp; omega))⟩
    · have ha : ¬ InRegion (a + 1#64) bs.length a := by
        simp at hn
        unfold InRegion
        bv_omega
      refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases hx : x = a
        · subst hx
          exact Or.inr (Or.inl (by simp [fHeap, ha]))
        · exact Or.inl (by simp [Heap.singleton, hx])
      · intro γ k oa v h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · unfold fHeap Heap.singleton Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(inRegion_succ x x bs.length).2 (Or.inl rfl), hb]
      · by_cases h1 : InRegion (a + 1#64) bs.length x
        · simp [hx, h1, (inRegion_succ a x bs.length).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (bs.length + 1) x := fun h => by
            rcases (inRegion_succ a x bs.length).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

/-- `h'` is `h` with the values of some read-write cells changed. -/
def Rew (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨
    ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
  h'.auth = h.auth ∧ h'.frag = h.frag ∧ h'.mapped = h.mapped

theorem Rew.disjoint {h h' g : Heap} (r : Rew h h') (d : h.Disjoint g) : h'.Disjoint g := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · rw [e]; exact d1 a
    · rcases d1 a with h0 | h0 | ⟨c, c1, _⟩
      · rw [e1] at h0; cases h0
      · exact Or.inr (Or.inl h0)
      · rw [e1] at c1; cases c1
  · rw [ra]; exact d2
  · rw [rf]; exact d3
  · rw [ra, rf]; exact d4
  · rw [rm]; exact d5

theorem Rew.union_left {h h' : Heap} (g : Heap) (r : Rew h h') : Rew (h.union g) (h'.union g) := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · left; simp only [Heap.union, e]
    · right; exact ⟨b, b', by simp [Heap.union, e1], by simp [Heap.union, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem matches_fn {H H' : Heap} {m : Memory} {p : BitVec 64} {n : Nat}
    {f : BitVec 64 → BitVec 8}
    (hM : H.Matches m) (r : Rew H H')
    (hin : ∀ a, InRegion p n a → H'.phys a = some (.rw (f a)) ∧ ∃ b, H.phys a = some (.rw b))
    (hout : ∀ a, ¬ InRegion p n a → H'.phys a = H.phys a) :
    H'.Matches (writeFn f m p n) := by
  obtain ⟨_, ra, rf, rm⟩ := r
  obtain ⟨hM1, ⟨B, hB⟩, hM3⟩ := hM
  refine ⟨fun a c hc => ?_, ⟨B, fun γ hγ k => by rw [ra, rf]; exact hB γ hγ k⟩, fun a ha => ?_⟩
  · by_cases h : InRegion p n a
    · obtain ⟨h1, b, h2⟩ := hin a h
      rw [h1] at hc
      cases hc
      have := hM1 a _ h2
      simp only at this
      simp [wf_read8, wf_perm, wf_isLazyFree, h, this.2.1]
    · rw [hout a h] at hc
      have := hM1 a c hc
      cases c <;> simpa [wf_read8, wf_perm, wf_isLazyFree, h] using this
  · rw [rm] at ha
    rw [wf_perm, wf_isAnon]
    exact hM3 a ha

/-! ## Reading byte strings out of a matched heap -/

theorem union_phys_left {h₁ h₂ : Heap} {x : BitVec 64} {c : HeapCell}
    (hc : h₁.phys x = some c) : (h₁.union h₂).phys x = some c := by
  show (match h₁.phys x with | some b => some b | none => h₂.phys x) = some c
  rw [hc]

theorem union_phys_right {h₁ h₂ : Heap} (d : h₁.Disjoint h₂) {x : BitVec 64} {c : HeapCell}
    (hc : h₂.phys x = some c) : (h₁.union h₂).phys x = some c := by
  show (match h₁.phys x with | some b => some b | none => h₂.phys x) = some c
  rcases d.1 x with e | e | ⟨b, e1, e2⟩
  · rw [e]; exact hc
  · rw [e] at hc; cases hc
  · rw [e1]; rw [e2] at hc; exact hc

/-- Every cell of `h` is a cell of `H`. -/
def Sub (h H : Heap) : Prop := ∀ x c, h.phys x = some c → H.phys x = some c

theorem Sub.refl (h : Heap) : Sub h h := fun _ _ hc => hc

theorem Sub.left {h H : Heap} (g : Heap) (s : Sub h H) : Sub h (H.union g) :=
  fun x c hc => union_phys_left (s x c hc)

theorem Sub.right {h H g : Heap} (d : g.Disjoint H) (s : Sub h H) : Sub h (g.union H) :=
  fun x c hc => union_phys_right d (s x c hc)

theorem pts_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytes a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i]) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      apply union_phys_left
      simp [Heap.singleton]
    | succ i =>
      apply union_phys_right d
      rw [← ofNat_succ]
      exact ih (a + 1#64) h₂ h2h i (by simp at hi; omega)

theorem pts_phys_ro : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytesRO a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i]) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      apply union_phys_left
      simp [Heap.singletonRO]
    | succ i =>
      apply union_phys_right d
      rw [← ofNat_succ]
      exact ih (a + 1#64) h₂ h2h i (by simp at hi; omega)

theorem matches_read {H : Heap} {m : Memory} (hM : H.Matches m) {x : BitVec 64} {b : BitVec 8}
    (h : H.phys x = some (.rw b) ∨ H.phys x = some (.ro b)) : m.read8 x = b := by
  rcases h with h | h
  · exact (hM.1 x _ h).1
  · exact (hM.1 x _ h).1

/-- A `rw` cell of `h` at `x` and a `rw` cell of `g` at `x` contradict `h.Disjoint g`. -/
theorem disjoint_rw {h g : Heap} (d : h.Disjoint g) {x : BitVec 64} {b c : BitVec 8}
    (hb : h.phys x = some (.rw b)) (hc : g.phys x = some (.rw c)) : False := by
  rcases d.1 x with e | e | ⟨b', e1, _⟩
  · rw [e] at hb; cases hb
  · rw [e] at hc; cases hc
  · rw [e1] at hb; cases hb

/-- A heap with a `rw` cell at every address `a + i`, `i < n`, disjoint from a heap with a `rw` cell
at some address, has `n < 2 ^ 64`. -/
theorem lt_of_cover {h g : Heap} (d : h.Disjoint g) {a x : BitVec 64} {c : BitVec 8} {n : Nat}
    (hh : ∀ (i : Nat), i < n → ∃ b, h.phys (a + BitVec.ofNat 64 i) = some (.rw b))
    (hg : g.phys x = some (.rw c)) : n < 2 ^ 64 := by
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨b, hb⟩ := hh (x - a).toNat (Nat.lt_of_lt_of_le (BitVec.isLt _) hle)
  have hx : a + BitVec.ofNat 64 (x - a).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact BitVec.sub_add_cancel x a
  rw [hx] at hb
  exact disjoint_rw d hb hg

theorem stack_phys (sp : BitVec 64) (m : Memory) :
    (regionHeap (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack m).phys
        (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) =
      some (.rw (m.read8 (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack))) := by
  simp [regionHeap, InRegion, VerifiedLibraries.Musl.externStack]

theorem inRegion_add (a : BitVec 64) {i n : Nat} (h : i < n) :
    InRegion a n (a + BitVec.ofNat 64 i) := by
  unfold InRegion
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-! ## Register writes -/

theorem rd_x0 (s : State) (v : BitVec 64) : (s.writeReg64 .x0 v).readReg64 .x0 = v := by
  simp [State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

theorem rd_ne (s : State) (v : BitVec 64) (i : BitVec 5) (h : i ≠ 0#5) :
    (s.writeReg64 .x0 v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [State.writeReg64, State.readReg64, RegFile.write, RegFile.read, h]

end AesGcmDebianAllNonvac.Hk
end

section
/-! A concrete placement of `AesGcmDebianAll.opensslDebianAesGcmAllLib`: text at `0x100000`
(79792 bytes), read-only data objects from `0x120000`, the four writable `armcap.c` words at
`0x121000`-`0x121030`, `aes_core` `.rodata` at `0x122000`, `_bsaes_consts` at `0x125000`,
external functions from `0x130000`; every GOT access (`adrGotPage` site) relaxed to `NOP + ADR`.
Kernel-checked proofs that it is `Placeable` and `GotRelaxed`. -/

namespace AesGcmDebianAllNonvac

open Arm64 Arm64.Obj AesGcmDebianAll

/-! ## Decidability of the range conditions -/

instance (p t : BitVec 64) : Decidable (BranchInRange p t) := by
  unfold BranchInRange; infer_instance
instance (p t : BitVec 64) : Decidable (AdrpInRange p t) := by
  unfold AdrpInRange; infer_instance
instance (p t : BitVec 64) : Decidable (AdrInRange p t) := by
  unfold AdrInRange; infer_instance
instance (s : Nat) (t : BitVec 64) : Decidable (Lo12Aligned s t) := by
  unfold Lo12Aligned; infer_instance
instance (p t : BitVec 64) : Decidable (Imm19InRange p t) := by
  unfold Imm19InRange; infer_instance
instance (p t : BitVec 64) : Decidable (TstBr14InRange p t) := by
  unfold TstBr14InRange; infer_instance
instance (p t : BitVec 64) : Decidable (Prel32InRange p t) := by
  unfold Prel32InRange; infer_instance
instance (t : BitVec 64) : Decidable (Abs32InRange t) := by
  unfold Abs32InRange; infer_instance
instance (t : BitVec 64) : Decidable (TlsUInt32InRange t) := by
  unfold TlsUInt32InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelHi12InRange t) := by
  unfold TprelHi12InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelLo12InRange t) := by
  unfold TprelLo12InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelG1InRange t) := by
  unfold TprelG1InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelG0InRange t) := by
  unfold TprelG0InRange; infer_instance
instance (t : BitVec 64) : Decidable (TlsIeInRange t) := by
  unfold TlsIeInRange; infer_instance

instance (k : RelocKind) (p t : BitVec 64) : Decidable (CodeRelocInRange k p t) := by
  cases k <;> unfold CodeRelocInRange <;> infer_instance

instance (blk : CodeBlock) (pl : Placement) (k : RelocKind) (off : Nat) (p t : BitVec 64) :
    Decidable (blk.relocInRange pl k off p t) := by
  unfold CodeBlock.relocInRange
  split <;> infer_instance

/-! ## The placement -/

/-- Addresses of the non-block symbols. -/
def rhoTable : List (String × Nat) := [
  ("libcrypto_lib_aesv8_armx:.rodata", 0x120000),
  ("libcrypto_lib_gcm128:.rodata.str1.8+0x0", 0x120100),
  ("rem_4bit [libcrypto_lib_gcm128]", 0x120200),
  ("libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro", 0x120300),
  ("libcrypto_lib_armcap:.rodata.str1.8+0x0", 0x120400),
  ("trigger.0 [libcrypto_lib_armcap]", 0x121000),
  ("OPENSSL_armv8_rsa_neonized", 0x121010),
  ("OPENSSL_arm_midr", 0x121020),
  ("OPENSSL_armcap_P", 0x121030),
  ("libcrypto_lib_aes_core:.rodata", 0x122000),
  ("_bsaes_consts [libcrypto_lib_bsaes_armv8]", 0x125000),
  ("AES_cbc_encrypt", 0x130000),
  ("CRYPTO_clear_free", 0x130100),
  ("CRYPTO_malloc", 0x130200),
  ("getauxval", 0x130300),
  ("getenv", 0x130400),
  ("memcpy", 0x130500),
  ("memset", 0x130600),
  ("strtoul", 0x130700),
  ("usleep", 0x130800)]

/-- The byte offsets of the GOT accesses (`adrGotPage` relocations) of the text block. -/
def gotOffs : List Nat :=
  (opensslDebianAesGcmAllText.relocs.filter fun r => r.kind == .adrGotPage).map (·.off)

def pl0 : Placement where
  base := 0x100000#64
  ρ := fun s => BitVec.ofNat 64 ((lookup s rhoTable).getD 0)
  relax := fun off => decide (off ∈ gotOffs)
  b2b := fun _ => false

set_option maxRecDepth 100000

/-! ## Range conditions that hold whether or not a pair is relaxed

`relocInRange` branches on `gotPairAt`, which reads the code bytes; `Strong` is the conjunction of
the branches, so it can be checked without reading the (79792-byte) code list. -/

def Strong (kind : RelocKind) (place target : BitVec 64) : Prop :=
  match kind with
  | .adrGotPage => AdrpInRange place target
  | .ld64GotLo12Nc => AdrInRange place target ∧ Lo12Aligned 3 target
  | .tlsieAdrGottprelPage21 => TlsIeInRange target ∧ AdrpInRange place target
  | .tlsieLd64GottprelLo12Nc => TlsIeInRange target ∧ Lo12Aligned 3 target
  | k => CodeRelocInRange k place target

instance (k : RelocKind) (p t : BitVec 64) : Decidable (Strong k p t) := by
  cases k <;> unfold Strong <;> infer_instance

theorem relocInRange_of_strong (blk : CodeBlock) (pl : Placement) (k : RelocKind) (off : Nat)
    (p t : BitVec 64) (h : Strong k p t) : blk.relocInRange pl k off p t := by
  cases k <;> unfold Strong at h <;> unfold CodeBlock.relocInRange <;>
    (repeat' split) <;> first | trivial | exact h | exact h.1 | exact h.2

theorem code_len : opensslDebianAesGcmAllText.code.length = 79792 := by decide +kernel

theorem text_relocs_strong : ∀ r ∈ opensslDebianAesGcmAllText.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ 79792 ∧
    Strong r.kind (pl0.base + BitVec.ofNat 64 r.off)
      (opensslDebianAesGcmAllText.relocTarget pl0 r.off r) := by
  decide +kernel

theorem text_relocs_ok : ∀ r ∈ opensslDebianAesGcmAllLib.text.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ opensslDebianAesGcmAllLib.text.code.length ∧
    opensslDebianAesGcmAllLib.text.relocInRange pl0 r.kind r.off
      (pl0.base + BitVec.ofNat 64 r.off)
      (opensslDebianAesGcmAllLib.text.relocTarget pl0 r.off r) := by
  intro r hr
  obtain ⟨h1, h2, h3⟩ := text_relocs_strong r hr
  refine ⟨h1, ?_, relocInRange_of_strong _ _ _ _ _ _ h3⟩
  show r.off + 4 ≤ opensslDebianAesGcmAllText.code.length
  rw [code_len]; exact h2

theorem got_not_relaxable : ∀ off ∈ gotOffs, opensslDebianAesGcmAllText.relaxableAt off = false := by
  decide +kernel

theorem symbols_ok' : ∀ s ∈ opensslDebianAesGcmAllText.symbols, s.2 % 4 = 0 ∧ s.2 ≤ 79792 := by
  decide +kernel

theorem externs_ok' : ∀ e ∈ opensslDebianAesGcmAllText.externs,
    lookup e opensslDebianAesGcmAllText.symbols = none ∧ 79792 ≤ (pl0.ρ e - pl0.base).toNat := by
  decide +kernel

theorem text_placeable : opensslDebianAesGcmAllLib.text.Placeable pl0 where
  align_pos := by decide +kernel
  base_aligned := by decide +kernel
  no_wrap := by decide +kernel
  len_aligned := by decide +kernel
  relocs_nodup := by decide +kernel
  relocs_ok := text_relocs_ok
  relaxed_ok := by
    intro off r h
    exfalso
    simp only [CodeBlock.relaxedAt, Bool.and_eq_true] at h
    have hm : off ∈ gotOffs := of_decide_eq_true h.2
    have h1 : opensslDebianAesGcmAllText.relaxableAt off = true := h.1
    rw [got_not_relaxable off hm] at h1
    exact Bool.false_ne_true h1
  symbols_ok := by
    intro s hs
    show s.2 % 4 = 0 ∧ s.2 ≤ opensslDebianAesGcmAllText.code.length
    rw [code_len]; exact symbols_ok' s hs
  externs_ok := by
    intro e he
    show lookup e opensslDebianAesGcmAllText.symbols = none ∧
      opensslDebianAesGcmAllText.code.length ≤ (pl0.ρ e - pl0.base).toNat
    rw [code_len]; exact externs_ok' e he

theorem placeable : opensslDebianAesGcmAllLib.Placeable pl0 where
  text := text_placeable
  data_nodup := by decide +kernel
  data_ok := by decide +kernel
  data_relocs_ok := by decide +kernel

theorem gotRelaxed : GotRelaxed pl0 := by
  intro r hr hk
  have : r.off ∈ gotOffs := List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [hk]⟩, rfl⟩
  simp [gotDirect, pl0, this]

end AesGcmDebianAllNonvac
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`: a hook that
copies the `x2` bytes at `x1` to `x0` and returns to `x30`, leaving `x0`, meets both contracts. -/

open Arm64

namespace AesGcmDebianAllNonvac.Copy

open AesGcmDebianAllNonvac.Hk

/-- Writes, at each address `x` of `[x0, x0 + x2)`, the byte that was at `x - x0 + x1` on entry,
and returns to `x30`, leaving `x0`. -/
def hookMemcpy (s : State) : State :=
  (s.setMem (writeFn (fun x => s.mem.read8 (x - s.readReg64 .x0 + s.readReg64 .x1)) s.mem
    (s.readReg64 .x0) (s.readReg64 .x2).toNat)).setPC (s.readReg64 .lr)

/-- The two `memcpy` contracts, with the source assertion `P src bs` abstracted. -/
def cpySpec (P : BitVec 64 → List (BitVec 8) → SepProp) :
    Spec (BitVec 64 × BitVec 64 × List (BitVec 8)) :=
  VerifiedLibraries.Musl.cExtern
    (fun (dst, src, bs) s =>
      s.readReg64 .x0 = dst ∧ s.readReg64 .x1 = src ∧
      s.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (fun (dst, src, bs) => memRegion dst bs.length ∗ P src bs)
    (fun (dst, src, bs) sf => ⌜sf.readReg64 .x0 = dst⌝ ∗ (dst ↦ₛ bs) ∗ P src bs)

theorem hookMemcpy_ok (P : BitVec 64 → List (BitVec 8) → SepProp)
    (hP : ∀ src bs h, (P src bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (src + BitVec.ofNat 64 i) = some (.rw bs[i]) ∨
      h.phys (src + BitVec.ofNat 64 i) = some (.ro bs[i])) :
    HookOk hookMemcpy (cpySpec P) := by
  rintro ⟨dst, src, bs⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hPre, hS, d2, rfl, ⟨hD, hSrc, d3, rfl, ⟨mm, rfl⟩, hSrcH⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : bs.length < 2 ^ 64 :=
    lt_of_cover (h := (regionHeap dst bs.length mm).union hSrc) (a := dst) d2
      (fun i hi => ⟨mm.read8 (dst + BitVec.ofNat 64 i),
        union_phys_left (by simp [regionHeap, inRegion_add dst hi])⟩)
      (by rw [hS_eq]; exact stack_phys _ _)
  have hsub : Sub hSrc ((((regionHeap dst bs.length mm).union hSrc).union hS).union hR) :=
    Sub.left _ (Sub.left _ (Sub.right d3 (Sub.refl _)))
  have hsrc : ∀ (i : Nat) (hi : i < bs.length),
      s0.mem.read8 (src + BitVec.ofNat 64 i) = bs[i] := fun i hi => by
    apply matches_read hM
    rcases hP src bs hSrc hSrcH i hi with h | h
    · exact Or.inl (hsub _ _ h)
    · exact Or.inr (hsub _ _ h)
  let f : BitVec 64 → BitVec 8 := fun x => s0.mem.read8 (x - dst + src)
  have hf : ∀ (i : Nat) (hi : i < bs.length), f (dst + BitVec.ofNat 64 i) = bs[i] := by
    intro i hi
    show s0.mem.read8 (dst + BitVec.ofNat 64 i - dst + src) = bs[i]
    rw [BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.add_comm]
    exact hsrc i hi
  have r0 : Rew (regionHeap dst bs.length mm) (fHeap f dst bs.length) := by
    refine ⟨fun a => ?_, rfl, rfl, rfl⟩
    by_cases h : InRegion dst bs.length a
    · exact Or.inr ⟨mm.read8 a, f a, by simp [regionHeap, h], by simp [fHeap, h]⟩
    · left; simp [regionHeap, fHeap, h]
  have r0' := Rew.union_left hSrc r0
  have r1 := Rew.union_left hS r0'
  have r2 := Rew.union_left hR r1
  have hmem : (hookMemcpy s0).mem = writeFn f s0.mem dst bs.length := by
    show writeFn (fun x => s0.mem.read8 (x - s0.readReg64 .x0 + s0.readReg64 .x1)) s0.mem
      (s0.readReg64 .x0) (s0.readReg64 .x2).toNat = _
    rw [hx0, hx1, hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨?_, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩, ?_⟩⟩
  · intro a hfr
    rw [hmem]
    have hout : ¬ InRegion dst bs.length a := by
      intro h
      have := hM.1 a (.rw (mm.read8 a)) (by simp [Heap.union, regionHeap, h])
      simp only at this
      simp [Memory.Frozen, this.2.1, Perm.rw, Perm.frozen] at hfr
    simp [wf_read8, wf_perm, wf_isLazyFree, wf_isAnon, hout]
  · rw [hmem]
    refine ⟨(((fHeap f dst bs.length).union hSrc).union hS).union hR,
      ⟨((fHeap f dst bs.length).union hSrc).union hS, hR, r1.disjoint d1, rfl,
        ⟨(fHeap f dst bs.length).union hSrc, hS, r0'.disjoint d2, rfl,
          ⟨Heap.empty, (fHeap f dst bs.length).union hSrc, empty_disjoint _,
            (empty_union _).symm, ⟨rfl, hx0⟩,
            ⟨fHeap f dst bs.length, hSrc, r0.disjoint d3, rfl,
              fHeap_holds f bs dst (Nat.le_of_lt hn) hf, hSrcH⟩⟩, ⟨mS, hSh⟩⟩, hRh⟩,
      matches_fn hM r2 (fun a h => ⟨by simp [Heap.union, fHeap, h],
        mm.read8 a, by simp [Heap.union, regionHeap, h]⟩) (fun a h => by
          simp [Heap.union, fHeap, regionHeap, h])⟩

theorem hookMemcpy_ok_owned : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemcpySpec :=
  hookMemcpy_ok pointsToBytes (fun src bs h hh i hi => Or.inl (pts_phys bs src h hh i hi))

theorem hookMemcpy_ok_ro : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemcpyROSpec :=
  hookMemcpy_ok pointsToBytesRO (fun src bs h hh i hi => Or.inr (pts_phys_ro bs src h hh i hi))

end AesGcmDebianAllNonvac.Copy
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemsetSpec`: a hook that writes `x2` copies of
the low byte of `x1` at `x0` and returns to `x30` meets the contract. Copied from the
Poly1305 (Debian libsodium) non-vacuity proof, `poly1305-debian-ct-readings/proofs/Memset.lean`,
under a new namespace. Self-contained against the published bundles. -/

open Arm64

namespace AesGcmDebianAllNonvac.Fill

/-! ## Single-byte writes -/

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Memory.read8 Memory.write8
  by_cases h : x = a <;> simp [h]

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp [Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

theorem isAnon_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon x = m.isAnon x := by
  unfold Memory.isAnon Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

/-! ## Writing `n` copies of a byte -/

theorem inRegion_succ (a x : BitVec 64) (n : Nat) :
    InRegion a (n + 1) x ↔ x = a ∨ InRegion (a + 1#64) n x := by
  unfold InRegion
  bv_omega

theorem zeros_read8 (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).read8 x = if InRegion a n x then c else m.read8 x := by
  induction n with
  | zero => intro m a x; simp [Memory.writeBytes, InRegion]
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, read8_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

theorem zeros_perm (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).perm x = m.perm x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, perm_write8]

theorem zeros_isAnon (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).isAnon x = m.isAnon x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, isAnon_write8]

theorem zeros_isLazyFree (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).isLazyFree x =
      if InRegion a n x then false else m.isLazyFree x := by
  induction n with
  | zero => intro m a x; simp [Memory.writeBytes, InRegion]
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, isLazyFree_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

/-! ## Heaps -/

/-- The heap owning `[a, a + n)` read-write with every byte zero. -/
def zHeap (c : BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.rw c) else none }

theorem empty_union (h : Heap) : Heap.empty.union h = h := rfl

theorem zHeap_holds (c : BitVec 8) (n : Nat) : ∀ (a : BitVec 64), n ≤ 2 ^ 64 →
    (pointsToBytes a (List.replicate n c)).holds (zHeap c a n) := by
  induction n with
  | zero =>
    intro a _
    show zHeap c a 0 = Heap.empty
    unfold zHeap Heap.empty
    congr
  | succ n ih =>
    intro a hn
    refine ⟨Heap.singleton a c, zHeap c (a + 1#64) n, ?_, ?_, rfl, ih (a + 1#64) (by omega)⟩
    · have ha : ¬ InRegion (a + 1#64) n a := by
        unfold InRegion
        bv_omega
      refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases hx : x = a
        · subst hx
          exact Or.inr (Or.inl (by simp [zHeap, ha]))
        · exact Or.inl (by simp [Heap.singleton, hx])
      · intro γ k oa v h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · unfold zHeap Heap.singleton Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(inRegion_succ x x n).2 (Or.inl rfl)]
      · by_cases h1 : InRegion (a + 1#64) n x
        · simp [hx, h1, (inRegion_succ a x n).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (n + 1) x := fun h => by
            rcases (inRegion_succ a x n).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

/-- `h'` is `h` with the values of some read-write cells changed. -/
def Rew (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨
    ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
  h'.auth = h.auth ∧ h'.frag = h.frag ∧ h'.mapped = h.mapped

theorem Rew.disjoint {h h' g : Heap} (r : Rew h h') (d : h.Disjoint g) : h'.Disjoint g := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · rw [e]; exact d1 a
    · rcases d1 a with h0 | h0 | ⟨c, c1, _⟩
      · rw [e1] at h0; cases h0
      · exact Or.inr (Or.inl h0)
      · rw [e1] at c1; cases c1
  · rw [ra]; exact d2
  · rw [rf]; exact d3
  · rw [ra, rf]; exact d4
  · rw [rm]; exact d5

theorem Rew.union_left {h h' : Heap} (g : Heap) (r : Rew h h') : Rew (h.union g) (h'.union g) := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · left; simp only [Heap.union, e]
    · right; exact ⟨b, b', by simp [Heap.union, e1], by simp [Heap.union, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem matches_zeros {H H' : Heap} {m : Memory} {p : BitVec 64} {n : Nat} {c : BitVec 8}
    (hM : H.Matches m) (r : Rew H H')
    (hin : ∀ a, InRegion p n a → H'.phys a = some (.rw c) ∧ ∃ b, H.phys a = some (.rw b))
    (hout : ∀ a, ¬ InRegion p n a → H'.phys a = H.phys a) :
    H'.Matches (m.writeBytes p (List.replicate n c)) := by
  obtain ⟨_, ra, rf, rm⟩ := r
  obtain ⟨hM1, ⟨B, hB⟩, hM3⟩ := hM
  refine ⟨fun a c hc => ?_, ⟨B, fun γ hγ k => by rw [ra, rf]; exact hB γ hγ k⟩, fun a ha => ?_⟩
  · by_cases h : InRegion p n a
    · obtain ⟨h1, b, h2⟩ := hin a h
      rw [h1] at hc
      cases hc
      have := hM1 a _ h2
      simp only at this
      simp [zeros_read8, zeros_perm, zeros_isLazyFree, h, this.2.1]
    · rw [hout a h] at hc
      have := hM1 a c hc
      cases c <;> simpa [zeros_read8, zeros_perm, zeros_isLazyFree, h] using this
  · rw [rm] at ha
    rw [zeros_perm, zeros_isAnon]
    exact hM3 a ha

/-! ## The hook -/

/-- Writes `x2` copies of the low byte of `x1` at `x0` and returns to `x30`, leaving `x0`. -/
def hookMemset (s : State) : State :=
  (s.setMem (s.mem.writeBytes (s.readReg64 .x0)
    (List.replicate (s.readReg64 .x2).toNat ((s.readReg32 .x1).truncate 8)))).setPC (s.readReg64 .lr)

theorem hookMemset_ok : HookOk hookMemset VerifiedLibraries.Musl.cryptoMemsetSpec := by
  rintro ⟨p, c, n⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hReg, hS, d2, rfl, ⟨mm, rfl⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : n < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hle => ?_
    have hin : InRegion p n (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) := by
      unfold InRegion
      exact Nat.lt_of_lt_of_le (BitVec.isLt _) hle
    rcases d2.1 (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) with h | h | ⟨c, h, _⟩
    · simp [regionHeap, hin] at h
    · simp [hS_eq, regionHeap, InRegion, VerifiedLibraries.Musl.externStack] at h
    · simp [regionHeap, hin] at h
  have r0 : Rew (regionHeap p n mm) (zHeap c p n) := by
    refine ⟨fun a => ?_, rfl, rfl, rfl⟩
    by_cases h : InRegion p n a
    · exact Or.inr ⟨mm.read8 a, c, by simp [regionHeap, h], by simp [zHeap, h]⟩
    · left; simp [regionHeap, zHeap, h]
  have r1 := Rew.union_left hS r0
  have r2 := Rew.union_left hR r1
  have hmem : (hookMemset s0).mem = s0.mem.writeBytes p (List.replicate n c) := by
    simp only [hookMemset, hx0, hx1, hx2]; rfl
  have hd0 : Heap.empty.Disjoint (zHeap c p n) := by
    refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
      fun _ => Or.inl rfl⟩
    intro γ k oa v h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  refine ⟨?_, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩, ?_⟩⟩
  · intro a hfr
    rw [hmem]
    have hout : ¬ InRegion p n a := by
      intro h
      have := hM.1 a (.rw (mm.read8 a)) (by simp [Heap.union, regionHeap, h])
      simp only at this
      simp [Memory.Frozen, this.2.1, Perm.rw, Perm.frozen] at hfr
    simp [zeros_read8, zeros_perm, zeros_isLazyFree, zeros_isAnon, hout]
  · rw [hmem]
    refine ⟨((zHeap c p n).union hS).union hR,
      ⟨(zHeap c p n).union hS, hR, r1.disjoint d1, rfl,
        ⟨zHeap c p n, hS, r0.disjoint d2, rfl,
          ⟨Heap.empty, zHeap c p n, hd0, (empty_union _).symm, ⟨rfl, hx0⟩,
            zHeap_holds c n p (Nat.le_of_lt hn)⟩, ⟨mS, hSh⟩⟩, hRh⟩,
      matches_zeros hM r2 (fun a h => ⟨by simp [Heap.union, zHeap, h],
        mm.read8 a, by simp [Heap.union, regionHeap, h]⟩) (fun a h => by
          simp [Heap.union, zHeap, regionHeap, h])⟩

end AesGcmDebianAllNonvac.Fill
end

section
/-! Non-vacuity of glibc's hook contracts `Glibc.getauxvalSpec`, `Glibc.getenvSpec` and
`Glibc.strtoulSpec`:
- for a total `aux`, a hook that writes `(aux x0).getD 0` to `x0` and returns to `x30` meets
  `getauxvalSpec aux ea` (`errno` is left unchanged);
- a hook that writes `0` to `x0` and returns to `x30` meets `getenvSpec []`;
- `hookStrtoul isSpace ea` reads the NUL-terminated string at `x0`, computes
  `Glibc.strtoulRun isSpace s w2` and writes the value to `x0`, the `errno` it sets to the four bytes
  at `ea`, the end pointer to the eight bytes at `x1` when `x1 ≠ 0`, and returns to `x30`; it meets
  `strtoulSpec isSpace ea`. -/

open Arm64

namespace AesGcmDebianAllNonvac.Gl

open AesGcmDebianAllNonvac.Hk

/-! ## Heap algebra -/

theorem union_empty (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; simp only [Heap.union, Heap.empty]; cases h.phys a <;> rfl
  · funext γ k; simp only [Heap.union, Heap.empty]; cases h.auth γ k <;> rfl
  · funext γ k; simp only [Heap.union, Heap.empty]; cases h.frag γ k <;> rfl
  · funext a; simp [Heap.union, Heap.empty]

theorem disjoint_empty (h : Heap) : h.Disjoint Heap.empty := by
  refine ⟨fun _ => Or.inr (Or.inl rfl), fun _ _ => Or.inr rfl, fun _ _ => Or.inr rfl, ?_,
    fun _ => Or.inr rfl⟩
  intro γ k oa v h
  rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

theorem Disjoint.symm {h g : Heap} (d : h.Disjoint g) : g.Disjoint h := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, fun γ k => (d2 γ k).symm, fun γ k => (d3 γ k).symm,
    fun γ k oa v hh => d4 γ k oa v hh.symm, fun a => (d5 a).symm⟩
  rcases d1 a with e | e | ⟨b, e1, e2⟩
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  · exact Or.inr (Or.inr ⟨b, e2, e1⟩)

theorem sep_emp (P : SepProp) : (P ∗ emp) = P := by
  apply SepProp.ext
  funext h
  apply propext
  constructor
  · rintro ⟨h₁, h₂, -, rfl, hP, rfl⟩
    rw [union_empty]; exact hP
  · intro hP
    exact ⟨h, Heap.empty, disjoint_empty h, (union_empty h).symm, hP, rfl⟩

/-- The heap of `a ↦ₛ bs` is unique. -/
theorem pts_unique : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h h' : Heap),
    (pointsToBytes a bs).holds h → (pointsToBytes a bs).holds h' → h = h' := by
  intro bs
  induction bs with
  | nil => intro a h h' e e'; exact e.trans e'.symm
  | cons b bs ih =>
    intro a h h' hh hh'
    obtain ⟨h₁, h₂, -, rfl, e1, e2⟩ := hh
    obtain ⟨h₁', h₂', -, rfl, e1', e2'⟩ := hh'
    have : h₁ = h₁' := e1.trans e1'.symm
    rw [this, ih _ _ _ e2 e2']

/-! ## Byte lists of words -/

/-- The little-endian bytes of a 32-bit word. -/
def le32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

/-- The little-endian bytes of a 64-bit word. -/
def le64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
    v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

theorem pointsTo32_eq (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) = pointsToBytes a (le32 v) := by
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  simp only [pointsTo32, le32, pointsToBytes, sep_emp, BitVec.add_zero, h2, h3]

theorem pointsTo64_eq (a : BitVec 64) (v : BitVec 64) : (a ↦₆₄ v) = pointsToBytes a (le64 v) := by
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  simp only [pointsTo64, le64, pointsToBytes, sep_emp, BitVec.add_zero, h2, h3, h4, h5, h6, h7]

/-- The bytes `endCell ep w` owns. -/
def endBytes (ep w : BitVec 64) : List (BitVec 8) := if ep = 0 then [] else le64 w

theorem endCell_eq (ep w : BitVec 64) : Glibc.endCell ep w = pointsToBytes ep (endBytes ep w) := by
  unfold Glibc.endCell endBytes
  split
  · rfl
  · exact pointsTo64_eq ep w

/-- Byte `x` of the list `bs` laid out at `a`. -/
def byteFn (bs : List (BitVec 8)) (a x : BitVec 64) : BitVec 8 := bs.getD (x - a).toNat 0

theorem byteFn_at (bs : List (BitVec 8)) (a : BitVec 64) {i : Nat} (hi : i < bs.length)
    (hn : bs.length ≤ 2 ^ 64) : byteFn bs a (a + BitVec.ofNat 64 i) = bs[i] := by
  unfold byteFn
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [hi]

/-- The heap of `a ↦ₛ bs`. -/
theorem pts_eq_fHeap (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap) (hn : bs.length ≤ 2 ^ 64)
    (hh : (pointsToBytes a bs).holds h) : h = fHeap (byteFn bs a) a bs.length :=
  pts_unique bs a h _ hh (fHeap_holds _ bs a hn fun _ hi => byteFn_at bs a hi hn)

/-! ## Updating the bytes of one region -/

/-- `h'` is `h` with the read-write cells of `[p, p + n)` set to `f`. -/
structure Upd (p : BitVec 64) (n : Nat) (f : BitVec 64 → BitVec 8) (h h' : Heap) : Prop where
  rew : Rew h h'
  inr : ∀ a, InRegion p n a → h'.phys a = some (.rw (f a)) ∧ ∃ b, h.phys a = some (.rw b)
  out : ∀ a, ¬ InRegion p n a → h'.phys a = h.phys a

theorem Upd.union_left {p : BitVec 64} {n : Nat} {f : BitVec 64 → BitVec 8} {h h' : Heap} (g : Heap) (u : Upd p n f h h') :
    Upd p n f (h.union g) (h'.union g) := by
  refine ⟨Rew.union_left g u.rew, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨e1, b, e2⟩ := u.inr a ha
    exact ⟨union_phys_left e1, b, union_phys_left e2⟩
  · simp only [Heap.union, u.out a ha]

theorem Rew.union_right {h h' : Heap} (g : Heap) (r : Rew h h') :
    Rew (g.union h) (g.union h') := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · cases e : g.phys a with
    | some c => left; simp only [Heap.union, e]
    | none =>
      rcases r1 a with e' | ⟨b, b', e1, e2⟩
      · left; simp only [Heap.union, e, e']
      · right; exact ⟨b, b', by simp [Heap.union, e, e1], by simp [Heap.union, e, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem Upd.union_right {p : BitVec 64} {n : Nat} {f : BitVec 64 → BitVec 8} {h h' g : Heap}
    (d : g.Disjoint h) (u : Upd p n f h h') :
    Upd p n f (g.union h) (g.union h') := by
  refine ⟨Rew.union_right g u.rew, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨e1, b, e2⟩ := u.inr a ha
    have hg : g.phys a = none := by
      rcases d.1 a with e | e | ⟨c, _, e3⟩
      · exact e
      · rw [e] at e2; cases e2
      · rw [e3] at e2; cases e2
    refine ⟨?_, b, ?_⟩ <;> simp [Heap.union, hg, e1, e2]
  · simp only [Heap.union, u.out a ha]

theorem Rew.disjoint_right {h h' g : Heap} (r : Rew h h') (d : g.Disjoint h) : g.Disjoint h' :=
  Disjoint.symm (r.disjoint (Disjoint.symm d))

theorem upd_fHeap (g f : BitVec 64 → BitVec 8) (p : BitVec 64) (n : Nat) :
    Upd p n f (fHeap g p n) (fHeap f p n) := by
  refine ⟨⟨fun a => ?_, rfl, rfl, rfl⟩, fun a ha => ?_, fun a ha => ?_⟩
  · by_cases ha : InRegion p n a
    · exact Or.inr ⟨g a, f a, by simp [fHeap, ha], by simp [fHeap, ha]⟩
    · left; simp [fHeap, ha]
  · exact ⟨by simp [fHeap, ha], g a, by simp [fHeap, ha]⟩
  · simp [fHeap, ha]

theorem keepsFrozen_wf {m : Memory} {p : BitVec 64} {n : Nat} (f : BitVec 64 → BitVec 8)
    (hp : ∀ a, InRegion p n a → m.perm a = some Perm.rw) : m.KeepsFrozen (writeFn f m p n) := by
  intro a hfr
  have hout : ¬ InRegion p n a := by
    intro h
    simp [Memory.Frozen, hp a h, Perm.rw, Perm.frozen] at hfr
  simp [wf_read8, wf_perm, wf_isLazyFree, wf_isAnon, hout]

theorem keepsFrozen_trans {m m1 m2 : Memory} (k1 : m.KeepsFrozen m1) (k2 : m1.KeepsFrozen m2) :
    m.KeepsFrozen m2 := by
  intro a hfr
  obtain ⟨r1, p1, l1, a1⟩ := k1 a hfr
  have hfr1 : m1.Frozen a := by unfold Memory.Frozen at *; rw [p1]; exact hfr
  obtain ⟨r2, p2, l2, a2⟩ := k2 a hfr1
  exact ⟨r2.trans r1, p2.trans p1, l2.trans l1, a2.trans a1⟩

/-! ## `getauxval` and `getenv` -/

/-- `x0 := (aux x0).getD 0`; returns to `x30`. -/
def hookGetauxval (aux : BitVec 64 → Option (BitVec 64)) (s : State) : State :=
  (s.writeReg64 .x0 ((aux (s.readReg64 .x0)).getD 0)).setPC (s.readReg64 .lr)

/-- `x0 := 0`; returns to `x30`. -/
def hookZero (s : State) : State :=
  (s.writeReg64 .x0 0#64).setPC (s.readReg64 .lr)

theorem hookGetauxval_ok (aux : BitVec 64 → Option (BitVec 64)) (ea : BitVec 64)
    (htot : ∀ t, (aux t).isSome) :
    HookOk (hookGetauxval aux) (Glibc.getauxvalSpec aux ea) := by
  rintro ⟨t, e⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0⟩,
    ⟨hPre, hS, d2, rfl, hPreH, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hv : (hookGetauxval aux s0).readReg64 .x0 = (aux t).getD 0 := by
    show (s0.writeReg64 .x0 _).readReg64 .x0 = _
    rw [rd_x0, hx0]
  have he : Glibc.auxErrno aux t e = e := by simp [Glibc.auxErrno, htot t]
  refine ⟨fun a _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩,
    ⟨rfl, rd_ne s0 _ 19#5 (by decide), rd_ne s0 _ 20#5 (by decide), rd_ne s0 _ 21#5 (by decide),
      rd_ne s0 _ 22#5 (by decide), rd_ne s0 _ 23#5 (by decide), rd_ne s0 _ 24#5 (by decide),
      rd_ne s0 _ 25#5 (by decide), rd_ne s0 _ 26#5 (by decide), rd_ne s0 _ 27#5 (by decide),
      rd_ne s0 _ 28#5 (by decide), rd_ne s0 _ 29#5 (by decide), rfl⟩, ?_⟩⟩
  exact ⟨(hPre.union hS).union hR,
    ⟨hPre.union hS, hR, d1, rfl,
      ⟨hPre, hS, d2, rfl,
        ⟨Heap.empty, hPre, empty_disjoint _, rfl, ⟨rfl, hv⟩, by rw [he]; exact hPreH⟩,
        ⟨mS, hSh⟩⟩, hRh⟩, hM⟩

theorem envLookup_nil (n : List (BitVec 8)) : Glibc.envLookup [] n = none := by
  unfold Glibc.envLookup; split <;> simp

theorem hookZero_ok_getenv : HookOk hookZero (Glibc.getenvSpec []) := by
  rintro ⟨p, n⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0⟩,
    ⟨hPre, hS, d2, rfl, hPreH, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hv : (hookZero s0).readReg64 .x0 = ((Glibc.envLookup [] n).map Prod.fst).getD 0 := by
    show (s0.writeReg64 .x0 _).readReg64 .x0 = _
    rw [rd_x0, envLookup_nil]; rfl
  refine ⟨fun a _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩,
    ⟨rfl, rd_ne s0 _ 19#5 (by decide), rd_ne s0 _ 20#5 (by decide), rd_ne s0 _ 21#5 (by decide),
      rd_ne s0 _ 22#5 (by decide), rd_ne s0 _ 23#5 (by decide), rd_ne s0 _ 24#5 (by decide),
      rd_ne s0 _ 25#5 (by decide), rd_ne s0 _ 26#5 (by decide), rd_ne s0 _ 27#5 (by decide),
      rd_ne s0 _ 28#5 (by decide), rd_ne s0 _ 29#5 (by decide), rfl⟩, ?_⟩⟩
  exact ⟨(hPre.union hS).union hR,
    ⟨hPre.union hS, hR, d1, rfl,
      ⟨hPre, hS, d2, rfl,
        ⟨Heap.empty, hPre, empty_disjoint _, rfl, ⟨rfl, hv⟩, hPreH⟩, ⟨mS, hSh⟩⟩, hRh⟩, hM⟩

/-! ## `strtoul` -/

/-- The bytes of the NUL-terminated string at `a`, scanning at most `fuel` bytes. -/
def readCStr (m : Memory) : BitVec 64 → Nat → List (BitVec 8)
  | _, 0 => []
  | a, n + 1 => if m.read8 a = 0#8 then [] else m.read8 a :: readCStr m (a + 1#64) n

theorem readCStr_eq (m : Memory) : ∀ (s : List (BitVec 8)) (a : BitVec 64) (fuel : Nat),
    s.length < fuel → 0#8 ∉ s →
    (∀ (i : Nat) (hi : i < s.length + 1),
      m.read8 (a + BitVec.ofNat 64 i) = (s ++ [0#8])[i]'(by simpa using hi)) →
    readCStr m a fuel = s := by
  intro s
  induction s with
  | nil =>
    intro a fuel hf _ hr
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have h0 := hr 0 (by simp)
    simp only [BitVec.add_zero] at h0
    simp [readCStr, h0]
  | cons b s ih =>
    intro a fuel hf hz hr
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have h0 := hr 0 (by simp)
    simp only [BitVec.add_zero] at h0
    have hb : b ≠ 0#8 := fun e => hz (e ▸ List.mem_cons_self)
    rw [readCStr, h0]
    simp only [List.cons_append, List.getElem_cons_zero, hb, if_false]
    rw [ih (a + 1#64) fuel (by simp at hf; omega) (fun e => hz (List.mem_cons_of_mem _ e))
      (fun i hi => by rw [ofNat_succ]; simpa using hr (i + 1) (by simp at hi ⊢; omega))]

/-- The `errno` bytes after the call: `le32 v` at `ea` when `strtoul` sets `errno` to `v`, else
memory as it is. -/
def errFn (m : Memory) (ea : BitVec 64) (oe : Option (BitVec 32)) (x : BitVec 64) : BitVec 8 :=
  match oe with
  | some v => byteFn (le32 v) ea x
  | none => m.read8 x

/-- The `*endptr` bytes after the call: `le64 (p + k)` at `ep` when `strtoul` gives the offset `k`,
else memory as it is. -/
def endFn (m : Memory) (p ep : BitVec 64) (ok : Option Nat) (x : BitVec 64) : BitVec 8 :=
  match ok with
  | some k => byteFn (le64 (p + BitVec.ofNat 64 k)) ep x
  | none => m.read8 x

/-- `strtoul` with the string at `p`, `endptr = ep` and the outcome `o`: writes `errno` (`errFn`)
at `ea`, then `*endptr` (`endFn`) when `ep ≠ 0`, `x0 := o.value`, and returns to `x30`. -/
def strtoulCore (ea p ep : BitVec 64) (o : Glibc.StrtoulOut) (s : State) : State :=
  let m1 := writeFn (errFn s.mem ea o.errno) s.mem ea 4
  ((s.writeReg64 .x0 o.value).setMem
    (writeFn (endFn m1 p ep o.endOfs) m1 ep (endBytes ep 0).length)).setPC (s.readReg64 .lr)

/-- `strtoul`: reads the NUL-terminated string at `x0` (scanning at most `2 ^ 64` bytes) and runs
`strtoulCore` on `Glibc.strtoulRun isSpace s w2`, with `endptr = x1`. -/
def hookStrtoul (isSpace : BitVec 8 → Bool) (ea : BitVec 64) (s : State) : State :=
  strtoulCore ea (s.readReg64 .x0) (s.readReg64 .x1)
    (Glibc.strtoulRun isSpace (readCStr s.mem (s.readReg64 .x0) (2 ^ 64)) (s.readReg32 .x2)) s

theorem endBytes_length (ep w : BitVec 64) : (endBytes ep w).length = (endBytes ep 0).length := by
  unfold endBytes; split <;> rfl

theorem errFn_at (m : Memory) (ea : BitVec 64) (oe : Option (BitVec 32)) (e : BitVec 32)
    (hm : ∀ (i : Nat) (hi : i < (le32 e).length), m.read8 (ea + BitVec.ofNat 64 i) = (le32 e)[i]) :
    ∀ (i : Nat) (hi : i < (le32 (oe.getD e)).length),
      errFn m ea oe (ea + BitVec.ofNat 64 i) = (le32 (oe.getD e))[i] := by
  intro i hi
  cases oe with
  | some v => exact byteFn_at _ _ hi (by simp [le32])
  | none => exact hm i hi

theorem endFn_at (m : Memory) (p ep : BitVec 64) (ok : Option Nat) (w : BitVec 64)
    (hm : ∀ (i : Nat) (hi : i < (endBytes ep w).length),
      m.read8 (ep + BitVec.ofNat 64 i) = (endBytes ep w)[i]) :
    ∀ (i : Nat) (hi : i < (endBytes ep ((ok.map fun k => p + BitVec.ofNat 64 k).getD w)).length),
      endFn m p ep ok (ep + BitVec.ofNat 64 i) =
        (endBytes ep ((ok.map fun k => p + BitVec.ofNat 64 k).getD w))[i] := by
  intro i hi
  cases ok with
  | some k =>
    have hl : (endBytes ep (p + BitVec.ofNat 64 k)).length ≤ 2 ^ 64 := by
      unfold endBytes; split <;> simp [le64]
    by_cases hep : ep = 0
    · simp [endBytes, hep] at hi
    · simp only [Option.map_some, Option.getD_some] at hi ⊢
      have e1 := byteFn_at _ ep hi hl
      simp only [endBytes, hep, if_false] at e1 ⊢
      exact e1
  | none => exact hm i hi

theorem hookStrtoul_ok (isSpace : BitVec 8 → Bool) (ea : BitVec 64) :
    HookOk (hookStrtoul isSpace ea) (Glibc.strtoulSpec isSpace ea) := by
  rintro ⟨p, s, ep, w, b, e⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hPre, hS, d2, rfl, ⟨Hc, H3, d3, rfl, hHc, ⟨He, Herr, d4, rfl, hHe, hHerr⟩⟩,
      ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  obtain ⟨Heap.empty, Hs, d5, rfl, ⟨rfl, hz⟩, hHs⟩ := hHc
  -- the string
  have hsubS : Sub Hs ((((Heap.empty.union Hs).union (He.union Herr)).union hS).union hR) :=
    Sub.left _ (Sub.left _ (Sub.left _ (Sub.right d5 (Sub.refl _))))
  have hlen : s.length < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hge => ?_
    have e1 := pts_phys_ro _ p Hs hHs s.length (by simp)
    have e2 := pts_phys_ro _ p Hs hHs (s.length - 2 ^ 64) (by simp; omega)
    have hx : BitVec.ofNat 64 (s.length - 2 ^ 64) = BitVec.ofNat 64 s.length := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hx, e1] at e2
    simp only [Option.some.injEq, HeapCell.ro.injEq] at e2
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by omega)] at e2
    simp only [Nat.sub_self, List.getElem_cons_zero] at e2
    exact hz (e2 ▸ List.getElem_mem _)
  have hstr : readCStr s0.mem p (2 ^ 64) = s := by
    refine readCStr_eq _ s p _ hlen hz fun i hi => ?_
    exact matches_read hM (Or.inr (hsubS _ _ (pts_phys_ro _ p Hs hHs i (by simpa using hi))))
  obtain ⟨o, ho⟩ : ∃ o, o = Glibc.strtoulRun isSpace s b := ⟨_, rfl⟩
  have hhook : hookStrtoul isSpace ea s0 = strtoulCore ea p ep o s0 := by
    unfold hookStrtoul; rw [hx0, hx1, hx2, hstr, ho]
  rw [hhook]
  -- the writes
  obtain ⟨f1, hf1⟩ : ∃ f, f = errFn s0.mem ea o.errno := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, m = writeFn f1 s0.mem ea 4 := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n, n = (endBytes ep 0).length := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f, f = endFn m1 p ep o.endOfs := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m, m = writeFn f2 m1 ep n2 := ⟨_, rfl⟩
  have hmem : (strtoulCore ea p ep o s0).mem = m2 := by
    rw [hm2, hf2, hm1, hf1, hn2]; rfl
  -- the heaps of the cells written
  rw [Glibc.errnoAt, pointsTo32_eq] at hHerr
  rw [endCell_eq] at hHe
  have hErrEq : Herr = fHeap (byteFn (le32 e) ea) ea 4 := pts_eq_fHeap _ _ _ (by simp [le32]) hHerr
  have hEEq : He = fHeap (byteFn (endBytes ep w) ep) ep n2 := by
    rw [hn2, ← endBytes_length ep w]
    exact pts_eq_fHeap _ _ _ (by unfold endBytes; split <;> simp [le64]) hHe
  obtain ⟨Herr', hErr'⟩ : ∃ h, h = fHeap f1 ea 4 := ⟨_, rfl⟩
  obtain ⟨He', hE'⟩ : ∃ h, h = fHeap f2 ep n2 := ⟨_, rfl⟩
  have uE : Upd ea 4 f1 Herr Herr' := by rw [hErrEq, hErr']; exact upd_fHeap _ _ _ _
  have uE4 := uE.union_right d4
  have uE3 := uE4.union_right d3
  have uTop1 := (uE3.union_left hS).union_left hR
  have hM1 := matches_fn hM uTop1.rew uTop1.inr uTop1.out
  have d4' : He.Disjoint Herr' := Rew.disjoint_right uE.rew d4
  have d3' := Rew.disjoint_right uE4.rew d3
  have d2' := Rew.disjoint uE3.rew d2
  have d1' := Rew.disjoint (uE3.union_left hS).rew d1
  have uP : Upd ep n2 f2 He He' := by rw [hEEq, hE']; exact upd_fHeap _ _ _ _
  have uP4 := uP.union_left Herr'
  have uP3 := uP4.union_right d3'
  have uTop2 := (uP3.union_left hS).union_left hR
  have hM2 := matches_fn hM1 uTop2.rew uTop2.inr uTop2.out
  have d4'' := Rew.disjoint uP.rew d4'
  have d3'' := Rew.disjoint_right uP4.rew d3'
  have d2'' := Rew.disjoint uP3.rew d2'
  have d1'' := Rew.disjoint (uP3.union_left hS).rew d1'
  -- frozen memory
  have hkeep : s0.mem.KeepsFrozen m2 := by
    rw [hm2, hm1]
    refine keepsFrozen_trans (keepsFrozen_wf f1 fun a ha => ?_) (keepsFrozen_wf f2 fun a ha => ?_)
    · obtain ⟨c, hc⟩ := (uTop1.inr a ha).2
      exact (hM.1 a _ hc).2.1
    · obtain ⟨c, hc⟩ := (uTop2.inr a ha).2
      exact (hM1.1 a _ hc).2.1
  -- the cells after the call
  have hErrPost : (Glibc.errnoAt ea (o.errno.getD e)).holds Herr' := by
    rw [Glibc.errnoAt, pointsTo32_eq, hErr', hf1]
    have hsub : Sub Herr ((((Heap.empty.union Hs).union (He.union Herr)).union hS).union hR) :=
      Sub.left _ (Sub.left _ (Sub.right d3 (Sub.right d4 (Sub.refl _))))
    exact fHeap_holds _ _ ea (by simp [le32]) (errFn_at s0.mem ea o.errno e fun i hi =>
      matches_read hM (Or.inl (hsub _ _ (pts_phys _ ea Herr hHerr i hi))))
  have hEPost : (Glibc.endCell ep ((o.endOfs.map fun k => p + BitVec.ofNat 64 k).getD w)).holds
      He' := by
    rw [endCell_eq, hE', hn2, ← endBytes_length ep w, hf2]
    have hsub : Sub He ((((Heap.empty.union Hs).union (He.union Herr')).union hS).union hR) :=
      Sub.left _ (Sub.left _ (Sub.right d3' (Sub.left _ (Sub.refl _))))
    have := fHeap_holds _ _ ep (by unfold endBytes; split <;> simp [le64])
      (endFn_at m1 p ep o.endOfs w fun i hi =>
        by rw [hm1]; exact matches_read hM1 (Or.inl (hsub _ _ (pts_phys _ ep He hHe i hi))))
    rwa [endBytes_length, ← endBytes_length ep w] at this
  have hv : (strtoulCore ea p ep o s0).readReg64 .x0 = o.value := rd_x0 s0 o.value
  refine ⟨by rw [hmem]; exact hkeep, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩,
    ⟨rfl, rd_ne s0 _ 19#5 (by decide), rd_ne s0 _ 20#5 (by decide), rd_ne s0 _ 21#5 (by decide),
      rd_ne s0 _ 22#5 (by decide), rd_ne s0 _ 23#5 (by decide), rd_ne s0 _ 24#5 (by decide),
      rd_ne s0 _ 25#5 (by decide), rd_ne s0 _ 26#5 (by decide), rd_ne s0 _ 27#5 (by decide),
      rd_ne s0 _ 28#5 (by decide), rd_ne s0 _ 29#5 (by decide), rfl⟩, ?_⟩⟩
  rw [hmem]
  subst ho hm2 hm1
  exact ⟨_, ⟨_, hR, d1'', rfl,
    ⟨_, hS, d2'', rfl,
      ⟨Heap.empty, _, empty_disjoint _, rfl, ⟨rfl, hv⟩,
        ⟨Heap.empty.union Hs, He'.union Herr', d3'', rfl, ⟨Heap.empty, Hs, d5, rfl, ⟨rfl, hz⟩, hHs⟩,
          ⟨He', Herr', d4'', rfl, hEPost, hErrPost⟩⟩⟩, ⟨mS, hSh⟩⟩, hRh⟩, hM2⟩

end AesGcmDebianAllNonvac.Gl
end

section
/-! # Non-vacuity of the Debian OpenSSL AES-GCM all-CPU contracts

`AesGcmDebianAll.exists_placement_hooks`: for every CPU `cpu`, the placement `pl0`
(`Placement.lean`), the hook table `hooks0 cpu` (`memcpy` ↦ `Copy.hookMemcpy`, `memset` ↦
`Fill.hookMemset`, `getauxval` ↦ `Gl.hookGetauxval (auxv0 cpu)`, `getenv` ↦ `Gl.hookZero`,
`strtoul` ↦ `Gl.hookStrtoul isSpace0 ea0`, everything else none), the answers `auxv0 cpu`
(`AT_HWCAP = 16` ↦ `cpu.hwcap`, `AT_HWCAP2 = 26` ↦ `cpu.hwcap2`, every other type `0`), the empty
environment, the locale with no white space and `errno` at `ea0 = 0` satisfy `EnvOk` and
`StartupHooks`. -/

namespace AesGcmDebianAllNonvac

open Arm64 Arm64.Obj AesGcmDebianAll

/-- `getauxval`'s answers reporting `cpu`: a value for every type. -/
def auxv0 (cpu : V2.Cpu) (t : BitVec 64) : Option (BitVec 64) :=
  some (if t = 16#64 then cpu.hwcap else if t = 26#64 then cpu.hwcap2 else 0#64)

/-- The locale's white space: none. -/
def isSpace0 (_ : BitVec 8) : Bool := false

/-- The address of `errno`. -/
def ea0 : BitVec 64 := 0#64

/-- The hook table. -/
def hooks0 (cpu : V2.Cpu) (name : String) : Option (State → State) :=
  if name = "memcpy" then some Copy.hookMemcpy
  else if name = "memset" then some Fill.hookMemset
  else if name = "getauxval" then some (Gl.hookGetauxval (auxv0 cpu))
  else if name = "getenv" then some Gl.hookZero
  else if name = "strtoul" then some (Gl.hookStrtoul isSpace0 ea0)
  else none

theorem hooksOk (cpu : V2.Cpu) : HooksOk (hooks0 cpu) :=
  ⟨⟨Copy.hookMemcpy, by simp [hooks0], Copy.hookMemcpy_ok_owned⟩,
    ⟨Copy.hookMemcpy, by simp [hooks0], Copy.hookMemcpy_ok_ro⟩,
    ⟨Fill.hookMemset, by simp [hooks0], Fill.hookMemset_ok⟩⟩

theorem startupHooks (cpu : V2.Cpu) :
    StartupHooks (auxv0 cpu) [] isSpace0 ea0 (hooks0 cpu) :=
  ⟨⟨Gl.hookGetauxval (auxv0 cpu), by simp [hooks0],
      Gl.hookGetauxval_ok _ _ fun _ => by simp [auxv0]⟩,
    ⟨Gl.hookZero, by simp [hooks0], Gl.hookZero_ok_getenv⟩,
    ⟨Gl.hookStrtoul isSpace0 ea0, by simp [hooks0], Gl.hookStrtoul_ok _ _⟩⟩

instance (a b : BitVec 64) (n : Nat) : Decidable (Link.InRange a b n) := by
  unfold Link.InRange; infer_instance

instance (b1 n1 b2 n2 : Nat) : Decidable (RangesDisjoint b1 n1 b2 n2) := by
  unfold RangesDisjoint; infer_instance

theorem externFns_inj : ∀ e₁ ∈ Link.PlacedLib.externFns opensslDebianAesGcmAllLib,
    ∀ e₂ ∈ Link.PlacedLib.externFns opensslDebianAesGcmAllLib, pl0.ρ e₁ = pl0.ρ e₂ → e₁ = e₂ := by
  decide +kernel

theorem linkOk (cpu : V2.Cpu) : Link.PlacedLib.LinkOk opensslDebianAesGcmAllLib pl0 (hooks0 cpu) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ h
    rw [externFns_inj e₁ h₁ e₂ h₂ h]
  · decide +kernel
  · decide +kernel
  · unfold Link.DataDisjoint; decide +kernel
  · decide +kernel

theorem envOk (cpu : V2.Cpu) : EnvOk pl0 (hooks0 cpu) :=
  ⟨placeable, gotRelaxed, hooksOk cpu, linkOk cpu⟩

end AesGcmDebianAllNonvac

namespace AesGcmDebianAll

open AesGcmDebianAllNonvac in
theorem exists_placement_hooks_dev (cpu : Arm64.V2.Cpu) :
    ∃ (pl : Arm64.Obj.Placement) (externs : String → Option (Arm64.State → Arm64.State))
      (aux : BitVec 64 → Option (BitVec 64)) (env : Glibc.Environ)
      (isSpace : BitVec 8 → Bool) (ea : BitVec 64),
      EnvOk pl externs ∧ StartupHooks aux env isSpace ea externs ∧
        aux 16#64 = some cpu.hwcap ∧ aux 26#64 = some cpu.hwcap2 ∧ Glibc.EnvironOk env :=
  ⟨pl0, hooks0 cpu, auxv0 cpu, [], isSpace0, ea0, envOk cpu, startupHooks cpu,
    by simp [auxv0], by simp [auxv0], fun _ h => by cases h⟩

end AesGcmDebianAll
end

open AesGcmDebianAll in
theorem solution (cpu : Arm64.V2.Cpu) :
    ∃ (pl : Arm64.Obj.Placement) (externs : String → Option (Arm64.State → Arm64.State))
      (aux : BitVec 64 → Option (BitVec 64)) (env : Glibc.Environ)
      (isSpace : BitVec 8 → Bool) (ea : BitVec 64),
      EnvOk pl externs ∧ StartupHooks aux env isSpace ea externs ∧
        aux 16#64 = some cpu.hwcap ∧ aux 26#64 = some cpu.hwcap2 ∧ Glibc.EnvironOk env :=
  AesGcmDebianAll.exists_placement_hooks_dev cpu
