-- Prove2me | solution 1 for ChachaPolyBoringssl.nonVacuous_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T15:45:36.764915+00:00
-- url     : https://prove2.me/submissions/538080dc-ada8-4437-98a7-742df4ba5bcf

import Definitions.hex_81.hex_20.Def_ChachaPolyBoringssl_AeadPlacedObj
import Definitions.hex_51.hex_35.Def_Musl_ExternHooks
import Definitions.hex_4b.hex_28.Def_Musl_StringContracts
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.IntervalCases

section
/-! A concrete placement of `ChachaPolyBoringssl.bsslAeadLib`: text at `0x100000` (28888 bytes),
data object `i` at `0x110000 + i * 0x1000`, external function `i` at `0x130000 + i * 0x100`, no
relaxation, the two weak references left undefined. Kernel-checked proof that it is `Placeable`. -/

namespace ChachaPoly2Nonvac.Pl

open Arm64 Arm64.Obj ChachaPolyBoringssl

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
  ("_ZL22aead_chacha20_poly1305 [crypto_cipher_e_chacha20poly1305_cc]", 1114112),
  ("_ZL23aead_xchacha20_poly1305 [crypto_cipher_e_chacha20poly1305_cc]", 1118208),
  ("crypto_cipher_e_chacha20poly1305_cc:.rodata.str1.1+0x0", 1122304),
  ("_ZZL12calc_tag_prePA512_hPKhS2_N4bssl4SpanIK14crypto_ivec_stLm18446744073709551615EEEE7padding [crypto_cipher_e_chacha20poly1305_cc]", 1126400),
  ("_ZZL13calc_tag_postPA512_hPhmmE7padding [crypto_cipher_e_chacha20poly1305_cc]", 1130496),
  ("crypto_fipsmodule_bcm_cc:.rodata.str1.1+0x14f", 1134592),
  ("crypto_fipsmodule_bcm_cc:.rodata.str1.1+0x736", 1138688),
  ("crypto_mem_cc:.rodata.str1.1+0x0", 1142784),
  ("_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]", 1146880),
  ("_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]", 1150976),
  ("_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]", 1155072),
  ("_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]", 1159168),
  ("_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]", 1163264),
  ("gen_crypto_chacha20_poly1305_armv8_linux_S:.rodata", 1167360),
  ("gen_crypto_chacha_armv8_linux_S:.rodata", 1171456),
  ("OPENSSL_memory_alloc", 1245184),
  ("OPENSSL_memory_free", 1245440),
  ("__errno_location", 1245696),
  ("abort", 1245952),
  ("calloc", 1246208),
  ("free", 1246464),
  ("malloc", 1246720),
  ("memmove", 1246976),
  ("memset", 1247232),
  ("pthread_getspecific", 1247488),
  ("pthread_key_create", 1247744),
  ("pthread_mutex_lock", 1248000),
  ("pthread_mutex_unlock", 1248256),
  ("pthread_once", 1248512),
  ("pthread_setspecific", 1248768)]

def pl0 : Placement where
  base := 0x100000#64
  ρ := fun s => BitVec.ofNat 64 ((lookup s rhoTable).getD 0)
  undefWeak := fun s => s = "OPENSSL_memory_alloc" || s = "OPENSSL_memory_free"

set_option maxRecDepth 100000

/-! ## Range conditions that hold whether or not a pair is relaxed -/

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

theorem code_len : bsslAeadText.code.length = 28888 := by decide +kernel

theorem text_relocs_strong : ∀ r ∈ bsslAeadText.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ 28888 ∧
    Strong r.kind (pl0.base + BitVec.ofNat 64 r.off)
      (bsslAeadText.relocTarget pl0 r.off r) := by
  decide +kernel

theorem text_relocs_ok : ∀ r ∈ bsslAeadLib.text.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ bsslAeadLib.text.code.length ∧
    bsslAeadLib.text.relocInRange pl0 r.kind r.off
      (pl0.base + BitVec.ofNat 64 r.off)
      (bsslAeadLib.text.relocTarget pl0 r.off r) := by
  intro r hr
  obtain ⟨h1, h2, h3⟩ := text_relocs_strong r hr
  refine ⟨h1, ?_, relocInRange_of_strong _ _ _ _ _ _ h3⟩
  show r.off + 4 ≤ bsslAeadText.code.length
  rw [code_len]; exact h2

theorem symbols_ok' : ∀ s ∈ bsslAeadText.symbols, s.2 % 4 = 0 ∧ s.2 ≤ 28888 := by
  decide +kernel

theorem externs_ok' : ∀ e ∈ bsslAeadText.externs,
    lookup e bsslAeadText.symbols = none ∧ 28888 ≤ (pl0.ρ e - pl0.base).toNat := by
  decide +kernel

theorem text_placeable : bsslAeadLib.text.Placeable pl0 where
  align_pos := by decide +kernel
  base_aligned := by decide +kernel
  no_wrap := by decide +kernel
  len_aligned := by decide +kernel
  relocs_nodup := by decide +kernel
  relocs_ok := text_relocs_ok
  relaxed_ok := by
    intro off r h
    exfalso
    simp [CodeBlock.relaxedAt, pl0] at h
  symbols_ok := by
    intro s hs
    show s.2 % 4 = 0 ∧ s.2 ≤ bsslAeadText.code.length
    rw [code_len]; exact symbols_ok' s hs
  externs_ok := by
    intro e he
    show lookup e bsslAeadText.symbols = none ∧
      bsslAeadText.code.length ≤ (pl0.ρ e - pl0.base).toNat
    rw [code_len]; exact externs_ok' e he

theorem placeable : bsslAeadLib.Placeable pl0 where
  text := text_placeable
  data_nodup := by decide +kernel
  data_ok := by decide +kernel
  data_relocs_ok := by decide +kernel

end ChachaPoly2Nonvac.Pl
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemsetSpec`: a hook that writes `x2` copies of
the low byte of `x1` at `x0` and returns to `x30` meets the contract. Copied from the
Poly1305 (Debian libsodium) non-vacuity proof, `poly1305-debian-ct-readings/proofs/Memset.lean`,
under a new namespace. Self-contained against the published bundles. -/

open Arm64

namespace ChachaPoly2Nonvac.Fill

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

end ChachaPoly2Nonvac.Fill
end

section
/-! Shared lemmas for the `memcpy` and `CRYPTO_memcmp` hooks: writing bytes given by a function of
the address (`writeFn`), the heaps `fHeap` it produces, reading a byte string out of `↦ₛ`/`↦ᵣ`. -/

open Arm64

namespace ChachaPoly2Nonvac.Hk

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


/-! ## Heap algebra and word writes (from the AES-GCM all-CPU non-vacuity proof's Glibc.lean) -/
/-! ## Heap algebra -/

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

end ChachaPoly2Nonvac.Hk
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`: a hook that
copies the `x2` bytes at `x1` to `x0` and returns to `x30`, leaving `x0`, meets both contracts. -/

open Arm64

namespace ChachaPoly2Nonvac.Copy

open ChachaPoly2Nonvac.Hk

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

end ChachaPoly2Nonvac.Copy
end

section
/-! `Copy.hookMemcpy`, which writes at each `x` of `[x0, x0 + x2)` the byte that was at `x - x0 + x1`
on entry (a copy from a snapshot of memory), also meets `cryptoMemmoveSpec`: a move within one
buffer, the source and destination ranges allowed to overlap. -/

open Arm64

namespace ChachaPoly2Nonvac.Copy

open ChachaPoly2Nonvac.Hk

theorem moveBytes_length (buf : List (BitVec 8)) (dst src len : Nat) (hd : dst + len ≤ buf.length)
    (hs : src + len ≤ buf.length) : (VerifiedLibraries.Musl.moveBytes buf dst src len).length = buf.length := by
  simp [VerifiedLibraries.Musl.moveBytes]; omega

theorem moveBytes_getElem (buf : List (BitVec 8)) (dst src len : Nat) (hd : dst + len ≤ buf.length)
    (hs : src + len ≤ buf.length) (i : Nat) (hi : i < buf.length) :
    (VerifiedLibraries.Musl.moveBytes buf dst src len)[i]'(by rw [moveBytes_length buf dst src len hd hs]; exact hi) =
      if h : dst ≤ i ∧ i < dst + len then buf[src + (i - dst)]'(by omega) else buf[i] := by
  unfold VerifiedLibraries.Musl.moveBytes
  by_cases h1 : i < dst
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    rw [dif_neg (by omega)]; simp
  · by_cases h2 : i < dst + len
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      rw [dif_pos ⟨by omega, h2⟩]
      simp only [List.getElem_take, List.getElem_drop, List.length_take]
      congr 1; omega
    · rw [List.getElem_append_right (by simp; omega)]
      rw [dif_neg (by omega)]
      simp only [List.getElem_drop, List.length_append, List.length_take, List.length_drop]
      congr 1; omega

theorem hookMemcpy_ok_move : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemmoveSpec := by
  rintro ⟨base, buf, dst, src, len⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0, hx1, hx2, hdl, hsl, hbw, hbl⟩,
    ⟨hB, hS, d2, rfl, hBh, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hlen : len < 2 ^ 64 := by omega
  have hBeq : hB = fHeap (byteFn buf base) base buf.length := pts_eq_fHeap buf base hB (by omega) hBh
  obtain ⟨D, hD⟩ : ∃ D, D = base + BitVec.ofNat 64 dst := ⟨_, rfl⟩
  obtain ⟨Sr, hSr⟩ : ∃ S, S = base + BitVec.ofNat 64 src := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : BitVec 64 → BitVec 8, f = fun x => s0.mem.read8 (x - D + Sr) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : BitVec 64 → BitVec 8,
      g = fun x => if InRegion D len x then f x else byteFn buf base x := ⟨_, rfl⟩
  -- the destination range lies in the buffer
  have hsub : ∀ x, InRegion D len x → InRegion base buf.length x := by
    intro x hx
    unfold InRegion at *
    subst hD
    have hlt := BitVec.isLt (x - (base + BitVec.ofNat 64 dst))
    have e : x - base = (x - (base + BitVec.ofNat 64 dst)) + BitVec.ofNat 64 dst := by bv_omega
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := dst) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- index form of the destination range
  have hin_iff : ∀ i, i < buf.length →
      (InRegion D len (base + BitVec.ofNat 64 i) ↔ dst ≤ i ∧ i < dst + len) := by
    intro i hi
    unfold InRegion
    subst hD
    have e : base + BitVec.ofNat 64 i - (base + BitVec.ofNat 64 dst) =
        BitVec.ofNat 64 i - BitVec.ofNat 64 dst := by bv_omega
    rw [e]
    by_cases h : dst ≤ i
    · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
      simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := dst) (by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have u0 : Upd D len f hB (fHeap g base buf.length) := by
    rw [hBeq]
    refine ⟨⟨fun a => ?_, rfl, rfl, rfl⟩, fun a ha => ?_, fun a ha => ?_⟩
    · by_cases ha : InRegion base buf.length a
      · exact Or.inr ⟨byteFn buf base a, g a, by simp [fHeap, ha], by simp [fHeap, ha]⟩
      · left; simp [fHeap, ha]
    · exact ⟨by simp [fHeap, hsub a ha, hg, ha], byteFn buf base a, by simp [fHeap, hsub a ha]⟩
    · simp [fHeap, hg, ha]
  have uTop := (u0.union_left hS).union_left hR
  have hM2 := matches_fn hM uTop.rew uTop.inr uTop.out
  have d2' := Rew.disjoint u0.rew d2
  have d1' := Rew.disjoint (u0.union_left hS).rew d1
  have hmem : (hookMemcpy s0).mem = writeFn f s0.mem D len := by
    show writeFn (fun x => s0.mem.read8 (x - s0.readReg64 .x0 + s0.readReg64 .x1)) s0.mem
      (s0.readReg64 .x0) (s0.readReg64 .x2).toNat = _
    rw [hx0, hx1, hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen, hf, hD, hSr]
  have hkeep : s0.mem.KeepsFrozen (writeFn f s0.mem D len) :=
    keepsFrozen_wf f fun a ha => by
      obtain ⟨c, hc⟩ := (uTop.inr a ha).2
      exact (hM.1 a _ hc).2.1
  -- the buffer after the move
  have hread : ∀ (j : Nat) (hj : j < buf.length), s0.mem.read8 (base + BitVec.ofNat 64 j) = buf[j] := by
    intro j hj
    have hs : Sub hB (((hB.union hS)).union hR) := Sub.left _ (Sub.left _ (Sub.refl _))
    exact matches_read hM (Or.inl (hs _ _ (pts_phys buf base hB hBh j hj)))
  have hml := moveBytes_length buf dst src len hdl hsl
  have hpost : (base ↦ₛ VerifiedLibraries.Musl.moveBytes buf dst src len).holds
      (fHeap g base buf.length) := by
    rw [← hml]
    refine fHeap_holds g _ base (by omega) fun i hi => ?_
    rw [hml] at hi
    rw [moveBytes_getElem buf dst src len hdl hsl i hi]
    by_cases hr : dst ≤ i ∧ i < dst + len
    · rw [dif_pos hr, hg]
      simp only
      rw [if_pos ((hin_iff i hi).2 hr), hf]
      simp only
      have e : base + BitVec.ofNat 64 i - D + Sr = base + BitVec.ofNat 64 (src + (i - dst)) := by
        subst hD hSr
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [e]; exact hread _ (by omega)
    · rw [dif_neg hr, hg]
      simp only
      rw [if_neg (fun h => hr ((hin_iff i hi).1 h))]
      exact byteFn_at buf base hi (by omega)
  have hv : (hookMemcpy s0).readReg64 .x0 = base + BitVec.ofNat 64 dst := by
    show s0.readReg64 .x0 = _
    exact hx0
  refine ⟨by rw [hmem]; exact hkeep, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  rw [hmem]
  exact ⟨_, ⟨_, hR, d1', rfl,
    ⟨_, hS, d2', rfl,
      ⟨Heap.empty, _, empty_disjoint _, (empty_union _).symm, ⟨rfl, hv⟩, hpost⟩,
      ⟨mS, hSh⟩⟩, hRh⟩, hM2⟩

end ChachaPoly2Nonvac.Copy
end

section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_phys {h : Heap}
    (ha : h.auth = fun _ _ => none := by rfl)
    (hf : h.frag = fun _ _ => none := by rfl) :
    h.GhostValid :=
  ⟨0, fun γ _ k => ⟨congrFun (congrFun ha γ) k, congrFun (congrFun hf γ) k⟩⟩

theorem GhostValid.union {h₁ h₂ : Heap}
    (hv1 : h₁.GhostValid) (hv2 : h₂.GhostValid) :
    (h₁.union h₂).GhostValid := by
  rcases hv1 with ⟨b1, hb1⟩
  rcases hv2 with ⟨b2, hb2⟩
  refine ⟨max b1 b2, fun γ hγ k => ?_⟩
  have ⟨ha1, hf1⟩ := hb1 γ (Nat.le_trans (Nat.le_max_left b1 b2) hγ) k
  have ⟨ha2, hf2⟩ := hb2 γ (Nat.le_trans (Nat.le_max_right b1 b2) hγ) k
  dsimp [Heap.union]
  rw [ha1, ha2, hf1, hf2]
  exact ⟨rfl, rfl⟩

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem GhostValid.of_union_right {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₂.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h1 : h₁.auth γ k with
    | none => rw [h1] at hau; exact hau
    | some _ => rw [h1] at hau; contradiction
  · cases h1 : h₁.frag γ k with
    | none => rw [h1] at hfu; exact hfu
    | some _ => rw [h1] at hfu; contradiction

theorem Matches.of_phys {h : Heap} {m : Memory}
    (ha : h.auth = fun _ _ => none := by rfl)
    (hf : h.frag = fun _ _ => none := by rfl)
    (hp : ∀ a c, h.phys a = some c →
      match c with
      | .rw b => m.read8 a = b ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false
      | .ro b => m.read8 a = b ∧ (m.perm a).r = true ∧ m.isLazyFree a = false
      | .protNone b => m.read8 a = b ∧ m.perm a = some Perm.protNone ∧ m.isLazyFree a = false
      | .lazy => m.perm a = some Perm.rw
      | .protNoneLazy => m.perm a = some Perm.protNone)
    (hm : h.mapped = fun _ => false := by rfl) :
    h.Matches m :=
  ⟨hp, GhostValid.of_phys ha hf, fun a hmap => by rw [congrFun hm a] at hmap; contradiction⟩

theorem Matches.union {h₁ h₂ : Heap} {m : Memory}
    (hm1 : h₁.Matches m) (hm2 : h₂.Matches m) :
    (h₁.union h₂).Matches m := by
  refine ⟨fun a c h => ?_, GhostValid.union hm1.2.1 hm2.2.1, fun a h => ?_⟩
  · dsimp [Heap.union] at h
    cases h1 : h₁.phys a with
    | none =>
      rw [h1] at h
      exact hm2.1 a c h
    | some c' =>
      rw [h1] at h; cases h
      exact hm1.1 a c h1
  · dsimp [Heap.union] at h
    cases h1 : h₁.mapped a with
    | false =>
      rw [h1, Bool.false_or] at h
      exact hm2.2.2 a h
    | true =>
      exact hm1.2.2 a h1

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

theorem Matches.of_union_right {h₁ h₂ : Heap} {m : Memory}
    (hd : h₁.Disjoint h₂) (hm : (h₁.union h₂).Matches m) :
    h₂.Matches m := by
  refine ⟨fun a c h2 => ?_, GhostValid.of_union_right hm.2.1,
    fun a h2 => hm.2.2 a (by dsimp [Heap.union]; rw [h2, Bool.or_true])⟩
  apply hm.1 a c
  rw [union_comm_of_disjoint hd]
  dsimp [Heap.union]; rw [h2]

end Heap

/-- Dropping the middle frame `F` in `m ⊨ P ∗ (F ∗ R)` under sub-heap satisfaction. -/
theorem Satisfies.drop_mid {P F R : SepProp} {m : Memory}
    (h : m ⊨ P ∗ (F ∗ R)) : m ⊨ P ∗ R := by
  obtain ⟨_, hh, hm⟩ := SepProp.satisfies_iff.mp h
  obtain ⟨h₁, _, hd1, rfl, hp, h23⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨_, h₃, hd2, rfl, _, hr⟩ := SepProp.holds_sepConj_iff.mp h23
  rcases (Heap.disjoint_union_right hd2).mp hd1 with ⟨_, hd13⟩
  have hm23 := Heap.Matches.of_union_right hd1 hm
  exact SepProp.satisfies_iff.mpr ⟨h₁.union h₃,
    SepProp.holds_sepConj_iff.mpr ⟨h₁, h₃, hd13, rfl, hp, hr⟩,
    Heap.Matches.union (Heap.Matches.of_union_left hm) (Heap.Matches.of_union_right hd2 hm23)⟩

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Entails.trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  SepProp.entails_iff.mpr fun h hp => SepProp.entails_iff.mp h2 h (SepProp.entails_iff.mp h1 h hp)

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

theorem pointsTo64_eq_bytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) := by
  simp only [pointsTo64, unpack64, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7]

end Arm64
end

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem concat8_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

theorem sat64_byte {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo64_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  rwa [unpack64_getElem v i hi] at this

theorem sat64_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat64_byte hs i hi).2.1)⟩
  · have h0 := (sat64_byte hs 0 (by omega)).1
    have h1 := (sat64_byte hs 1 (by omega)).1
    have h2 := (sat64_byte hs 2 (by omega)).1
    have h3 := (sat64_byte hs 3 (by omega)).1
    have h4 := (sat64_byte hs 4 (by omega)).1
    have h5 := (sat64_byte hs 5 (by omega)).1
    have h6 := (sat64_byte hs 6 (by omega)).1
    have h7 := (sat64_byte hs 7 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [Memory.read64]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact concat8_extract v
  · have := sat64_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

theorem sat64_write {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (w : BitVec 64) : m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  rw [pointsTo64_eq_bytes] at hs ⊢
  have e : ∀ i : Nat, a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 i := fun _ => rfl
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp) (w.extractLsb' 56 8)
  clear e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  convert s7 using 3
  simp [unpack64]

end Arm64
end

section
/-! # Hooks that return, or end the process out of memory

`ret v M s` returns from a hook to `x30` with `x0 := v` and memory `M`; `oom s` ends the process for
lack of memory. Lemmas turning a frame-level fact `m ⊨ pre ∗ F → M ⊨ post ∗ F` into the outcome a
`cExtern` contract asks for, and the 32- and 64-bit cell reads and writes the hooks use. -/

set_option autoImplicit false

open Arm64 ProofLib VerifiedLibraries.Musl

namespace ChachaPoly2Nonvac.Gen

/-- Return to `x30` with `x0 := v` and memory `M`. -/
def ret (v : BitVec 64) (M : Memory) (s : State) : State :=
  ((s.writeReg64 .x0 v).setMem M).setPC (s.readReg64 .lr)

/-- End the process for lack of memory, nothing else changed. -/
def oom (s : State) : State := { s with status := .OutOfMemory }

theorem ret_x0 (v : BitVec 64) (M : Memory) (s : State) : (ret v M s).readReg64 .x0 = v :=
  Hk.rd_x0 s v

theorem ret_w0 (M : Memory) (s : State) : (ret 0#64 M s).readReg32 .x0 = 0#32 := by
  show ((ret 0#64 M s).readReg64 .x0).truncate 32 = 0#32
  rw [ret_x0]; rfl

theorem keeps_refl (m : Memory) : m.KeepsFrozen m := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem ret_outcome {α : Type} {spec : Spec α} {x : α} {R : SepProp} {s0 : State} {v : BitVec 64}
    {M : Memory} (hrun : s0.status = .Running) (hk : s0.mem.KeepsFrozen M)
    (hp : M ⊨ spec.post x s0 (ret v M s0) ∗ R) :
    s0.mem.KeepsFrozen (ret v M s0).mem ∧ (ret v M s0).symtab = s0.symtab ∧
      SubroutineOutcome spec x R s0 (ret v M s0) :=
  ⟨hk, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩,
    ⟨rfl, Hk.rd_ne s0 _ 19#5 (by decide), Hk.rd_ne s0 _ 20#5 (by decide),
      Hk.rd_ne s0 _ 21#5 (by decide), Hk.rd_ne s0 _ 22#5 (by decide),
      Hk.rd_ne s0 _ 23#5 (by decide), Hk.rd_ne s0 _ 24#5 (by decide),
      Hk.rd_ne s0 _ 25#5 (by decide), Hk.rd_ne s0 _ 26#5 (by decide),
      Hk.rd_ne s0 _ 27#5 (by decide), Hk.rd_ne s0 _ 28#5 (by decide),
      Hk.rd_ne s0 _ 29#5 (by decide), rfl⟩, hp⟩⟩

theorem true_frame {m : Memory} {P R : SepProp} (h : m ⊨ P ∗ R) : m ⊨ (⌜True⌝ : SepProp) ∗ R := by
  obtain ⟨_, hh, hm⟩ := SepProp.satisfies_iff.mp h
  obtain ⟨_, h₂, hd, rfl, _, hr⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.satisfies_iff.mpr ⟨h₂, pure_sepConj_holds.mpr ⟨trivial, hr⟩,
    Heap.Matches.of_union_right hd hm⟩

theorem oom_outcome {α : Type} {spec : Spec α} {x : α} {R : SepProp} {s0 : State}
    (ho : spec.onOom x s0 (oom s0) = ⌜True⌝) (hpre : s0.mem ⊨ spec.pre x s0 ∗ R) :
    s0.mem.KeepsFrozen (oom s0).mem ∧ (oom s0).symtab = s0.symtab ∧
      SubroutineOutcome spec x R s0 (oom s0) :=
  ⟨keeps_refl _, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, by rw [ho]; exact true_frame hpre⟩))⟩

/-- The precondition of a `cExtern` contract, with the stack moved into the frame. -/
theorem cExtern_pre {α : Type} {regs : α → State → Prop} {pre : α → SepProp}
    {post : α → State → SepProp} {x : α} {R : SepProp} {s0 : State}
    (h : s0.mem ⊨ (cExtern regs pre post).pre x s0 ∗ R) :
    regs x s0 ∧ s0.mem ⊨ pre x ∗ (stackAt s0.sp externStack ∗ R) := by
  have h' : s0.mem ⊨ ⌜regs x s0⌝ ∗ (pre x ∗ (stackAt s0.sp externStack ∗ R)) := by
    have e : ((⌜regs x s0⌝ ∗ pre x ∗ stackAt s0.sp externStack) ∗ R) =
        (⌜regs x s0⌝ ∗ (pre x ∗ (stackAt s0.sp externStack ∗ R))) := by
      rw [sepConj_assoc, sepConj_assoc]
    exact e ▸ h
  exact sat_pure_sep.mp h'

theorem cExtern_post {α : Type} {regs : α → State → Prop} {pre : α → SepProp}
    {post : α → State → SepProp} {x : α} {R : SepProp} {s0 sf : State} {M : Memory}
    (h : M ⊨ post x sf ∗ (stackAt s0.sp externStack ∗ R)) :
    M ⊨ (cExtern regs pre post).post x s0 sf ∗ R := by
  show M ⊨ (post x sf ∗ stackAt s0.sp externStack) ∗ R
  rw [sepConj_assoc]; exact h

/-- A hook returning `ret v M s0` meets a `cExtern` contract when, for every frame, the
precondition's memory becomes the postcondition's. -/
theorem cExtern_ret {α : Type} {regs : α → State → Prop} {pre : α → SepProp}
    {post : α → State → SepProp} {x : α} {R : SepProp} {s0 : State} (v : BitVec 64) (M : Memory)
    (hrun : s0.status = .Running) (hpre : s0.mem ⊨ (cExtern regs pre post).pre x s0 ∗ R)
    (hw : ∀ F : SepProp, regs x s0 → s0.mem ⊨ pre x ∗ F →
      s0.mem.KeepsFrozen M ∧ M ⊨ post x (ret v M s0) ∗ F) :
    s0.mem.KeepsFrozen (ret v M s0).mem ∧ (ret v M s0).symtab = s0.symtab ∧
      SubroutineOutcome (cExtern regs pre post) x R s0 (ret v M s0) := by
  obtain ⟨hr, hs⟩ := cExtern_pre hpre
  obtain ⟨hk, hp⟩ := hw _ hr hs
  exact ret_outcome hrun hk (cExtern_post hp)

/-- The reliable form of a `cExtern` contract (`⌜φ⌝ ∗` its postcondition) is a `cExtern` contract. -/
theorem noFail_eq {α : Type} (regs : α → State → Prop) (pre : α → SepProp)
    (post : α → State → SepProp) (φ : α → State → Prop) :
    ({ cExtern regs pre post with
        post := fun g s0 sf => ⌜φ g sf⌝ ∗ (cExtern regs pre post).post g s0 sf } : Spec α) =
      cExtern regs pre (fun g sf => ⌜φ g sf⌝ ∗ post g sf) := by
  unfold cExtern
  dsimp only
  congr 1
  funext g s0 sf
  rw [sepConj_assoc]

/-- A hook meeting the reliable form of a contract meets the contract. -/
theorem hookOk_weaken {α : Type} {f : State → State} {S : Spec α}
    (φ : α → State → State → Prop)
    (h : HookOk f { S with post := fun g s0 sf => ⌜φ g s0 sf⌝ ∗ S.post g s0 sf }) : HookOk f S := by
  intro x R s0 hr hp ha
  obtain ⟨k, st, out⟩ := h x R s0 hr hp ha
  refine ⟨k, st, ?_⟩
  rcases out with ⟨r, c, p⟩ | o
  · left
    refine ⟨r, c, ?_⟩
    rw [sepConj_assoc] at p
    exact (sat_pure_sep.mp p).2
  · right; exact o

/-! ## Keeping frozen memory -/

theorem keeps_trans {m m1 m2 : Memory} (k1 : m.KeepsFrozen m1) (k2 : m1.KeepsFrozen m2) :
    m.KeepsFrozen m2 := Hk.keepsFrozen_trans k1 k2

theorem keeps_write8 {m : Memory} {x : BitVec 64} (v : BitVec 8) (hp : m.perm x = some Perm.rw) :
    m.KeepsFrozen (m.write8 x v) := by
  intro a hfr
  have hne : a ≠ x := by
    rintro rfl
    simp [Memory.Frozen, hp, Perm.rw, Perm.frozen] at hfr
  exact ⟨Memory.read8_write8_ne' m v hne, Memory.perm_write8' m x a v,
    Memory.isLazyFree_write8_ne' m v hne, Memory.isAnon_write8' m x a v⟩

theorem keeps_w8 {m m' : Memory} {x : BitVec 64} {v : BitVec 8} (hp : m.perm x = some Perm.rw)
    (k : (m.write8 x v).KeepsFrozen m') : m.KeepsFrozen m' :=
  keeps_trans (keeps_write8 v hp) k

/-! ## 32-bit cells -/

/-- Unpack a 32-bit word into its 4 little-endian bytes. -/
def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

theorem pointsTo32_eq_bytes (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) = (a ↦ₛ unpack32 v) := by
  simp only [pointsTo32, unpack32, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  rw [h2, h3]

theorem concat4_extract (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem sat32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} {F : SepProp}
    (hs : m ⊨ (a ↦₃₂ v) ∗ F) : m.read32 a = v := by
  rw [pointsTo32_eq_bytes] at hs
  have h0 := (sat_bytes_read hs 0 (by simp [unpack32])).1
  have h1 := (sat_bytes_read hs 1 (by simp [unpack32])).1
  have h2 := (sat_bytes_read hs 2 (by simp [unpack32])).1
  have h3 := (sat_bytes_read hs 3 (by simp [unpack32])).1
  simp only [unpack32] at h0 h1 h2 h3
  simp only [Memory.read32]
  rw [h0, h1, h2, h3]
  exact concat4_extract v

/-- Four owned bytes written with a 32-bit word. -/
theorem sat_write32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = 4) (w : BitVec 32) :
    m.KeepsFrozen (m.write32 a w) ∧ m.write32 a w ⊨ (a ↦₃₂ w) ∗ F := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ : ∃ b0 b1 b2 b3, bs = [b0, b1, b2, b3] := by
    match bs, hl with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  have p0 := (sat_bytes_read hs 0 (by simp)).2.1
  have p1 := (sat_bytes_read hs 1 (by simp)).2.1
  have p2 := (sat_bytes_read hs 2 (by simp)).2.1
  have p3 := (sat_bytes_read hs 3 (by simp)).2.1
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s3 p0 p1 p2 p3
  constructor
  · simp only [Memory.write32, BitVec.add_zero]
    refine keeps_w8 p0 (keeps_w8 ?_ (keeps_w8 ?_ (keeps_w8 ?_ (keeps_refl _))))
    · rw [Memory.perm_write8']; exact p1
    · rw [Memory.perm_write8', Memory.perm_write8']; exact p2
    · rw [Memory.perm_write8', Memory.perm_write8', Memory.perm_write8']; exact p3
  · rw [pointsTo32_eq_bytes]
    simp only [Memory.write32, BitVec.add_zero]
    convert s3 using 3
    simp [unpack32]

theorem sat_write32' {m : Memory} {a : BitVec 64} {v w : BitVec 32} {F : SepProp}
    (hs : m ⊨ (a ↦₃₂ v) ∗ F) :
    m.KeepsFrozen (m.write32 a w) ∧ m.write32 a w ⊨ (a ↦₃₂ w) ∗ F := by
  rw [pointsTo32_eq_bytes] at hs
  exact sat_write32 hs (by simp [unpack32]) w

theorem sat_region_write32 {m : Memory} {a : BitVec 64} {F : SepProp}
    (hs : m ⊨ memRegion a 4 ∗ F) (w : BitVec 32) :
    m.KeepsFrozen (m.write32 a w) ∧ m.write32 a w ⊨ (a ↦₃₂ w) ∗ F := by
  have h1 := sat_sep_mono hs (memRegion_entails_bytes a 4 (by decide))
  rw [sepExists_sepConj] at h1
  obtain ⟨bs, h2⟩ := sat_sepExists.mp h1
  rw [sepConj_assoc] at h2
  obtain ⟨hl, h3⟩ := sat_pure_sep.mp h2
  exact sat_write32 h3 hl w

theorem sat_write64 {m : Memory} {a v : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ v) ∗ F) (w : BitVec 64) :
    m.KeepsFrozen (m.write64 a w) ∧ m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  refine ⟨?_, sat64_write hs w⟩
  have p := fun i (hi : i < 8) => (sat64_byte hs i hi).2.1
  have p0 := p 0 (by omega); have p1 := p 1 (by omega); have p2 := p 2 (by omega)
  have p3 := p 3 (by omega); have p4 := p 4 (by omega); have p5 := p 5 (by omega)
  have p6 := p 6 (by omega); have p7 := p 7 (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at p0 p1 p2 p3 p4 p5 p6 p7
  simp only [Memory.write64, BitVec.add_zero]
  refine keeps_w8 p0 (keeps_w8 ?_ (keeps_w8 ?_ (keeps_w8 ?_ (keeps_w8 ?_ (keeps_w8 ?_
    (keeps_w8 ?_ (keeps_w8 ?_ (keeps_refl _)))))))) <;>
    simp only [Memory.perm_write8'] <;> assumption

/-- Introduce a separating existential in the first conjunct. -/
theorem sat_ex_intro {α : Sort _} {m : Memory} {P : α → SepProp} {F : SepProp} (x : α)
    (h : m ⊨ P x ∗ F) : m ⊨ (∃∗ y, P y) ∗ F := by
  rw [sepExists_sepConj]; exact sat_sepExists.mpr ⟨x, h⟩

/-- Introduce a pure fact in the first conjunct. -/
theorem sat_pure_intro {m : Memory} {φ : Prop} {P F : SepProp} (hφ : φ) (h : m ⊨ P ∗ F) :
    m ⊨ (⌜φ⌝ ∗ P) ∗ F := by
  rw [sepConj_assoc]; exact sat_pure_sep.mpr ⟨hφ, h⟩

end ChachaPoly2Nonvac.Gen
end

section
/-! # A one-shot allocator and hooks meeting the `malloc`/`calloc`/`free`/`__errno_location` contracts

`A0`: the pool is a flag byte at `flagA` and, while the flag is 0, the 65,536 zero bytes at `poolA`;
a live block's token is the fact that it does not wrap. `malloc(n)` / `calloc(m, k)` with the flag 0
and a size of at most 65,536 bytes set the flag to 1 and return `poolA` (whose bytes are zero);
otherwise they end the process for lack of memory, which the contracts allow (`allowOom`). `free`
returns, dropping the block. `__errno_location` returns `eaA`. -/

set_option autoImplicit false

open Arm64 ProofLib VerifiedLibraries.Musl

namespace ChachaPoly2Nonvac.Al

open ChachaPoly2Nonvac.Gen

def flagA : BitVec 64 := 0x210000#64
def poolA : BitVec 64 := 0x220000#64
def poolN : Nat := 65536
def eaA : BitVec 64 := 0x240000#64

/-- The allocator's state: the flag byte, and the pool's bytes while the flag is 0. -/
def poolP : SepProp :=
  ∃∗ b : BitVec 8, (flagA ↦ₛ [b]) ∗ (if b = 0#8 then poolA ↦ₛ List.replicate poolN 0#8 else emp)

def A0 : Arm64.Allocator where
  pool := poolP
  live p n := ⌜p.toNat + n ≤ 2 ^ 64⌝
  noWrap _ _ := SepProp.pure_dup _

/-! ## Bytes below `2^48` -/

theorem sat_within {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {φ : Prop} {F : SepProp}
    (hφ : φ) (hr : a.toNat + bs.length ≤ 2 ^ 48) (hs : m ⊨ (a ↦ₛ bs) ∗ F) :
    m ⊨ UserSpace.within (⌜φ⌝ ∗ (a ↦ₛ bs)) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨-, -, hmap, hp⟩ := bytes_shape h1h
  refine SepProp.satisfies_iff.mpr ⟨h1.union h2, SepProp.holds_sepConj_iff.mpr
    ⟨h1, h2, hd, rfl, ⟨pure_sepConj_holds.mpr ⟨hφ, h1h⟩, fun y hy => ?_⟩, h2h⟩, hm⟩
  rcases hy with hy | hy
  · have hin : (y - a).toNat < bs.length := by
      by_contra hc
      rw [hp y (by omega)] at hy; cases hy
    unfold UserSpace.Addr
    have e : y = a + (y - a) := by bv_omega
    rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hmap] at hy; cases hy

/-! ## The allocation step -/

theorem pool_alloc {m : Memory} {X F : SepProp} (n : Nat) (hn : n ≤ poolN)
    (hs : m ⊨ (A0.pool ∗ X) ∗ F) (hflag : m.read8 flagA = 0#8) :
    m.KeepsFrozen (m.write8 flagA 1#8) ∧
      m.write8 flagA 1#8 ⊨ (A0.pool ∗ (Libc.blockWith A0 poolA (List.replicate n 0#8) ∗ X)) ∗ F := by
  have h1 : m ⊨ (∃∗ b : BitVec 8, (flagA ↦ₛ [b]) ∗
      ((if b = 0#8 then poolA ↦ₛ List.replicate poolN 0#8 else emp) ∗ (X ∗ F))) := by
    have e : ((A0.pool ∗ X) ∗ F) = (∃∗ b : BitVec 8, (flagA ↦ₛ [b]) ∗
        ((if b = 0#8 then poolA ↦ₛ List.replicate poolN 0#8 else emp) ∗ (X ∗ F))) := by
      show ((poolP ∗ X) ∗ F) = _
      unfold poolP
      rw [sepConj_assoc, sepExists_sepConj]
      congr 1; funext b
      rw [sepConj_assoc]
    exact e ▸ hs
  obtain ⟨b, h2⟩ := sat_sepExists.mp h1
  have hb := sat_bytes_read h2 0 (by simp)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getElem_cons_zero] at hb
  have hb0 : b = 0#8 := by rw [← hb.1, hflag]
  subst hb0
  simp only [↓reduceIte] at h2
  have h3 := sat_bytes_write h2 0 (by simp) 1#8
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.set_cons_zero] at h3
  refine ⟨keeps_write8 1#8 hb.2.1, ?_⟩
  -- split the pool
  rw [pointsToBytes_split poolA (List.replicate poolN 0#8) n (by simp; exact hn)] at h3
  simp only [List.take_replicate, List.drop_replicate, Nat.min_eq_left hn] at h3
  have h4 : m.write8 flagA 1#8 ⊨ (poolA ↦ₛ List.replicate n 0#8) ∗
      ((flagA ↦ₛ [1#8]) ∗ (((poolA + BitVec.ofNat 64 n) ↦ₛ List.replicate (poolN - n) 0#8) ∗
        (X ∗ F))) := Satisfies.of_eq h3
  have h5 := Satisfies.drop_mid (Satisfies.of_eq (Q := (poolA ↦ₛ List.replicate n 0#8) ∗
      (((poolA + BitVec.ofNat 64 n) ↦ₛ List.replicate (poolN - n) 0#8) ∗
        ((flagA ↦ₛ [1#8]) ∗ (X ∗ F)))) h4)
  have h6 := sat_within (φ := A0.live poolA (List.replicate n 0#8).length |> fun _ =>
      poolA.toNat + (List.replicate n 0#8).length ≤ 2 ^ 64) (by simp [poolA]; unfold poolN at hn; omega)
    (by simp [poolA]; unfold poolN at hn; omega) h5
  have h7 := sat_pure_intro (P := UserSpace.within (⌜_⌝ ∗ (poolA ↦ₛ List.replicate n 0#8)))
    (φ := poolA ≠ 0#64 ∧ poolA.toNat % Libc.mallocAlign = 0) (by decide) h6
  -- the pool with the flag set
  have h8 : m.write8 flagA 1#8 ⊨ A0.pool ∗ ((⌜poolA ≠ 0#64 ∧ poolA.toNat % Libc.mallocAlign = 0⌝ ∗
      UserSpace.within (⌜poolA.toNat + (List.replicate n 0#8).length ≤ 2 ^ 64⌝ ∗
        (poolA ↦ₛ List.replicate n 0#8))) ∗ (X ∗ F)) := by
    show _ ⊨ poolP ∗ _
    unfold poolP
    rw [sepExists_sepConj]
    refine sat_sepExists.mpr ⟨1#8, ?_⟩
    simp only [show (1#8 : BitVec 8) ≠ 0#8 by decide, ↓reduceIte, sepConj_emp]
    rw [sepConj_assoc] at h7
    exact Satisfies.of_eq h7
  have e : (A0.pool ∗ (Libc.blockWith A0 poolA (List.replicate n 0#8) ∗ X)) ∗ F =
      A0.pool ∗ ((⌜poolA ≠ 0#64 ∧ poolA.toNat % Libc.mallocAlign = 0⌝ ∗
        UserSpace.within (⌜poolA.toNat + (List.replicate n 0#8).length ≤ 2 ^ 64⌝ ∗
          (poolA ↦ₛ List.replicate n 0#8))) ∗ (X ∗ F)) := by
    rw [sepConj_assoc, sepConj_assoc]; rfl
  exact e ▸ h8

/-! ## The hooks -/

def hookMalloc (s : State) : State :=
  if s.mem.read8 flagA = 0#8 ∧ (s.readReg64 .x0).toNat ≤ poolN then
    ret poolA (s.mem.write8 flagA 1#8) s
  else oom s

def hookCalloc (s : State) : State :=
  if s.mem.read8 flagA = 0#8 ∧ (s.readReg64 .x0).toNat * (s.readReg64 .x1).toNat ≤ poolN then
    ret poolA (s.mem.write8 flagA 1#8) s
  else oom s

theorem poolA_ne : poolA ≠ 0#64 := by decide

theorem hookMalloc_ok_nf : HookOk hookMalloc (Libc.mallocNoFailSpec A0 eaA) := by
  rintro ⟨n, e⟩ R s0 hrun hpre _
  have hpre' : s0.mem ⊨ (cExtern (fun (g : Nat × BitVec 32) s => (s.readReg64 .x0).toNat = g.1)
      (fun g => A0.pool ∗ Glibc.errnoAt eaA g.2)
      (fun _ _ => (emp : SepProp))).pre (n, e) s0 ∗ R := hpre
  obtain ⟨hx0, hs⟩ := cExtern_pre hpre'
  by_cases hc : s0.mem.read8 flagA = 0#8 ∧ (s0.readReg64 .x0).toNat ≤ poolN
  · have hh : hookMalloc s0 = ret poolA (s0.mem.write8 flagA 1#8) s0 := by
      unfold hookMalloc; rw [if_pos hc]
    rw [hh]
    have hn : n ≤ poolN := by have h := hc.2; rw [hx0] at h; exact h
    obtain ⟨hk, hs2⟩ := pool_alloc n hn (Satisfies.of_eq (Q := (A0.pool ∗ Glibc.errnoAt eaA e) ∗
      (stackAt s0.sp externStack ∗ R)) hs) hc.1
    refine ret_outcome hrun hk ?_
    show _ ⊨ (⌜n ≠ 0 → (ret poolA _ s0).readReg64 .x0 ≠ 0#64⌝ ∗
      ((A0.pool ∗ (if (ret poolA _ s0).readReg64 .x0 = 0#64 then _ else _)) ∗ _)) ∗ R
    rw [ret_x0, if_neg poolA_ne]
    refine sat_pure_intro (fun _ => poolA_ne) ?_
    have hs3 : s0.mem.write8 flagA 1#8 ⊨ (A0.pool ∗ ((∃∗ bs : List (BitVec 8),
        ⌜bs.length = n⌝ ∗ Libc.blockWith A0 poolA bs) ∗ Libc.errnoAny eaA)) ∗
        (stackAt s0.sp externStack ∗ R) := by
      have hb := sat_ex_intro (P := fun bs : List (BitVec 8) => ⌜bs.length = n⌝ ∗
        Libc.blockWith A0 poolA bs) (List.replicate n 0#8)
        (sat_pure_intro (by simp) (Satisfies.of_eq (Q := Libc.blockWith A0 poolA (List.replicate n 0#8) ∗
          (A0.pool ∗ (Glibc.errnoAt eaA e ∗ (stackAt s0.sp externStack ∗ R)))) hs2))
      have he := sat_ex_intro (P := fun e' : BitVec 32 => Glibc.errnoAt eaA e') e
        (Satisfies.of_eq (Q := Glibc.errnoAt eaA e ∗ ((∃∗ bs : List (BitVec 8),
          ⌜bs.length = n⌝ ∗ Libc.blockWith A0 poolA bs) ∗ (A0.pool ∗ (stackAt s0.sp externStack ∗ R))))
          hb)
      exact Satisfies.of_eq he
    show _ ⊨ ((A0.pool ∗ (Libc.block A0 poolA n ∗ Libc.errnoAny eaA)) ∗ stackAt s0.sp externStack) ∗ R
    rw [sepConj_assoc]; exact hs3
  · have hh : hookMalloc s0 = oom s0 := by unfold hookMalloc; rw [if_neg hc]
    rw [hh]
    exact oom_outcome rfl hpre

theorem hookMalloc_ok : HookOk hookMalloc (Libc.mallocSpec A0 eaA) :=
  hookOk_weaken (fun g _ sf => g.1 ≠ 0 → sf.readReg64 .x0 ≠ 0#64) hookMalloc_ok_nf

theorem hookCalloc_ok_nf : HookOk hookCalloc (Libc.callocNoFailSpec A0 eaA) := by
  rintro ⟨a, b, e⟩ R s0 hrun hpre _
  have hpre' : s0.mem ⊨ (cExtern (fun (g : Nat × Nat × BitVec 32) s =>
      (s.readReg64 .x0).toNat = g.1 ∧ (s.readReg64 .x1).toNat = g.2.1)
      (fun g => A0.pool ∗ Glibc.errnoAt eaA g.2.2)
      (fun _ _ => (emp : SepProp))).pre (a, b, e) s0 ∗ R := hpre
  obtain ⟨⟨hx0, hx1⟩, hs⟩ := cExtern_pre hpre'
  by_cases hc : s0.mem.read8 flagA = 0#8 ∧ (s0.readReg64 .x0).toNat * (s0.readReg64 .x1).toNat ≤ poolN
  · have hh : hookCalloc s0 = ret poolA (s0.mem.write8 flagA 1#8) s0 := by
      unfold hookCalloc; rw [if_pos hc]
    rw [hh]
    have hn : a * b ≤ poolN := by have h := hc.2; rw [hx0, hx1] at h; exact h
    obtain ⟨hk, hs2⟩ := pool_alloc (a * b) hn (Satisfies.of_eq (Q := (A0.pool ∗ Glibc.errnoAt eaA e) ∗
      (stackAt s0.sp externStack ∗ R)) hs) hc.1
    refine ret_outcome hrun hk ?_
    show _ ⊨ (⌜a * b ≠ 0 → a * b < 2 ^ 64 → (ret poolA _ s0).readReg64 .x0 ≠ 0#64⌝ ∗
      ((A0.pool ∗ (if (ret poolA _ s0).readReg64 .x0 = 0#64 then _ else _)) ∗ _)) ∗ R
    rw [ret_x0, if_neg poolA_ne]
    refine sat_pure_intro (fun _ _ => poolA_ne) ?_
    have hlt : a * b < 2 ^ 64 := by unfold poolN at hn; omega
    have he := sat_ex_intro (P := fun e' : BitVec 32 => Glibc.errnoAt eaA e') e
      (Satisfies.of_eq (Q := Glibc.errnoAt eaA e ∗ (Libc.blockWith A0 poolA (List.replicate (a * b) 0#8) ∗
        (A0.pool ∗ (stackAt s0.sp externStack ∗ R)))) hs2)
    have hp := sat_pure_intro (P := Libc.blockWith A0 poolA (List.replicate (a * b) 0#8) ∗
      (∃∗ y, Glibc.errnoAt eaA y)) (F := A0.pool ∗ (stackAt s0.sp externStack ∗ R)) hlt
      (Satisfies.of_eq he)
    show _ ⊨ ((A0.pool ∗ (⌜a * b < 2 ^ 64⌝ ∗ Libc.blockWith A0 poolA (List.replicate (a * b) 0#8) ∗
      (∃∗ y, Glibc.errnoAt eaA y))) ∗ stackAt s0.sp externStack) ∗ R
    exact Satisfies.of_eq hp
  · have hh : hookCalloc s0 = oom s0 := by unfold hookCalloc; rw [if_neg hc]
    rw [hh]
    exact oom_outcome rfl hpre

theorem hookCalloc_ok : HookOk hookCalloc (Libc.callocSpec A0 eaA) :=
  hookOk_weaken (fun g _ sf => g.1 * g.2.1 ≠ 0 → g.1 * g.2.1 < 2 ^ 64 → sf.readReg64 .x0 ≠ 0#64)
    hookCalloc_ok_nf

def hookRet0 (s : State) : State := ret 0#64 s.mem s

theorem hookFree_ok : HookOk hookRet0 (Libc.freeSpec A0) := by
  rintro ⟨p, n⟩ R s0 hrun hpre _
  refine cExtern_ret _ _ hrun hpre fun F _ hs => ⟨keeps_refl _, ?_⟩
  rw [sepConj_assoc] at hs
  exact Satisfies.drop_mid hs

def hookErrno (s : State) : State := ret eaA s.mem s

theorem hookErrno_ok : HookOk hookErrno (Libc.errnoLocationSpec eaA) := by
  rintro u R s0 hrun hpre _
  refine cExtern_ret _ _ hrun hpre fun F _ hs => ⟨keeps_refl _, ?_⟩
  rw [emp_sepConj] at hs
  exact (sat_pure_sep.mpr ⟨ret_x0 _ _ _, hs⟩)

end ChachaPoly2Nonvac.Al
end

section
/-! # A one-key POSIX threads interface and hooks meeting its contracts

`T0`: the calling thread's value of the one thread-specific data key lives in the 8-byte slot at
`slotA` (`tsd k d v := slotA ↦₆₄ v`, the key number and destructor ignored); the capacity for one
more key is that slot holding `NULL` (`keyFree := slotA ↦₆₄ 0`); a `pthread_once_t` whose routine
has run holds 1; a mutex, locked or not, is its 40 bytes.

Hooks: `pthread_key_create` stores key 0 at `*kp` and returns 0; `pthread_getspecific` returns the
slot; `pthread_setspecific` stores `x1` in the slot and returns 0; mutex lock and unlock return 0;
`pthread_once(o, _)` with `*o = 0` stores 1 at `o` and at `g_thread_local_key_created`, key 0 at
`g_thread_local_key` (the effect of `thread_local_init`), and returns 0; with `*o ≠ 0` it returns 0. -/

set_option autoImplicit false

open Arm64 ProofLib VerifiedLibraries.Musl ChachaPolyBoringssl ChachaPolyBoringsslV2

namespace ChachaPoly2Nonvac.Pt

open ChachaPoly2Nonvac.Gen

/-- The thread-specific data slot. -/
def slotA : BitVec 64 := 0x200000#64

theorem mutex_init0 (m : BitVec 64) : (m ↦ₛ List.replicate 40 0#8) ⊢ memRegion m 40 := by
  have := bytes_entails_memRegion m (List.replicate 40 0#8)
  simpa using this

/-- The one-key threads interface. -/
def T0 : Libc.PthreadKeys where
  onceDone o := o ↦₃₂ 1#32
  tsd _ _ v := slotA ↦₆₄ v
  mutexUnlocked m := memRegion m 40
  mutexLocked m := memRegion m 40
  mutexBytes := 40
  mutex_init := mutex_init0
  keyFree := slotA ↦₆₄ 0#64

/-! ## `pthread_key_create` -/

def hookKeyCreate (s : State) : State := ret 0#64 (s.mem.write32 (s.readReg64 .x0) 0#32) s

theorem hookKeyCreate_ok_nf : HookOk hookKeyCreate (Libc.keyCreateFreeNoFailSpec T0) := by
  unfold Libc.keyCreateFreeNoFailSpec Libc.keyCreateFreeSpec
  dsimp only
  rw [noFail_eq]
  rintro ⟨kp, d⟩ R s0 hrun hpre _
  refine cExtern_ret _ _ hrun hpre fun F ⟨hx0, _⟩ hs => ?_
  rw [hx0]
  rw [sepConj_assoc] at hs
  obtain ⟨hk, hs'⟩ := sat_region_write32 hs 0#32
  refine ⟨hk, ?_⟩
  simp only [ret_w0, if_true]
  refine sat_pure_intro trivial (sat_ex_intro (0#32) ?_)
  rw [sepConj_assoc]; exact hs'

theorem hookKeyCreate_ok : HookOk hookKeyCreate (Libc.keyCreateFreeSpec T0) :=
  hookOk_weaken (fun _ _ sf => sf.readReg32 .x0 = 0#32) hookKeyCreate_ok_nf

/-! ## `pthread_getspecific`, `pthread_setspecific` -/

def hookGetSpecific (s : State) : State := ret (s.mem.read64 slotA) s.mem s

theorem hookGetSpecific_ok : HookOk hookGetSpecific (Libc.getSpecificSpec T0.toPthread) := by
  rintro ⟨k, d, v⟩ R s0 hrun hpre _
  refine cExtern_ret _ _ hrun hpre fun F _ hs => ⟨keeps_refl _, ?_⟩
  have hv : s0.mem.read64 slotA = v := (sat64_read hs).1
  refine sat_pure_intro ?_ hs
  rw [ret_x0, hv]

def hookSetSpecific (s : State) : State := ret 0#64 (s.mem.write64 slotA (s.readReg64 .x1)) s

theorem hookSetSpecific_ok_nf : HookOk hookSetSpecific (Libc.setSpecificNoFailSpec T0.toPthread) := by
  unfold Libc.setSpecificNoFailSpec Libc.setSpecificSpec
  dsimp only
  rw [noFail_eq]
  rintro ⟨k, d, v, v'⟩ R s0 hrun hpre _
  refine cExtern_ret _ _ hrun hpre fun F ⟨_, hx1⟩ hs => ?_
  rw [hx1]
  obtain ⟨hk, hs'⟩ := sat_write64 hs v'
  refine ⟨hk, ?_⟩
  simp only [ret_w0, if_true]
  exact sat_pure_intro trivial hs'

theorem hookSetSpecific_ok : HookOk hookSetSpecific (Libc.setSpecificSpec T0.toPthread) :=
  hookOk_weaken (fun _ _ sf => sf.readReg32 .x0 = 0#32) hookSetSpecific_ok_nf

/-! ## Mutexes -/

def hookZero (s : State) : State := ret 0#64 s.mem s

theorem hookZero_ok_lock_nf : HookOk hookZero (Libc.mutexLockNoFailSpec T0.toPthread) := by
  unfold Libc.mutexLockNoFailSpec Libc.mutexLockSpec
  dsimp only
  rw [noFail_eq]
  rintro m R s0 hrun hpre _
  refine cExtern_ret _ _ hrun hpre fun F _ hs => ⟨keeps_refl _, ?_⟩
  simp only [ret_w0, if_true]
  exact sat_pure_intro trivial hs

theorem hookZero_ok_lock : HookOk hookZero (Libc.mutexLockSpec T0.toPthread) :=
  hookOk_weaken (fun _ _ sf => sf.readReg32 .x0 = 0#32) hookZero_ok_lock_nf

theorem hookZero_ok_unlock : HookOk hookZero (Libc.mutexUnlockSpec T0.toPthread) := by
  rintro m R s0 hrun hpre _
  refine cExtern_ret _ _ hrun hpre fun F _ hs => ⟨keeps_refl _, ?_⟩
  exact sat_pure_intro (ret_w0 _ _) hs

/-! ## `pthread_once` -/

/-- `pthread_once` for the library's once object, with `thread_local_init`'s cells at `kcA`
(`g_thread_local_key_created`) and `keyA` (`g_thread_local_key`). -/
def hookOnce (kcA keyA : BitVec 64) (s : State) : State :=
  if s.mem.read32 (s.readReg64 .x0) = 0#32 then
    ret 0#64 (((s.mem.write32 (s.readReg64 .x0) 1#32).write32 kcA 1#32).write32 keyA 0#32) s
  else ret 0#64 s.mem s

theorem ex_ent {α : Sort _} {P : α → SepProp} (x : α) : P x ⊢ ∃∗ y, P y := fun _ hh => ⟨x, hh⟩

theorem hookOnce_ok (pl : Obj.Placement) (A : Arm64.Allocator) (ea : BitVec 64) (rel : Bool) :
    HookOk (hookOnce (pl.ρ keyCreatedSym) (pl.ρ keySym))
      (onceHookSpec ⟨pl, A, T0, ea, rel⟩) := by
  rintro ⟨o, fn, first⟩ R s0 hrun hpre _
  -- peel the ghost condition
  have hpre' : s0.mem ⊨ ⌜o = pl.ρ onceSym ∧ fn = addr pl tliSym⌝ ∗
      ((Libc.onceSpec T0.toPthread (onceP ⟨pl, A, T0, ea, rel⟩) (onceQ ⟨pl, A, T0, ea, rel⟩)).pre
        (o, fn, first) s0 ∗ R) := by
    have e := sepConj_assoc (⌜o = pl.ρ onceSym ∧ fn = addr pl tliSym⌝ : SepProp)
      ((Libc.onceSpec T0.toPthread (onceP ⟨pl, A, T0, ea, rel⟩) (onceQ ⟨pl, A, T0, ea, rel⟩)).pre
        (o, fn, first) s0) R
    exact e ▸ hpre
  have hpre2 := (sat_pure_sep.mp hpre').2
  show s0.mem.KeepsFrozen (hookOnce (pl.ρ keyCreatedSym) (pl.ρ keySym) s0).mem ∧
      (hookOnce (pl.ρ keyCreatedSym) (pl.ρ keySym) s0).symtab = s0.symtab ∧
      SubroutineOutcome (Libc.onceSpec T0.toPthread (onceP ⟨pl, A, T0, ea, rel⟩)
        (onceQ ⟨pl, A, T0, ea, rel⟩)) (o, fn, first) R s0
        (hookOnce (pl.ρ keyCreatedSym) (pl.ρ keySym) s0)
  obtain ⟨hx0, _⟩ := (cExtern_pre hpre2).1
  cases first with
  | true =>
    obtain ⟨-, hs⟩ := cExtern_pre hpre2
    simp only [↓reduceIte] at hs
    -- `o` holds 0
    have ho : s0.mem.read32 o = 0#32 := sat32_read (Satisfies.of_eq hs (sepConj_assoc _ _ _))
    have hh : hookOnce (pl.ρ keyCreatedSym) (pl.ρ keySym) s0 =
        ret 0#64 (((s0.mem.write32 o 1#32).write32 (pl.ρ keyCreatedSym) 1#32).write32
          (pl.ρ keySym) 0#32) s0 := by
      unfold hookOnce; rw [hx0, if_pos ho]
    rw [hh]
    refine cExtern_ret _ _ hrun hpre2 fun F _ hs => ?_
    simp only [↓reduceIte] at hs
    -- write `o := 1`
    rw [sepConj_assoc] at hs
    have hs' : s0.mem ⊨ (o ↦₃₂ 0#32) ∗ ((memRegion (pl.ρ keyCreatedSym) 4 ∗
        memRegion (pl.ρ keySym) 4 ∗ T0.tsd 0#32 (addr pl tldSym) 0#64) ∗ F) := hs
    obtain ⟨k1, s1⟩ := sat_write32' (w := 1#32) hs'
    -- write `g_thread_local_key_created := 1`
    have s1' : (s0.mem.write32 o 1#32) ⊨ memRegion (pl.ρ keyCreatedSym) 4 ∗
        ((o ↦₃₂ 1#32) ∗ (memRegion (pl.ρ keySym) 4 ∗ T0.tsd 0#32 (addr pl tldSym) 0#64) ∗ F) :=
      Satisfies.of_eq s1
    obtain ⟨k2, s2⟩ := sat_region_write32 s1' 1#32
    -- write `g_thread_local_key := 0`
    have s2' : ((s0.mem.write32 o 1#32).write32 (pl.ρ keyCreatedSym) 1#32) ⊨
        memRegion (pl.ρ keySym) 4 ∗
        ((pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (o ↦₃₂ 1#32) ∗ T0.tsd 0#32 (addr pl tldSym) 0#64 ∗ F) :=
      Satisfies.of_eq s2
    obtain ⟨k3, s3⟩ := sat_region_write32 s2' 0#32
    refine ⟨keeps_trans k1 (keeps_trans k2 k3), ?_⟩
    refine sat_pure_intro (ret_w0 _ _) ?_
    -- `onceDone o ∗ onceQ env`, with `ok = true` and key 0
    have s4 : _ ⊨ (o ↦₃₂ 1#32) ∗ (((pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        ((pl.ρ keySym ↦₃₂ 0#32) ∗ T0.tsd 0#32 (addr pl tldSym) 0#64)) ∗ F) :=
      Satisfies.of_eq s3
    show _ ⊨ ((o ↦₃₂ 1#32) ∗ onceQ ⟨pl, A, T0, ea, rel⟩) ∗ F
    rw [sepConj_assoc]
    refine Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono ?_ (Entails.refl F))) s4
    exact Entails.trans (sepConj_mono (Entails.refl _) (ex_ent (P := fun k : BitVec 32 =>
      (pl.ρ keySym ↦₃₂ k) ∗ T0.tsd k (addr pl tldSym) 0#64) 0#32))
      (ex_ent (P := fun ok : Bool => if ok then (pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        ∃∗ k : BitVec 32, (pl.ρ keySym ↦₃₂ k) ∗ T0.tsd k (addr pl tldSym) 0#64
        else ⌜rel = false⌝ ∗ (pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (pl.ρ keySym) 4 ∗
          T0.keyFree) true)
  | false =>
    obtain ⟨-, hs⟩ := cExtern_pre hpre2
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have ho : s0.mem.read32 o = 1#32 := sat32_read hs
    have hh : hookOnce (pl.ρ keyCreatedSym) (pl.ρ keySym) s0 = ret 0#64 s0.mem s0 := by
      unfold hookOnce; rw [hx0, ho]; rfl
    rw [hh]
    refine cExtern_ret _ _ hrun hpre2 fun F _ hs => ⟨keeps_refl _, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    refine sat_pure_intro (ret_w0 _ _) ?_
    rw [sepConj_emp]; exact hs

end ChachaPoly2Nonvac.Pt
end

section
/-! # Non-vacuity of the ChaCha20-Poly1305 contracts, second edition

The CPU `cpu0` (FP and Advanced SIMD), the environment `env0` (placement `Pl.pl0`, the one-shot
allocator `Al.A0`, the one-key threads interface `Pt.T0`, `errno` at `Al.eaA`, reliable) and the hook
table `hooks0` satisfy `EnvOk` and `LibcWorks`. -/

set_option autoImplicit false

open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Musl ChachaPolyBoringssl ChachaPolyBoringsslV2

namespace ChachaPoly2Nonvac

open Gen

def cpu0 : V2.Cpu := ⟨3#64, 0#64, 0#64⟩

def env0 : LibEnv := ⟨Pl.pl0, Al.A0, Pt.T0, Al.eaA, true⟩

/-- The hook table. -/
def hooks0 (name : String) : Option (State → State) :=
  if name = "memset" then some Fill.hookMemset
  else if name = "memmove" then some Copy.hookMemcpy
  else if name = "malloc" then some Al.hookMalloc
  else if name = "calloc" then some Al.hookCalloc
  else if name = "free" then some Al.hookRet0
  else if name = "__errno_location" then some Al.hookErrno
  else if name = "pthread_once" then some (Pt.hookOnce (Pl.pl0.ρ keyCreatedSym) (Pl.pl0.ρ keySym))
  else if name = "pthread_key_create" then some Pt.hookKeyCreate
  else if name = "pthread_getspecific" then some Pt.hookGetSpecific
  else if name = "pthread_setspecific" then some Pt.hookSetSpecific
  else if name = "pthread_mutex_lock" then some Pt.hookZero
  else if name = "pthread_mutex_unlock" then some Pt.hookZero
  else none

theorem hooksOk : HooksOk env0 hooks0 :=
  ⟨⟨_, by simp [hooks0], Fill.hookMemset_ok⟩,
    ⟨_, by simp [hooks0], Copy.hookMemcpy_ok_owned⟩,
    ⟨_, by simp [hooks0], Copy.hookMemcpy_ok_ro⟩,
    ⟨_, by simp [hooks0], Copy.hookMemcpy_ok_move⟩,
    ⟨_, by simp [hooks0], Al.hookMalloc_ok⟩,
    ⟨_, by simp [hooks0], Al.hookCalloc_ok⟩,
    ⟨_, by simp [hooks0], Al.hookFree_ok⟩,
    ⟨_, by simp [hooks0], Al.hookErrno_ok⟩,
    ⟨_, by simp [hooks0], Pt.hookOnce_ok Pl.pl0 Al.A0 Al.eaA true⟩,
    ⟨_, by simp [hooks0], Pt.hookKeyCreate_ok⟩,
    ⟨_, by simp [hooks0], Pt.hookGetSpecific_ok⟩,
    ⟨_, by simp [hooks0], Pt.hookSetSpecific_ok⟩,
    ⟨_, by simp [hooks0], Pt.hookZero_ok_lock⟩,
    ⟨_, by simp [hooks0], Pt.hookZero_ok_unlock⟩⟩

theorem reliableHooks : ReliableHooks env0 hooks0 :=
  ⟨⟨_, by simp [hooks0], Al.hookMalloc_ok_nf⟩,
    ⟨_, by simp [hooks0], Al.hookCalloc_ok_nf⟩,
    ⟨_, by simp [hooks0], Pt.hookKeyCreate_ok_nf⟩,
    ⟨_, by simp [hooks0], Pt.hookSetSpecific_ok_nf⟩,
    ⟨_, by simp [hooks0], Pt.hookZero_ok_lock_nf⟩⟩

instance (a b : BitVec 64) (n : Nat) : Decidable (Link.InRange a b n) := by
  unfold Link.InRange; infer_instance

instance (b1 n1 b2 n2 : Nat) : Decidable (RangesDisjoint b1 n1 b2 n2) := by
  unfold RangesDisjoint; infer_instance

theorem externFns_inj : ∀ e₁ ∈ Link.PlacedLib.externFns bsslAeadLib,
    ∀ e₂ ∈ Link.PlacedLib.externFns bsslAeadLib, Pl.pl0.ρ e₁ = Pl.pl0.ρ e₂ → e₁ = e₂ := by
  decide +kernel

theorem linkOk : Link.PlacedLib.LinkOk bsslAeadLib Pl.pl0 hooks0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ h
    rw [externFns_inj e₁ h₁ e₂ h₂ h]
  · decide +kernel
  · decide +kernel
  · unfold Link.DataDisjoint; decide +kernel
  · decide +kernel

theorem envOk : EnvOk cpu0 env0 hooks0 :=
  ⟨⟨by decide, by decide⟩, Pl.placeable, linkOk, by decide, by decide, rfl, hooksOk,
    fun _ => reliableHooks⟩

end ChachaPoly2Nonvac
end

section
/-! # `LibcWorks` for `env0` and `hooks0`

Every call starts from `st x0 x1`: `sp = 0x400000`, every byte of memory mapped read-write and zero.
Its memory meets each precondition next to the load image `bssInit Pl.pl0`, because the assertions
involved own disjoint zero byte ranges (`ZOK`). -/

set_option autoImplicit false

open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Musl ChachaPolyBoringssl ChachaPolyBoringsslV2

namespace ChachaPoly2Nonvac.Works

open ChachaPoly2Nonvac.Gen

/-- Memory with every byte mapped read-write, anonymous, holding `0`. -/
def M : Memory := ⟨fun _ => some (some Perm.rw, 0#8)⟩

theorem M_read (a : BitVec 64) : M.read8 a = 0#8 := rfl

theorem M_readBytes : ∀ (n : Nat) (a : BitVec 64), M.readBytes a n = List.replicate n 0#8
  | 0, _ => rfl
  | n + 1, a => by
    simp only [Memory.readBytes, List.replicate_succ, M_read, M_readBytes n (a + 1#64)]

/-- `P` holds of a ghost-free heap whose cells are read-write zeros at addresses in `S`. -/
def ZOK (P : SepProp) (S : BitVec 64 → Prop) : Prop :=
  ∃ h : Heap, P.holds h ∧ (∀ a c, h.phys a = some c → c = .rw 0#8 ∧ S a) ∧
    h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false)

theorem zok_sat {P : SepProp} {S : BitVec 64 → Prop} (hz : ZOK P S) : M ⊨ P := by
  obtain ⟨h, hh, hp, ha, hf, hm⟩ := hz
  refine SepProp.satisfies_iff.mpr ⟨h, hh, Heap.Matches.of_phys ha hf (fun a c hc => ?_) hm⟩
  rw [(hp a c hc).1]
  exact ⟨rfl, rfl, rfl⟩

theorem zok_region (b : BitVec 64) (n : Nat) : ZOK (memRegion b n) (InRegion b n) :=
  ⟨regionHeap b n M, ⟨M, rfl⟩, (fun a c hc => by
    rw [regionHeap_phys] at hc
    split at hc
    · cases hc; exact ⟨rfl, by assumption⟩
    · cases hc), rfl, rfl, rfl⟩

theorem zok_zeros (b : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    ZOK (b ↦ₛ List.replicate n 0#8) (InRegion b n) := by
  obtain ⟨h, _, hp, ha, hf, hm⟩ := zok_region b n
  refine ⟨regionHeap b n M, ?_, fun a c hc => ?_, rfl, rfl, rfl⟩
  · rw [← M_readBytes]; exact regionHeap_holds_bytes n b M hn
  · rw [regionHeap_phys] at hc
    split at hc
    · cases hc; exact ⟨rfl, by assumption⟩
    · cases hc

theorem zok_bytes (b : BitVec 64) (bs : List (BitVec 8)) (h0 : bs = List.replicate bs.length 0#8)
    (hn : bs.length < 2 ^ 64) : ZOK (b ↦ₛ bs) (InRegion b bs.length) := by
  rw [h0]; simpa using zok_zeros b bs.length hn

theorem zok_pure {φ : Prop} {P : SepProp} {S : BitVec 64 → Prop} (hφ : φ) (hz : ZOK P S) :
    ZOK (⌜φ⌝ ∗ P) S := by
  obtain ⟨h, hh, hp⟩ := hz
  exact ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hp⟩

theorem zok_ex {α : Sort _} {P : α → SepProp} {S : BitVec 64 → Prop} (x : α) (hz : ZOK (P x) S) :
    ZOK (∃∗ y, P y) S := by
  obtain ⟨h, hh, hp⟩ := hz
  exact ⟨h, ⟨x, hh⟩, hp⟩

theorem zok_sep {P Q : SepProp} {S T : BitVec 64 → Prop} (hP : ZOK P S) (hQ : ZOK Q T)
    (hd : ∀ a, S a → T a → False) : ZOK (P ∗ Q) (fun a => S a ∨ T a) := by
  obtain ⟨h1, h1h, hp1, ha1, hf1, hm1⟩ := hP
  obtain ⟨h2, h2h, hp2, ha2, hf2, hm2⟩ := hQ
  have d : h1.Disjoint h2 := Heap.Disjoint.of_phys_left ha1 hf1 (fun a => by
    cases e1 : h1.phys a with
    | none => exact Or.inl rfl
    | some c1 =>
      cases e2 : h2.phys a with
      | none => exact Or.inr (Or.inl rfl)
      | some c2 => exact (hd a (hp1 a c1 e1).2 (hp2 a c2 e2).2).elim) hm1
  refine ⟨h1.union h2, SepProp.holds_sepConj_iff.mpr ⟨h1, h2, d, rfl, h1h, h2h⟩,
    fun a c hc => ?_, ?_, ?_, ?_⟩
  · simp only [Heap.union] at hc
    cases e1 : h1.phys a with
    | none =>
      rw [e1] at hc
      exact ⟨(hp2 a c hc).1, Or.inr (hp2 a c hc).2⟩
    | some c1 =>
      rw [e1] at hc; cases hc
      exact ⟨(hp1 a _ e1).1, Or.inl (hp1 a _ e1).2⟩
  · funext γ k; simp [Heap.union, ha1, ha2]
  · funext γ k; simp [Heap.union, hf1, hf2]
  · funext a; simp [Heap.union, hm1, hm2]

theorem zok_32 (b : BitVec 64) : ZOK (b ↦₃₂ 0#32) (InRegion b 4) := by
  rw [pointsTo32_eq_bytes]
  exact zok_bytes b _ (by decide) (by decide)

theorem zok_64 (b : BitVec 64) : ZOK (b ↦₆₄ 0#64) (InRegion b 8) := by
  rw [pointsTo64_eq_bytes]
  exact zok_bytes b _ (by decide) (by decide)

/-! ## The load image -/

def bssList : List (BitVec 64 × List (BitVec 8)) :=
  [(0x118000#64, List.replicate 4 0#8), (0x119000#64, List.replicate 4 0#8),
    (0x11a000#64, List.replicate 4 0#8), (0x11b000#64, List.replicate 40 0#8),
    (0x11c000#64, List.replicate 40 0#8)]

theorem bss_map_eq : (lib.data.filter (!·.readOnly)).map (fun d => (Pl.pl0.ρ d.sym, lib.patchedData Pl.pl0 d)) =
    bssList := by
  decide +kernel

theorem bss_eq : bssInit Pl.pl0 = sepAll (bssList.map fun p => p.1 ↦ₛ p.2) := by
  unfold bssInit
  rw [← bss_map_eq, List.map_map]
  rfl

def InBss (a : BitVec 64) : Prop :=
  InRegion 0x118000#64 4 a ∨ InRegion 0x119000#64 4 a ∨ InRegion 0x11a000#64 4 a ∨
    InRegion 0x11b000#64 40 a ∨ InRegion 0x11c000#64 40 a

theorem zok_bss : ZOK (bssInit Pl.pl0) InBss := by
  rw [bss_eq]
  exact zok_sep (zok_zeros _ 4 (by decide)) (zok_sep (zok_zeros _ 4 (by decide))
    (zok_sep (zok_zeros _ 4 (by decide)) (zok_sep (zok_zeros _ 40 (by decide)) (zok_zeros _ 40 (by decide))
      (by intro a h1 h2; simp only [InRegion] at h1 h2; bv_omega))
      (by intro a h1 h2; simp only [InRegion] at h1 h2; bv_omega))
      (by intro a h1 h2; simp only [InRegion] at h1 h2; bv_omega))
    (by intro a h1 h2; simp only [InRegion] at h1 h2; bv_omega)

/-! ## Entry states -/

def sp0 : BitVec 64 := 0x400000#64

def st (x0 x1 : BitVec 64) : State :=
  ({ sp := sp0, mem := M } : State).writeReg64 .x0 x0 |>.writeReg64 .x1 x1

theorem st_x0 (a b : BitVec 64) : (st a b).readReg64 .x0 = a := by
  simp [st, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

theorem st_x1 (a b : BitVec 64) : (st a b).readReg64 .x1 = b := by
  simp [st, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

theorem st_w0 (b : BitVec 64) : (st 0#64 b).readReg32 .x0 = 0#32 := by
  show ((st 0#64 b).readReg64 .x0).truncate 32 = 0#32
  rw [st_x0]; rfl

theorem st_sp (a b : BitVec 64) : (st a b).sp = sp0 := rfl
theorem st_aligned (a b : BitVec 64) : (st a b).spAligned = true := by
  show ((sp0 &&& 0b1111#64) == 0#64) = true
  decide

theorem zok_stack (a b : BitVec 64) :
    ZOK (stackAt (st a b).sp externStack) (InRegion 0x3ff000#64 4096) := by
  rw [st_sp]
  exact zok_region _ _

/-- The precondition of a `cExtern` call from `st a b`, next to the load image. -/
theorem sat_entry {φ : Prop} {P : SepProp} {S : BitVec 64 → Prop} (a b : BitVec 64) (hφ : φ)
    (hP : ZOK P S) (hd1 : ∀ x, S x → InRegion 0x3ff000#64 4096 x → False)
    (hd2 : ∀ x, (S x ∨ InRegion 0x3ff000#64 4096 x) → InBss x → False) :
    (st a b).mem ⊨ (⌜φ⌝ ∗ P ∗ stackAt (st a b).sp externStack) ∗ bssInit Pl.pl0 :=
  zok_sat (zok_sep (zok_pure hφ (zok_sep hP (zok_stack a b) hd1)) zok_bss hd2)

/-! ## The five calls -/

theorem zok_pool : ZOK Al.A0.pool (fun a => InRegion Al.flagA 1 a ∨ InRegion Al.poolA 65536 a) := by
  refine zok_ex (P := fun b => (Al.flagA ↦ₛ [b]) ∗
    (if b = 0#8 then Al.poolA ↦ₛ List.replicate Al.poolN 0#8 else emp)) 0#8 ?_
  show ZOK ((Al.flagA ↦ₛ [0#8]) ∗ (if (0#8 : BitVec 8) = 0#8 then _ else emp)) _
  rw [if_pos rfl]
  exact zok_sep (zok_bytes _ [0#8] rfl (by decide)) (zok_zeros _ 65536 (by decide))
    (by intro a h1 h2; simp only [InRegion, Al.flagA, Al.poolA] at h1 h2; bv_omega)

theorem zok_alloc :
    ZOK (Al.A0.pool ∗ Glibc.errnoAt Al.eaA 0#32)
      (fun a => (InRegion Al.flagA 1 a ∨ InRegion Al.poolA 65536 a) ∨ InRegion Al.eaA 4 a) :=
  zok_sep zok_pool (zok_32 _)
    (by intro a h1 h2; simp only [InRegion, Al.flagA, Al.poolA, Al.eaA] at h1 h2; bv_omega)

theorem malloc_works (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 65536) :
    HookCanSucceed Pl.pl0 hooks0 "malloc" (Libc.mallocSpec Al.A0 Al.eaA) (n, 0#32)
      (fun sf => sf.readReg64 .x0 ≠ 0#64) := by
  have hx : (st (BitVec.ofNat 64 n) 0#64).readReg64 .x0 = BitVec.ofNat 64 n := st_x0 _ _
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm : Al.hookMalloc (st (BitVec.ofNat 64 n) 0#64) =
      ret Al.poolA ((st (BitVec.ofNat 64 n) 0#64).mem.write8 Al.flagA 1#8) (st (BitVec.ofNat 64 n) 0#64) := by
    unfold Al.hookMalloc
    rw [if_pos ⟨rfl, by rw [hx, hn]; unfold Al.poolN; omega⟩]
  refine ⟨Al.hookMalloc, st (BitVec.ofNat 64 n) 0#64, by simp [hooks0], rfl, st_aligned _ _, ?_, ?_, ?_⟩
  · exact sat_entry _ _ (show ((st (BitVec.ofNat 64 n) 0#64).readReg64 .x0).toNat = n by rw [hx, hn])
      zok_alloc
      (by intro a h1 h2; simp only [InRegion, Al.flagA, Al.poolA, Al.eaA] at h1 h2; bv_omega)
      (by intro a h1 h2; simp only [InBss, InRegion, Al.flagA, Al.poolA, Al.eaA] at h1 h2; bv_omega)
  · rw [hm]; rfl
  · show (Al.hookMalloc (st (BitVec.ofNat 64 n) 0#64)).readReg64 .x0 ≠ 0#64
    rw [hm, ret_x0]; exact Al.poolA_ne

theorem calloc_works (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 65536) :
    HookCanSucceed Pl.pl0 hooks0 "calloc" (Libc.callocSpec Al.A0 Al.eaA) (1, n, 0#32)
      (fun sf => sf.readReg64 .x0 ≠ 0#64) := by
  have hx : (st 1#64 (BitVec.ofNat 64 n)).readReg64 .x0 = 1#64 := st_x0 _ _
  have hx1 : (st 1#64 (BitVec.ofNat 64 n)).readReg64 .x1 = BitVec.ofNat 64 n := st_x1 _ _
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm : Al.hookCalloc (st 1#64 (BitVec.ofNat 64 n)) =
      ret Al.poolA ((st 1#64 (BitVec.ofNat 64 n)).mem.write8 Al.flagA 1#8) (st 1#64 (BitVec.ofNat 64 n)) := by
    unfold Al.hookCalloc
    rw [if_pos ⟨rfl, by rw [hx, hx1, hn]; unfold Al.poolN; simp; omega⟩]
  refine ⟨Al.hookCalloc, st 1#64 (BitVec.ofNat 64 n), by simp [hooks0], rfl, st_aligned _ _, ?_, ?_, ?_⟩
  · exact sat_entry _ _ (show ((st 1#64 (BitVec.ofNat 64 n)).readReg64 .x0).toNat = 1 ∧
        ((st 1#64 (BitVec.ofNat 64 n)).readReg64 .x1).toNat = n from ⟨by rw [hx]; rfl, by rw [hx1, hn]⟩)
      zok_alloc
      (by intro a h1 h2; simp only [InRegion, Al.flagA, Al.poolA, Al.eaA] at h1 h2; bv_omega)
      (by intro a h1 h2; simp only [InBss, InRegion, Al.flagA, Al.poolA, Al.eaA] at h1 h2; bv_omega)
  · rw [hm]; rfl
  · show (Al.hookCalloc (st 1#64 (BitVec.ofNat 64 n))).readReg64 .x0 ≠ 0#64
    rw [hm, ret_x0]; exact Al.poolA_ne

def kpA : BitVec 64 := 0x250000#64
def mutexA : BitVec 64 := 0x260000#64

theorem keyCreate_works :
    HookCanSucceed Pl.pl0 hooks0 "pthread_key_create" (Libc.keyCreateFreeSpec Pt.T0) (kpA, 0#64)
      (fun sf => sf.readReg32 .x0 = 0#32) := by
  refine ⟨Pt.hookKeyCreate, st kpA 0#64, by simp [hooks0], rfl, st_aligned _ _, ?_, rfl, ?_⟩
  · exact sat_entry _ _ (⟨st_x0 _ _, st_x1 _ _⟩ : _ ∧ _)
      (zok_sep (zok_region kpA 4) (zok_64 Pt.slotA)
        (by intro a h1 h2; simp only [InRegion, kpA, Pt.slotA] at h1 h2; bv_omega))
      (by intro a h1 h2; simp only [InRegion, kpA, Pt.slotA] at h1 h2; bv_omega)
      (by intro a h1 h2; simp only [InBss, InRegion, kpA, Pt.slotA] at h1 h2; bv_omega)
  · exact ret_w0 _ _

theorem setSpecific_works :
    HookCanSucceed Pl.pl0 hooks0 "pthread_setspecific" (Libc.setSpecificSpec Pt.T0.toPthread)
      (0#32, 0#64, 0#64, 1#64) (fun sf => sf.readReg32 .x0 = 0#32) := by
  refine ⟨Pt.hookSetSpecific, st 0#64 1#64, by simp [hooks0], rfl, st_aligned _ _, ?_, rfl, ?_⟩
  · exact sat_entry _ _ (⟨st_w0 _, st_x1 _ _⟩ : _ ∧ _) (zok_64 Pt.slotA)
      (by intro a h1 h2; simp only [InRegion, Pt.slotA] at h1 h2; bv_omega)
      (by intro a h1 h2; simp only [InBss, InRegion, Pt.slotA] at h1 h2; bv_omega)
  · exact ret_w0 _ _

theorem mutexLock_works :
    HookCanSucceed Pl.pl0 hooks0 "pthread_mutex_lock" (Libc.mutexLockSpec Pt.T0.toPthread) mutexA
      (fun sf => sf.readReg32 .x0 = 0#32) := by
  refine ⟨Pt.hookZero, st mutexA 0#64, by simp [hooks0], rfl, st_aligned _ _, ?_, rfl, ?_⟩
  · exact sat_entry _ _ (st_x0 _ _) (zok_region mutexA 40)
      (by intro a h1 h2; simp only [InRegion, mutexA] at h1 h2; bv_omega)
      (by intro a h1 h2; simp only [InBss, InRegion, mutexA] at h1 h2; bv_omega)
  · exact ret_w0 _ _

theorem libcWorks : LibcWorks env0 hooks0 :=
  ⟨fun n h1 h2 => ⟨⟨0#32, malloc_works n h1 h2⟩, ⟨0#32, calloc_works n h1 h2⟩⟩,
    ⟨_, keyCreate_works⟩, ⟨0#32, 0#64, 1#64, by decide, setSpecific_works⟩, ⟨_, mutexLock_works⟩⟩

theorem nonVacuous : NonVacuous := ⟨cpu0, env0, hooks0, rfl, envOk, libcWorks⟩

end ChachaPoly2Nonvac.Works
end

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem solution :
    NonVacuous := ChachaPoly2Nonvac.Works.nonVacuous
