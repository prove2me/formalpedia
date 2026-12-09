-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOkAll_OPENSSL_malloc_free
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-09T13:01:48.546245+00:00
-- url     : https://prove2.me/submissions/640c3fad-59ae-4790-85ab-0066b85e0023

import Definitions.hex_81.hex_20.Def_ChachaPolyBoringssl_AeadPlacedObj
import Definitions.hex_51.hex_35.Def_Musl_ExternHooks
import Definitions.hex_4b.hex_28.Def_Musl_StringContracts
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr
import Mathlib.Tactic.Ring
import Definitions.hex_67.hex_41.Def_Libc_AllocLog
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Mathlib.Data.List.Induction

section
/-! A concrete placement of `ChachaPolyBoringssl.bsslAeadLib`: text at `0x100000` (28888 bytes),
data object `i` at `0x110000 + i * 0x1000`, external function `i` at `0x130000 + i * 0x100`, no
relaxation, the two weak references left undefined. Kernel-checked proof that it is `Placeable`. -/

namespace AeadNoLeaksDisp.Pl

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
  relax := fun o => o == 10028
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
    have h28 : bsslAeadLib.text.relaxableAt 10028 = false := by decide +kernel
    unfold CodeBlock.relaxedAt at h
    by_cases ho : off = 10028
    · subst ho; rw [h28] at h; simp at h
    · simp [pl0, ho] at h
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

/-- At offset 10028 the GOT pair of `OPENSSL_free`'s weak reference is relaxed in `pl0`. -/
theorem relax_free : pl0.relax 10028 = true := by decide

theorem rho_free_ne : pl0.ρ "OPENSSL_memory_free" ≠ 0#64 := by decide +kernel

theorem undef_free : pl0.undefWeak "OPENSSL_memory_free" = true := by decide

theorem got_pair : ChachaPolyBoringssl.bsslAeadText.gotPairAt 10028 = true := by decide +kernel

end AeadNoLeaksDisp.Pl
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemsetSpec`: a hook that writes `x2` copies of
the low byte of `x1` at `x0` and returns to `x30` meets the contract. Copied from the
Poly1305 (Debian libsodium) non-vacuity proof, `poly1305-debian-ct-readings/proofs/Memset.lean`,
under a new namespace. Self-contained against the published bundles. -/

open Arm64

namespace AeadNoLeaksNonvac.Fill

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

end AeadNoLeaksNonvac.Fill
end

section
/-! Shared lemmas for the `memcpy` and `CRYPTO_memcmp` hooks: writing bytes given by a function of
the address (`writeFn`), the heaps `fHeap` it produces, reading a byte string out of `↦ₛ`/`↦ᵣ`. -/

open Arm64

namespace AeadNoLeaksNonvac.Hk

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

theorem readBytes_eq (m : Memory) : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (∀ (i : Nat) (hi : i < bs.length), m.read8 (a + BitVec.ofNat 64 i) = bs[i]) →
    m.readBytes a bs.length = bs := by
  intro bs
  induction bs with
  | nil => intro a _; rfl
  | cons b bs ih =>
    intro a h
    show m.read8 a :: m.readBytes (a + 1#64) bs.length = b :: bs
    have h0 := h 0 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by
      rw [ofNat_succ]; exact h (i + 1) (by simp; omega))]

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

end AeadNoLeaksNonvac.Hk
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`: a hook that
copies the `x2` bytes at `x1` to `x0` and returns to `x30`, leaving `x0`, meets both contracts. -/

open Arm64

namespace AeadNoLeaksNonvac.Copy

open AeadNoLeaksNonvac.Hk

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

end AeadNoLeaksNonvac.Copy
end

section
/-! `Copy.hookMemcpy`, which writes at each `x` of `[x0, x0 + x2)` the byte that was at `x - x0 + x1`
on entry (a copy from a snapshot of memory), also meets `cryptoMemmoveSpec`: a move within one
buffer, the source and destination ranges allowed to overlap. -/

open Arm64

namespace AeadNoLeaksNonvac.Copy

open AeadNoLeaksNonvac.Hk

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

end AeadNoLeaksNonvac.Copy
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

theorem pure_sepConj_eq (φ : Prop) (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  ext h; rw [pure_sepConj_holds]; exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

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

namespace AeadNoLeaksNonvac.Gen

theorem and_eq_right_of_true {a b : Bool} (h : a = true) : (a && b) = b := by subst h; rfl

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
  repeat' split
  all_goals first | (simp; (try congr 1); omega) |
    (rw [and_eq_right_of_true (by simp; omega)]; congr 1; omega)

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
    simp only [unpack32, List.set_cons_zero, List.set_cons_succ] at s3 ⊢
    exact s3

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

end AeadNoLeaksNonvac.Gen
end

section
/-! # Support for the bump allocator: returns that extend the trace, conditional out-of-memory,
byte slices in the user address space, zero slices -/

set_option autoImplicit false

open Arm64 ProofLib VerifiedLibraries.Musl

namespace AeadNoLeaksNonvac.Gen

/-- Return as `ret v M s`, with the trace replaced by `t`. -/
def retT (v : BitVec 64) (M : Memory) (t : List TraceEvent) (s : State) : State :=
  { ret v M s with trace := t }

theorem retT_x0 (v : BitVec 64) (M : Memory) (t : List TraceEvent) (s : State) :
    (retT v M t s).readReg64 .x0 = v := ret_x0 v M s

theorem retT_outcome {α : Type} {spec : Spec α} {x : α} {R : SepProp} {s0 : State} {v : BitVec 64}
    {M : Memory} {t : List TraceEvent} (hrun : s0.status = .Running) (hk : s0.mem.KeepsFrozen M)
    (hp : M ⊨ spec.post x s0 (retT v M t s0) ∗ R) :
    s0.mem.KeepsFrozen (retT v M t s0).mem ∧ (retT v M t s0).symtab = s0.symtab ∧
      SubroutineOutcome spec x R s0 (retT v M t s0) :=
  ⟨hk, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩,
    ⟨rfl, Hk.rd_ne s0 _ 19#5 (by decide), Hk.rd_ne s0 _ 20#5 (by decide),
      Hk.rd_ne s0 _ 21#5 (by decide), Hk.rd_ne s0 _ 22#5 (by decide),
      Hk.rd_ne s0 _ 23#5 (by decide), Hk.rd_ne s0 _ 24#5 (by decide),
      Hk.rd_ne s0 _ 25#5 (by decide), Hk.rd_ne s0 _ 26#5 (by decide),
      Hk.rd_ne s0 _ 27#5 (by decide), Hk.rd_ne s0 _ 28#5 (by decide),
      Hk.rd_ne s0 _ 29#5 (by decide), rfl⟩, hp⟩⟩

theorem pure_frame {m : Memory} {P R : SepProp} {φ : Prop} (hφ : φ) (h : m ⊨ P ∗ R) :
    m ⊨ (⌜φ⌝ : SepProp) ∗ R := by
  obtain ⟨_, hh, hm⟩ := SepProp.satisfies_iff.mp h
  obtain ⟨_, h₂, hd, rfl, _, hr⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.satisfies_iff.mpr ⟨h₂, pure_sepConj_holds.mpr ⟨hφ, hr⟩,
    Heap.Matches.of_union_right hd hm⟩

/-- Ending the process for lack of memory, allowed when `φ` holds. -/
theorem oomWhen_outcome {α : Type} {spec : Spec α} {x : α} {R : SepProp} {s0 : State} {φ : Prop}
    (ho : spec.onOom x s0 (oom s0) = ⌜φ⌝) (hφ : φ) (hpre : s0.mem ⊨ spec.pre x s0 ∗ R) :
    s0.mem.KeepsFrozen (oom s0).mem ∧ (oom s0).symtab = s0.symtab ∧
      SubroutineOutcome spec x R s0 (oom s0) :=
  ⟨keeps_refl _, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, by rw [ho]; exact pure_frame hφ hpre⟩))⟩

end AeadNoLeaksNonvac.Gen

namespace AeadNoLeaksNonvac

open Arm64

/-! ## The user address space -/

theorem within_bytes {a : BitVec 64} {bs : List (BitVec 8)} (hr : a.toNat + bs.length ≤ 2 ^ 48) :
    (a ↦ₛ bs) ⊢ UserSpace.within (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨-, -, hmap, hp⟩ := bytes_shape hh
  refine ⟨hh, fun y hy => ?_⟩
  rcases hy with hy | hy
  · have hin : (y - a).toNat < bs.length := by
      apply Classical.byContradiction; intro hc
      rw [hp y (by omega)] at hy; cases hy
    unfold UserSpace.Addr
    have e : y = a + (y - a) := by bv_omega
    rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hmap] at hy; cases hy

theorem within_sep (P Q : SepProp) :
    (UserSpace.within P ∗ UserSpace.within Q) ⊢ UserSpace.within (P ∗ Q) := by
  intro h hh
  obtain ⟨h1, h2, hd, rfl, ⟨hp, ok1⟩, ⟨hq, ok2⟩⟩ := SepProp.holds_sepConj_iff.mp hh
  refine ⟨SepProp.holds_sepConj_iff.mpr ⟨h1, h2, hd, rfl, hp, hq⟩, fun y hy => ?_⟩
  simp only [Heap.union] at hy
  cases e1 : h1.phys y with
  | some c => exact ok1 y (Or.inl (by rw [e1]; rfl))
  | none =>
    rw [e1] at hy
    cases e2 : h1.mapped y with
    | true => exact ok1 y (Or.inr e2)
    | false =>
      rw [e2] at hy
      simp only [Bool.false_or] at hy
      exact ok2 y hy

/-! ## Zero slices -/

theorem zeros_split (a : BitVec 64) (k l : Nat) :
    (a ↦ₛ List.replicate (k + l) 0#8) =
      (a ↦ₛ List.replicate k 0#8) ∗ ((a + BitVec.ofNat 64 k) ↦ₛ List.replicate l 0#8) := by
  rw [← List.replicate_append_replicate, pointsToBytes_append, List.length_replicate]

theorem unpack64_zero : unpack64 0#64 = List.replicate 8 0#8 := by decide

theorem zeros8_eq (a : BitVec 64) : (a ↦ₛ List.replicate 8 0#8) = (a ↦₆₄ 0#64) := by
  rw [pointsTo64_eq_bytes, unpack64_zero]

/-- Dropping the first conjunct. -/
theorem Satisfies.drop_first {m : Memory} {P F : SepProp} (h : m ⊨ P ∗ F) : m ⊨ F := by
  have h1 : m ⊨ emp ∗ (P ∗ F) := by rw [emp_sepConj]; exact h
  have h2 := Satisfies.drop_mid h1
  rwa [emp_sepConj] at h2

end AeadNoLeaksNonvac
end

section
/-! # Allocator events: decoding round trip, logs of extended traces, live blocks

`AllocEv.ofTrace` inverts `AllocEv.toTrace` (for a `malloc` event whose size is below `2^64`), so
appending an event's trace record appends the event to the allocation log. A block live after a log
was handed out by one of its `malloc` events. -/

set_option autoImplicit false

open Arm64

namespace AeadNoLeaksNonvac

open Libc.AllocLog

/-! ## Little-endian bytes -/

@[simp] theorem le64_length (v : BitVec 64) : (le64 v).length = 8 := rfl

/-! ## Decoding events -/

theorem allocLog_nil : allocLog [] = [] := rfl

/-! ## Live blocks -/

/-- The step of `liveAfter`. -/
def liveStep (live : BitVec 64 → Option Nat) : AllocEv → BitVec 64 → Option Nat
  | .malloc p n => fun q => if q = p then some n else live q
  | .free p _ => fun q => if q = p then none else live q

theorem liveAfter_eq (L : List AllocEv) : liveAfter L = L.foldl liveStep (fun _ => none) := by
  unfold liveAfter
  congr 1

theorem foldl_liveStep_some : ∀ (L : List AllocEv) (init : BitVec 64 → Option Nat) (p : BitVec 64)
    (k : Nat), L.foldl liveStep init p = some k → init p = some k ∨ AllocEv.malloc p k ∈ L
  | [], _, _, _, h => Or.inl h
  | e :: L, init, p, k, h => by
    rw [List.foldl_cons] at h
    rcases foldl_liveStep_some L _ p k h with h1 | h1
    · cases e with
      | malloc q n =>
        simp only [liveStep] at h1
        by_cases hq : p = q
        · subst hq; simp at h1; subst h1; exact Or.inr List.mem_cons_self
        · rw [if_neg hq] at h1; exact Or.inl h1
      | free q bs =>
        simp only [liveStep] at h1
        by_cases hq : p = q
        · rw [if_pos hq] at h1; cases h1
        · rw [if_neg hq] at h1; exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- A block live after a log was handed out by one of its `malloc` events. -/
theorem liveAfter_some {L : List AllocEv} {p : BitVec 64} {k : Nat} (h : liveAfter L p = some k) :
    AllocEv.malloc p k ∈ L := by
  rw [liveAfter_eq] at h
  rcases foldl_liveStep_some L _ p k h with h | h
  · cases h
  · exact h

end AeadNoLeaksNonvac
end

section
/-! # A bump allocator meeting the allocator-v2 contracts

`A`: a cursor cell at `curA` holds the number of arena bytes handed out so far, `used L` for the
log `L`; the pool owns the cursor and the arena's tail `[arenaA + used L, arenaA + cap)`, all zero.
A request for `n ≥ 1` bytes takes a chunk of `16 + roundUp16 n` bytes at the cursor: an 8-byte
header holding `n` (owned by the block's token `live p n`, 16 bytes below `p`), 8 unused bytes, then
the block. `free(p)` reads the size from the header and the block's bytes, appends the `libc.free`
event, and returns nothing to the arena. `fits L n` is `used L + 16 + roundUp16 n ≤ cap`. -/

set_option autoImplicit false

open Arm64 ProofLib VerifiedLibraries.Musl Libc.AllocLog

namespace AeadNoLeaksNonvac

open Gen

def curA : BitVec 64 := 0x210000#64
def arenaA : BitVec 64 := 0x1000000#64
def cap : Nat := 2 ^ 20

/-- `n` rounded up to a multiple of 16. -/
def sz (n : Nat) : Nat := (n + 15) / 16 * 16

/-- The arena bytes a request for `n` bytes takes: a 16-byte header and the rounded block. -/
def chunk (n : Nat) : Nat := 16 + sz n

/-- The arena bytes handed out by the `malloc` events of a log. -/
def used : List AllocEv → Nat
  | [] => 0
  | .malloc _ n :: L => chunk n + used L
  | .free _ _ :: L => used L

theorem used_append (L L' : List AllocEv) : used (L ++ L') = used L + used L' := by
  induction L with
  | nil => simp [used]
  | cons e L ih => cases e <;> simp only [used, List.cons_append, ih] <;> omega

theorem used_malloc (p : BitVec 64) (n : Nat) : used [.malloc p n] = chunk n := rfl
theorem used_free (p : BitVec 64) (bs : List (BitVec 8)) : used [.free p bs] = 0 := rfl

theorem used_mod (L : List AllocEv) : used L % 16 = 0 := by
  induction L with
  | nil => rfl
  | cons e L ih => cases e <;> simp only [used, chunk, sz] <;> omega

/-- Every `malloc` event of the log lies below the cursor. -/
def Wf (L : List AllocEv) : Prop :=
  ∀ q k, AllocEv.malloc q k ∈ L → q.toNat < arenaA.toNat + used L

def poolP (L : List AllocEv) : SepProp :=
  ⌜Wf L ∧ used L ≤ cap⌝ ∗ ((curA ↦₆₄ BitVec.ofNat 64 (used L)) ∗
    ((arenaA + BitVec.ofNat 64 (used L)) ↦ₛ List.replicate (cap - used L) 0#8))

/-- The token of a live block: the size header, 16 bytes below the block. -/
def liveP (p : BitVec 64) (n : Nat) : SepProp :=
  ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ ((p - 16#64) ↦₆₄ BitVec.ofNat 64 n)

theorem liveP_noWrap (p : BitVec 64) (n : Nat) : liveP p n ⊢ ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ liveP p n := by
  intro h hh
  exact pure_sepConj_holds.mpr ⟨(pure_sepConj_holds.mp hh).1, hh⟩

/-- The bump allocator. -/
def A : Libc.AllocLog.Allocator where
  pool := poolP
  live := liveP
  noWrap := liveP_noWrap
  fits L n := used L + chunk n ≤ cap

/-! ## The pool -/

theorem pool_facts {m : Memory} {L : List AllocEv} {F : SepProp} (hs : m ⊨ poolP L ∗ F) :
    Wf L ∧ used L ≤ cap ∧ m.read64 curA = BitVec.ofNat 64 (used L) := by
  unfold poolP at hs
  rw [sepConj_assoc] at hs
  obtain ⟨⟨hw, hc⟩, hs'⟩ := sat_pure_sep.mp hs
  rw [sepConj_assoc] at hs'
  exact ⟨hw, hc, (sat64_read hs').1⟩

theorem cur_toNat {L : List AllocEv} (hc : used L ≤ cap) :
    (BitVec.ofNat 64 (used L)).toNat = used L := by
  rw [BitVec.toNat_ofNat]; unfold cap at hc; omega

theorem poolP_free (L : List AllocEv) (p : BitVec 64) (bs : List (BitVec 8)) :
    poolP (L ++ [.free p bs]) = poolP L := by
  have hu : used (L ++ [.free p bs]) = used L := by rw [used_append, used_free]; rfl
  have hw : Wf (L ++ [.free p bs]) ↔ Wf L := by
    unfold Wf; rw [hu]
    constructor
    · intro h q k hm; exact h q k (List.mem_append_left _ hm)
    · intro h q k hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h q k hm
      · simp at hm
  unfold poolP; rw [hu, hw]

theorem pool_intro {L : List AllocEv} (hw : Wf L) (hc : used L ≤ cap) :
    ((curA ↦₆₄ BitVec.ofNat 64 (used L)) ∗
      ((arenaA + BitVec.ofNat 64 (used L)) ↦ₛ List.replicate (cap - used L) 0#8)) ⊢ poolP L := by
  unfold poolP; rw [pure_sepConj_eq _ ⟨hw, hc⟩]; exact Entails.refl _

theorem block_intro {p : BitVec 64} {bs : List (BitVec 8)} (h0 : p ≠ 0#64 ∧ p.toNat % 16 = 0)
    (hr1 : (p - 16#64).toNat + 8 ≤ 2 ^ 48) (hr2 : p.toNat + bs.length ≤ 2 ^ 48)
    (hw : p.toNat + bs.length ≤ 2 ^ 64) :
    (((p - 16#64) ↦₆₄ BitVec.ofNat 64 bs.length) ∗ (p ↦ₛ bs)) ⊢ blockWith A p bs := by
  show _ ⊢ ⌜p ≠ 0#64 ∧ p.toNat % Libc.mallocAlign = 0⌝ ∗ UserSpace.within (liveP p bs.length ∗ (p ↦ₛ bs))
  unfold liveP
  rw [pure_sepConj_eq _ hw]
  intro h hh
  refine pure_sepConj_holds.mpr ⟨h0, within_sep _ _ h ?_⟩
  obtain ⟨h1, h2, hd, rfl, hx, hy⟩ := SepProp.holds_sepConj_iff.mp hh
  refine SepProp.holds_sepConj_iff.mpr ⟨h1, h2, hd, rfl, ?_, within_bytes hr2 h2 hy⟩
  rw [pointsTo64_eq_bytes] at hx ⊢
  exact within_bytes (by simpa using hr1) h1 hx

theorem sat_sep_mono2 {m : Memory} {P P' Q Q' F : SepProp} (hs : m ⊨ P ∗ (Q ∗ F)) (h1 : P ⊢ P')
    (h2 : Q ⊢ Q') : m ⊨ P' ∗ (Q' ∗ F) :=
  Satisfies.mono (sepConj_mono h1 (sepConj_mono h2 (Entails.refl F))) hs

/-! ## The allocation step -/

/-- The arena chunk at offset `u`; its block starts 16 bytes in. -/
def blockAt (u : BitVec 64) : BitVec 64 := arenaA + u + 16#64

/-- The memory after an allocation of `n` bytes with the cursor at `u`. -/
def allocMem (m : Memory) (u : BitVec 64) (n : Nat) : Memory :=
  (m.write64 (arenaA + u) (BitVec.ofNat 64 n)).write64 curA (u + BitVec.ofNat 64 (chunk n))

theorem blockAt_toNat {u : Nat} (hu : u ≤ cap) :
    (blockAt (BitVec.ofNat 64 u)).toNat = arenaA.toNat + u + 16 := by
  unfold blockAt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold cap at hu; unfold arenaA; simp; omega

theorem wf_malloc {L : List AllocEv} {n : Nat} (hn : 1 ≤ n) (hw : Wf L) (hc : used L ≤ cap) :
    Wf (L ++ [.malloc (blockAt (BitVec.ofNat 64 (used L))) n]) := by
  intro q k hm
  rw [used_append, used_malloc]
  rcases List.mem_append.mp hm with hm | hm
  · have := hw q k hm; omega
  · simp only [List.mem_singleton, AllocEv.malloc.injEq] at hm
    rw [hm.1, blockAt_toNat hc]
    unfold chunk sz; omega

theorem fresh {L : List AllocEv} (hw : Wf L) (hc : used L ≤ cap) :
    liveAfter L (blockAt (BitVec.ofNat 64 (used L))) = none := by
  cases h : liveAfter L (blockAt (BitVec.ofNat 64 (used L))) with
  | none => rfl
  | some k =>
    have := hw _ _ (liveAfter_some h)
    rw [blockAt_toNat hc] at this
    omega

theorem alloc_mem {m : Memory} {L : List AllocEv} {F : SepProp} {n : Nat} (hn : 1 ≤ n)
    (hs : m ⊨ poolP L ∗ F) (hfit : used L + chunk n ≤ cap) :
    m.KeepsFrozen (allocMem m (BitVec.ofNat 64 (used L)) n) ∧
      allocMem m (BitVec.ofNat 64 (used L)) n ⊨
        poolP (L ++ [.malloc (blockAt (BitVec.ofNat 64 (used L))) n]) ∗
          (blockWith A (blockAt (BitVec.ofNat 64 (used L))) (List.replicate n 0#8) ∗ F) := by
  obtain ⟨hw, hc, -⟩ := pool_facts hs
  generalize hu : used L = u at hw hc hfit
  have hs0 : m ⊨ poolP L ∗ F := hs
  unfold poolP at hs0
  rw [hu, sepConj_assoc] at hs0
  have hs1 := (sat_pure_sep.mp hs0).2
  rw [sepConj_assoc] at hs1
  -- carve the chunk out of the tail
  have e1 : cap - u = 8 + (8 + (n + ((sz n - n) + (cap - (u + chunk n))))) := by
    unfold chunk sz at *; omega
  rw [e1, zeros_split, zeros_split, zeros_split, zeros_split, zeros8_eq] at hs1
  generalize hc0 : arenaA + BitVec.ofNat 64 u = c at hs1
  have ep : c + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = blockAt (BitVec.ofNat 64 u) := by
    rw [← hc0]; unfold blockAt; bv_omega
  have et : c + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 n +
      BitVec.ofNat 64 (sz n - n) = arenaA + BitVec.ofNat 64 (u + chunk n) := by
    rw [← hc0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold arenaA chunk sz cap at *; simp; omega
  rw [et, ep] at hs1
  have hp16 : blockAt (BitVec.ofNat 64 u) - 16#64 = c := by rw [← ep]; bv_omega
  generalize hpdef : blockAt (BitVec.ofNat 64 u) = p at hs1 hp16 ⊢
  have hs2 : m ⊨ (c ↦₆₄ 0#64) ∗ ((curA ↦₆₄ BitVec.ofNat 64 u) ∗ ((p ↦ₛ List.replicate n 0#8) ∗
      (((arenaA + BitVec.ofNat 64 (u + chunk n)) ↦ₛ List.replicate (cap - (u + chunk n)) 0#8) ∗
      (((c + 8#64) ↦ₛ List.replicate 8 0#8) ∗ (((p + BitVec.ofNat 64 n) ↦ₛ
        List.replicate (sz n - n) 0#8) ∗ F))))) := Satisfies.of_eq hs1
  obtain ⟨k1, hs3⟩ := sat_write64 hs2 (BitVec.ofNat 64 n)
  have hs4 := Satisfies.of_eq (Q := (curA ↦₆₄ BitVec.ofNat 64 u) ∗ ((c ↦₆₄ BitVec.ofNat 64 n) ∗
      ((p ↦ₛ List.replicate n 0#8) ∗
      (((arenaA + BitVec.ofNat 64 (u + chunk n)) ↦ₛ List.replicate (cap - (u + chunk n)) 0#8) ∗
      (((c + 8#64) ↦ₛ List.replicate 8 0#8) ∗ (((p + BitVec.ofNat 64 n) ↦ₛ
        List.replicate (sz n - n) 0#8) ∗ F)))))) hs3
  obtain ⟨k2, hs5⟩ := sat_write64 hs4 (BitVec.ofNat 64 u + BitVec.ofNat 64 (chunk n))
  have hM : allocMem m (BitVec.ofNat 64 u) n = ((m.write64 c (BitVec.ofNat 64 n)).write64 curA
      (BitVec.ofNat 64 u + BitVec.ofNat 64 (chunk n))) := by
    unfold allocMem; rw [hc0]
  rw [hM]
  refine ⟨keeps_trans k1 k2, ?_⟩
  have eU : BitVec.ofNat 64 u + BitVec.ofNat 64 (chunk n) = BitVec.ofNat 64 (u + chunk n) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hL' : used (L ++ [.malloc p n]) = u + chunk n := by rw [used_append, used_malloc, hu]
  rw [eU, ← hL'] at hs5 ⊢
  have hs6 : _ ⊨ (((curA ↦₆₄ BitVec.ofNat 64 (used (L ++ [.malloc p n]))) ∗
      ((arenaA + BitVec.ofNat 64 (used (L ++ [.malloc p n]))) ↦ₛ
        List.replicate (cap - used (L ++ [.malloc p n])) 0#8)) ∗
      (((c ↦₆₄ BitVec.ofNat 64 n) ∗ (p ↦ₛ List.replicate n 0#8)))) ∗
      ((((c + 8#64) ↦ₛ List.replicate 8 0#8) ∗ ((p + BitVec.ofNat 64 n) ↦ₛ
        List.replicate (sz n - n) 0#8)) ∗ F) := Satisfies.of_eq hs5
  have hs7 : _ ⊨ ((curA ↦₆₄ BitVec.ofNat 64 (used (L ++ [.malloc p n]))) ∗
      ((arenaA + BitVec.ofNat 64 (used (L ++ [.malloc p n]))) ↦ₛ
        List.replicate (cap - used (L ++ [.malloc p n])) 0#8)) ∗
      (((c ↦₆₄ BitVec.ofNat 64 n) ∗ (p ↦ₛ List.replicate n 0#8)) ∗ F) :=
    Satisfies.of_eq (Satisfies.drop_mid hs6) (sepConj_assoc _ _ _)
  have hpn : p.toNat = arenaA.toNat + u + 16 := by rw [← hpdef]; exact blockAt_toNat hc
  have hwf : Wf (L ++ [.malloc p n]) := by
    have := wf_malloc hn hw (hu ▸ hc); rw [hu, hpdef] at this; exact this
  refine sat_sep_mono2 hs7 (pool_intro hwf (by rw [hL']; exact hfit)) ?_
  have hlen : (List.replicate n 0#8).length = n := List.length_replicate
  rw [← hp16]
  have hb := block_intro (p := p) (bs := List.replicate n 0#8) ?_ ?_ ?_ ?_
  · rw [hlen] at hb; exact hb
  · refine ⟨fun h => ?_, ?_⟩
    · have := congrArg BitVec.toNat h; rw [hpn] at this; simp at this
    · rw [hpn]; have := used_mod L; rw [hu] at this; unfold arenaA; simp; omega
  · rw [hp16, ← hc0]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold arenaA cap at *; simp; omega
  · rw [hlen, hpn]; unfold arenaA cap chunk sz at *; simp; omega
  · rw [hlen, hpn]; unfold arenaA cap chunk sz at *; simp; omega

/-! ## The hooks -/

/-- Allocate `n` bytes: write the header, bump the cursor, append `malloc p n`, return `p`. -/
def allocate (n : Nat) (s : State) : State :=
  let u := s.mem.read64 curA
  retT (blockAt u) (allocMem s.mem u n) (s.trace ++ [(AllocEv.malloc (blockAt u) n).toTrace]) s

/-- `malloc(n)`: `NULL` for `n = 0`; a block when it fits; otherwise out of memory. -/
def hookMalloc (s : State) : State :=
  let n := (s.readReg64 .x0).toNat
  if n = 0 then ret 0#64 s.mem s
  else if (s.mem.read64 curA).toNat + chunk n ≤ cap then allocate n s
  else oom s

/-- `calloc(m, k)`: as `malloc(m * k)`; the arena's bytes are zero. -/
def hookCalloc (s : State) : State :=
  let n := (s.readReg64 .x0).toNat * (s.readReg64 .x1).toNat
  if n = 0 then ret 0#64 s.mem s
  else if (s.mem.read64 curA).toNat + chunk n ≤ cap then allocate n s
  else oom s

/-- `free(p)`: for `p ≠ 0`, read the size from the header and the block's bytes, and append
`free p bs`. Nothing returns to the arena. -/
def hookFree (s : State) : State :=
  let p := s.readReg64 .x0
  if p = 0#64 then ret 0#64 s.mem s
  else
    let bs := s.mem.readBytes p (s.mem.read64 (p - 16#64)).toNat
    retT 0#64 s.mem (s.trace ++ [(AllocEv.free p bs).toTrace]) s

/-- The allocation step of a hook, from the pool of the log of the trace. -/
theorem allocate_ok {s : State} {L : List AllocEv} {F : SepProp} {n : Nat} (hn : 1 ≤ n)
    (hs : s.mem ⊨ poolP L ∗ F) (hfit : used L + chunk n ≤ cap) :
    allocate n s = retT (blockAt (BitVec.ofNat 64 (used L))) (allocMem s.mem (BitVec.ofNat 64 (used L)) n)
        (s.trace ++ [(AllocEv.malloc (blockAt (BitVec.ofNat 64 (used L))) n).toTrace]) s ∧
      s.mem.KeepsFrozen (allocMem s.mem (BitVec.ofNat 64 (used L)) n) ∧
      liveAfter L (blockAt (BitVec.ofNat 64 (used L))) = none ∧
      blockAt (BitVec.ofNat 64 (used L)) ≠ 0#64 ∧
      allocMem s.mem (BitVec.ofNat 64 (used L)) n ⊨
        poolP (L ++ [.malloc (blockAt (BitVec.ofNat 64 (used L))) n]) ∗
          (blockWith A (blockAt (BitVec.ofNat 64 (used L))) (List.replicate n 0#8) ∗ F) := by
  obtain ⟨hw, hc, hcur⟩ := pool_facts hs
  obtain ⟨hk, hm⟩ := alloc_mem hn hs hfit
  refine ⟨by unfold allocate; rw [hcur], hk, fresh hw hc, fun h => ?_, hm⟩
  have := congrArg BitVec.toNat h
  rw [blockAt_toNat hc] at this; simp at this

theorem fits_iff {m : Memory} {L : List AllocEv} {F : SepProp} (hs : m ⊨ poolP L ∗ F) (n : Nat) :
    (m.read64 curA).toNat + chunk n ≤ cap ↔ A.fits L n := by
  obtain ⟨-, hc, hcur⟩ := pool_facts hs
  rw [hcur, cur_toNat hc]; rfl

theorem hookMalloc_ok (ea : BitVec 64) : HookOk hookMalloc (Libc.AllocLog.mallocSpec A ea) := by
  rintro ⟨n, e, tr⟩ R s0 hrun hpre _
  have hpre' : s0.mem ⊨ (cExtern (fun (g : Nat × BitVec 32 × List TraceEvent) s =>
      (s.readReg64 .x0).toNat = g.1 ∧ s.trace = g.2.2)
      (fun g => A.pool (allocLog g.2.2) ∗ Glibc.errnoAt ea g.2.1)
      (fun _ _ => (emp : SepProp))).pre (n, e, tr) s0 ∗ R := hpre
  obtain ⟨⟨hx0, htr⟩, hs⟩ := cExtern_pre hpre'
  have hs' : s0.mem ⊨ poolP (allocLog tr) ∗ (Glibc.errnoAt ea e ∗ (stackAt s0.sp externStack ∗ R)) :=
    Satisfies.of_eq hs (sepConj_assoc _ _ _)
  by_cases h0 : n = 0
  · have hh : hookMalloc s0 = ret 0#64 s0.mem s0 := by
      unfold hookMalloc; rw [hx0, if_pos h0]
    rw [hh]
    refine ret_outcome hrun (keeps_refl _) ?_
    show _ ⊨ ((if (ret 0#64 s0.mem s0).readReg64 .x0 = 0#64 then _ else _) ∗ _) ∗ R
    rw [ret_x0, if_pos rfl]
    have h1 : s0.mem ⊨ Glibc.errnoAt ea e ∗ (A.pool (allocLog tr) ∗ (stackAt s0.sp externStack ∗ R)) :=
      Satisfies.of_eq hs
    have h2 := sat_ex_intro (P := fun e' : BitVec 32 => ⌜n ≠ 0 → e' ≠ 0#32⌝ ∗ Glibc.errnoAt ea e') e
      (sat_pure_intro (fun h => absurd h0 h) h1)
    have h3 := sat_pure_intro (φ := (ret 0#64 s0.mem s0).trace = tr ∧ (n = 0 ∨ ¬ A.fits (allocLog tr) n))
      ⟨htr, Or.inl h0⟩ (Satisfies.of_eq (Q := A.pool (allocLog tr) ∗ ((∃∗ e' : BitVec 32,
        ⌜n ≠ 0 → e' ≠ 0#32⌝ ∗ Glibc.errnoAt ea e') ∗ (stackAt s0.sp externStack ∗ R))) h2)
    exact Satisfies.of_eq h3
  · by_cases hf : A.fits (allocLog tr) n
    · obtain ⟨ha, hk, hfr, hne, hm⟩ := allocate_ok (by omega) hs' hf
      have hh : hookMalloc s0 = allocate n s0 := by
        unfold hookMalloc; rw [hx0, if_neg h0, if_pos ((fits_iff hs' n).mpr hf)]
      rw [hh, ha]
      refine retT_outcome hrun hk ?_
      show _ ⊨ ((if (retT _ _ _ s0).readReg64 .x0 = 0#64 then _ else _) ∗ _) ∗ R
      rw [retT_x0, if_neg hne]
      generalize blockAt (BitVec.ofNat 64 (used (allocLog tr))) = p at hm hfr ⊢
      replace hm : _ ⊨ A.pool (allocLog tr ++ [.malloc p n]) ∗ (blockWith A p (List.replicate n 0#8) ∗
          (Glibc.errnoAt ea e ∗ (stackAt s0.sp externStack ∗ R))) := hm
      have hb : _ ⊨ block A p n ∗ (A.pool (allocLog tr ++ [.malloc p n]) ∗
            (Glibc.errnoAt ea e ∗ (stackAt s0.sp externStack ∗ R))) :=
        sat_ex_intro (P := fun bs : List (BitVec 8) => ⌜bs.length = n⌝ ∗ blockWith A p bs)
        (List.replicate n 0#8) (sat_pure_intro (by simp) (Satisfies.of_eq (Q :=
          blockWith A p (List.replicate n 0#8) ∗ (A.pool (allocLog tr ++ [.malloc p n]) ∗
            (Glibc.errnoAt ea e ∗ (stackAt s0.sp externStack ∗ R)))) hm))
      have he : _ ⊨ Libc.errnoAny ea ∗ (block A p n ∗
          (A.pool (allocLog tr ++ [.malloc p n]) ∗ (stackAt s0.sp externStack ∗ R))) :=
        sat_ex_intro (P := fun e' : BitVec 32 => Glibc.errnoAt ea e') e
        (Satisfies.of_eq (Q := Glibc.errnoAt ea e ∗ (block A p n ∗
          (A.pool (allocLog tr ++ [.malloc p n]) ∗ (stackAt s0.sp externStack ∗ R)))) hb)
      have hp := sat_pure_intro (φ := (retT p (allocMem s0.mem (BitVec.ofNat 64 (used (allocLog tr))) n)
          (s0.trace ++ [(AllocEv.malloc p n).toTrace]) s0).trace = tr ++ [(AllocEv.malloc p n).toTrace] ∧
          liveAfter (allocLog tr) p = none) ⟨by rw [show s0.trace = tr from htr]; rfl, hfr⟩
        (Satisfies.of_eq (Q := A.pool (allocLog tr ++ [.malloc p n]) ∗ ((block A p n ∗ Libc.errnoAny ea) ∗
          (stackAt s0.sp externStack ∗ R))) he)
      exact Satisfies.of_eq hp
    · have hh : hookMalloc s0 = oom s0 := by
        unfold hookMalloc; rw [hx0, if_neg h0, if_neg (mt (fits_iff hs' n).mp hf)]
      rw [hh]
      exact oomWhen_outcome rfl hf hpre

theorem hookCalloc_ok (ea : BitVec 64) : HookOk hookCalloc (Libc.AllocLog.callocSpec A ea) := by
  rintro ⟨a, b, e, tr⟩ R s0 hrun hpre _
  have hpre' : s0.mem ⊨ (cExtern (fun (g : Nat × Nat × BitVec 32 × List TraceEvent) s =>
      (s.readReg64 .x0).toNat = g.1 ∧ (s.readReg64 .x1).toNat = g.2.1 ∧ s.trace = g.2.2.2)
      (fun g => A.pool (allocLog g.2.2.2) ∗ Glibc.errnoAt ea g.2.2.1)
      (fun _ _ => (emp : SepProp))).pre (a, b, e, tr) s0 ∗ R := hpre
  obtain ⟨⟨hx0, hx1, htr⟩, hs⟩ := cExtern_pre hpre'
  have hs' : s0.mem ⊨ poolP (allocLog tr) ∗ (Glibc.errnoAt ea e ∗ (stackAt s0.sp externStack ∗ R)) :=
    Satisfies.of_eq hs (sepConj_assoc _ _ _)
  have hdef : hookCalloc s0 = if a * b = 0 then ret 0#64 s0.mem s0
      else if (s0.mem.read64 curA).toNat + chunk (a * b) ≤ cap then allocate (a * b) s0
      else oom s0 := by
    unfold hookCalloc; rw [hx0, hx1]
  by_cases h0 : a * b = 0
  · rw [hdef, if_pos h0]
    refine ret_outcome hrun (keeps_refl _) ?_
    show _ ⊨ ((if (ret 0#64 s0.mem s0).readReg64 .x0 = 0#64 then _ else _) ∗ _) ∗ R
    rw [ret_x0, if_pos rfl]
    have h1 : s0.mem ⊨ Glibc.errnoAt ea e ∗ (A.pool (allocLog tr) ∗ (stackAt s0.sp externStack ∗ R)) :=
      Satisfies.of_eq hs
    have h2 := sat_ex_intro (P := fun e' : BitVec 32 =>
        ⌜(a * b ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ a * b → e' = Libc.ENOMEM)⌝ ∗ Glibc.errnoAt ea e') e
      (sat_pure_intro ⟨fun h => absurd h0 h, fun h => by rw [h0] at h; exact absurd h (by decide)⟩ h1)
    have h3 := sat_pure_intro (φ := (ret 0#64 s0.mem s0).trace = tr ∧
        (a * b = 0 ∨ 2 ^ 64 ≤ a * b ∨ ¬ A.fits (allocLog tr) (a * b)))
      ⟨htr, Or.inl h0⟩ (Satisfies.of_eq (Q := A.pool (allocLog tr) ∗ ((∃∗ e' : BitVec 32,
        ⌜(a * b ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ a * b → e' = Libc.ENOMEM)⌝ ∗ Glibc.errnoAt ea e') ∗
          (stackAt s0.sp externStack ∗ R))) h2)
    exact Satisfies.of_eq h3
  · rw [hdef, if_neg h0]
    by_cases hf : A.fits (allocLog tr) (a * b)
    · rw [if_pos ((fits_iff hs' _).mpr hf)]
      have hlt : a * b < 2 ^ 64 := by
        have : used (allocLog tr) + chunk (a * b) ≤ cap := hf
        unfold chunk sz cap at this; omega
      obtain ⟨ha, hk, hfr, hne, hm⟩ := allocate_ok (Nat.one_le_iff_ne_zero.mpr h0) hs' hf
      rw [ha]
      refine retT_outcome hrun hk ?_
      show _ ⊨ ((if (retT _ _ _ s0).readReg64 .x0 = 0#64 then _ else _) ∗ _) ∗ R
      rw [retT_x0, if_neg hne]
      generalize a * b = n at h0 hf hlt hm hfr ⊢
      generalize blockAt (BitVec.ofNat 64 (used (allocLog tr))) = p at hm hfr ⊢
      replace hm : _ ⊨ A.pool (allocLog tr ++ [.malloc p n]) ∗ (blockWith A p (List.replicate n 0#8) ∗
          (Glibc.errnoAt ea e ∗ (stackAt s0.sp externStack ∗ R))) := hm
      have he : _ ⊨ Libc.errnoAny ea ∗ (blockWith A p (List.replicate n 0#8) ∗
          (A.pool (allocLog tr ++ [.malloc p n]) ∗ (stackAt s0.sp externStack ∗ R))) :=
        sat_ex_intro (P := fun e' : BitVec 32 => Glibc.errnoAt ea e') e
        (Satisfies.of_eq (Q := Glibc.errnoAt ea e ∗ (blockWith A p (List.replicate n 0#8) ∗
          (A.pool (allocLog tr ++ [.malloc p n]) ∗ (stackAt s0.sp externStack ∗ R)))) hm)
      have hp := sat_pure_intro (φ := n < 2 ^ 64 ∧
          (retT p (allocMem s0.mem (BitVec.ofNat 64 (used (allocLog tr))) n)
          (s0.trace ++ [(AllocEv.malloc p n).toTrace]) s0).trace = tr ++ [(AllocEv.malloc p n).toTrace] ∧
          liveAfter (allocLog tr) p = none) ⟨hlt, by rw [show s0.trace = tr from htr]; rfl, hfr⟩
        (Satisfies.of_eq (Q := A.pool (allocLog tr ++ [.malloc p n]) ∗
          ((blockWith A p (List.replicate n 0#8) ∗ Libc.errnoAny ea) ∗
          (stackAt s0.sp externStack ∗ R))) he)
      exact Satisfies.of_eq hp
    · rw [if_neg (mt (fits_iff hs' _).mp hf)]
      exact oomWhen_outcome rfl hf hpre

theorem hookFree_ok : HookOk hookFree (Libc.AllocLog.freeSpec A) := by
  rintro ⟨p, bs, tr⟩ R s0 hrun hpre _
  obtain ⟨⟨hx0, htr⟩, hs⟩ := cExtern_pre hpre
  by_cases h0 : p = 0#64
  · have hh : hookFree s0 = ret 0#64 s0.mem s0 := by
      unfold hookFree; rw [hx0, if_pos h0]
    rw [hh]
    refine ret_outcome hrun (keeps_refl _) ?_
    show _ ⊨ ((if p = 0#64 then _ else _) ∗ _) ∗ R
    rw [if_pos h0]
    replace hs : s0.mem ⊨ (A.pool (allocLog tr) ∗ (if p = 0#64 then emp else
      A.live p bs.length ∗ (p ↦ₛ bs))) ∗ (stackAt s0.sp externStack ∗ R) := hs
    rw [if_pos h0, sepConj_emp] at hs
    exact Satisfies.of_eq (sat_pure_intro (φ := (ret 0#64 s0.mem s0).trace = tr) htr hs)
  · replace hs : s0.mem ⊨ (A.pool (allocLog tr) ∗ (if p = 0#64 then emp else
      A.live p bs.length ∗ (p ↦ₛ bs))) ∗ (stackAt s0.sp externStack ∗ R) := hs
    rw [if_neg h0] at hs
    replace hs : s0.mem ⊨ ⌜p.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (((p - 16#64) ↦₆₄ BitVec.ofNat 64 bs.length) ∗
      ((p ↦ₛ bs) ∗ (A.pool (allocLog tr) ∗ (stackAt s0.sp externStack ∗ R)))) := by
      have h : s0.mem ⊨ (A.pool (allocLog tr) ∗ ((⌜p.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ((p - 16#64) ↦₆₄ BitVec.ofNat 64 bs.length)) ∗ (p ↦ₛ bs))) ∗
          (stackAt s0.sp externStack ∗ R) := hs
      exact Satisfies.of_eq h
    obtain ⟨hw, hs1⟩ := sat_pure_sep.mp hs
    have hlen : (s0.mem.read64 (p - 16#64)).toNat = bs.length := by
      rw [(sat64_read hs1).1, BitVec.toNat_ofNat]
      have : p.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simp [h]))
      omega
    have hs2 := (Satisfies.of_eq (Q := (p ↦ₛ bs) ∗ (((p - 16#64) ↦₆₄ BitVec.ofNat 64 bs.length) ∗
      (A.pool (allocLog tr) ∗ (stackAt s0.sp externStack ∗ R)))) hs1)
    have hbs : s0.mem.readBytes p bs.length = bs :=
      Hk.readBytes_eq s0.mem bs p (fun i hi => (sat_bytes_read hs2 i hi).1)
    have hh : hookFree s0 = retT 0#64 s0.mem (s0.trace ++ [(AllocEv.free p bs).toTrace]) s0 := by
      unfold hookFree; rw [hx0, if_neg h0, hlen, hbs]
    rw [hh]
    refine retT_outcome hrun (keeps_refl _) ?_
    show _ ⊨ ((if p = 0#64 then _ else _) ∗ _) ∗ R
    rw [if_neg h0]
    have hs3 := Satisfies.drop_first (Satisfies.drop_first hs2)
    replace hs3 : s0.mem ⊨ A.pool (allocLog tr ++ [.free p bs]) ∗ (stackAt s0.sp externStack ∗ R) := by
      show s0.mem ⊨ poolP _ ∗ _
      rw [poolP_free]; exact hs3
    exact Satisfies.of_eq (sat_pure_intro
      (φ := (retT 0#64 s0.mem (s0.trace ++ [(AllocEv.free p bs).toTrace]) s0).trace =
        tr ++ [(AllocEv.free p bs).toTrace]) (by rw [show s0.trace = tr from htr]; rfl) hs3)

end AeadNoLeaksNonvac
end

section
/-! # The bump allocator serves many allocations

* `pool_init`: the memory `M0` (every byte mapped read-write and zero) satisfies `A.pool []`.
* `fits_nil`: a request of 1 to 65,536 bytes fits the empty log.
* `hookMalloc_step`: from any state whose memory holds the pool of its trace's log, a `malloc(n)`
  that fits returns a fresh non-null block, appends `malloc p n`, and leaves the pool of the new
  trace's log, so the step repeats.
* `two_mallocs`, `two_mallocs_init`: two consecutive calls both succeed, at different addresses.
* `mallocSpec_fits`: for any allocator and any hook meeting `mallocSpec`, a request that fits
  (and is nonzero) returns a non-null block: neither `NULL` nor out of memory is allowed. -/

set_option autoImplicit false

open Arm64 ProofLib VerifiedLibraries.Musl Libc.AllocLog

namespace AeadNoLeaksNonvac

open Gen

/-! ## The initial pool -/

/-! ## Repeated allocation -/

/-! ## `fits` excludes `NULL` and out of memory, for every hook meeting the contract -/

end AeadNoLeaksNonvac
end

section
/-! # A hook that leaves the trace alone meets the `keepsTrace` form of a contract it meets -/

set_option autoImplicit false

open Arm64 ProofLib VerifiedLibraries.Musl

namespace AeadNoLeaksNonvac.Gen

theorem hookOk_keepsTrace {α : Type} {f : State → State} {S : Spec α} (h : HookOk f S)
    (ht : ∀ s, (f s).trace = s.trace) : HookOk f S.keepsTrace := by
  intro x R s0 hr hp ha
  obtain ⟨k, st, out⟩ := h x R s0 hr hp ha
  refine ⟨k, st, ?_⟩
  rcases out with ⟨r, c, p⟩ | o
  · left
    exact ⟨r, c, sat_pure_intro (ht s0) p⟩
  · right; exact o

end AeadNoLeaksNonvac.Gen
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

open Arm64 ProofLib VerifiedLibraries.Musl AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (keyCreatedSym keySym onceSym addr tliSym tldSym)

namespace AeadNoLeaksNonvac.Pt

open AeadNoLeaksNonvac.Gen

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

theorem hookOnce_ok (pl : Obj.Placement) (A : Libc.AllocLog.Allocator) (ea : BitVec 64) (rel : Bool) :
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

end AeadNoLeaksNonvac.Pt
end

section
/-! # Non-vacuity of the no-leaks contracts: the environment and the hooks

The CPU `cpu0` (FP and Advanced SIMD), the environment `env1` (placement `Pl.pl0`, the bump allocator
`AeadNoLeaksNonvac.A`, the one-key threads interface `Pt.T0`, `errno` at `eaA`, reliable) and the hook
table `hooks0` satisfy `EnvOk`. -/

set_option autoImplicit false

open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Musl AeadNoLeaksBoringssl AeadNoLeaksDisp
open ChachaPolyBoringsslV2 (keyCreatedSym keySym onceSym addr tliSym tldSym CpuOk lib)

namespace AeadNoLeaksNonvac

open Gen

def cpu0 : V2.Cpu := ⟨3#64, 0#64, 0#64⟩

/-- The address `__errno_location()` returns. -/
def eaA : BitVec 64 := 0x240000#64

def hookErrno (s : State) : State := ret eaA s.mem s

theorem hookErrno_ok : HookOk hookErrno (Libc.errnoLocationSpec eaA) := by
  rintro u R s0 hrun hpre _
  refine cExtern_ret _ _ hrun hpre fun F _ hs => ⟨keeps_refl _, ?_⟩
  rw [emp_sepConj] at hs
  exact (sat_pure_sep.mpr ⟨ret_x0 _ _ _, hs⟩)

def env1 : LibEnv := ⟨Pl.pl0, A, Pt.T0, eaA, true⟩

/-- The hook table. -/
def hooks0 (name : String) : Option (State → State) :=
  if name = "memset" then some Fill.hookMemset
  else if name = "memmove" then some Copy.hookMemcpy
  else if name = "malloc" then some hookMalloc
  else if name = "calloc" then some hookCalloc
  else if name = "free" then some hookFree
  else if name = "__errno_location" then some hookErrno
  else if name = "pthread_once" then some (Pt.hookOnce (Pl.pl0.ρ keyCreatedSym) (Pl.pl0.ρ keySym))
  else if name = "pthread_key_create" then some Pt.hookKeyCreate
  else if name = "pthread_getspecific" then some Pt.hookGetSpecific
  else if name = "pthread_setspecific" then some Pt.hookSetSpecific
  else if name = "pthread_mutex_lock" then some Pt.hookZero
  else if name = "pthread_mutex_unlock" then some Pt.hookZero
  else none

theorem hooksOk : HooksOk env1 hooks0 :=
  ⟨⟨_, by simp [hooks0], hookOk_keepsTrace Fill.hookMemset_ok (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Copy.hookMemcpy_ok_owned (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Copy.hookMemcpy_ok_ro (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Copy.hookMemcpy_ok_move (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookMalloc_ok eaA⟩,
    ⟨_, by simp [hooks0], hookCalloc_ok eaA⟩,
    ⟨_, by simp [hooks0], hookFree_ok⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace hookErrno_ok (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace (Pt.hookOnce_ok Pl.pl0 A eaA true)
      (fun s => by unfold Pt.hookOnce; split <;> rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Pt.hookKeyCreate_ok (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Pt.hookGetSpecific_ok (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Pt.hookSetSpecific_ok (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Pt.hookZero_ok_lock (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Pt.hookZero_ok_unlock (fun _ => rfl)⟩⟩

theorem reliableHooks : ReliableHooks env1 hooks0 :=
  ⟨⟨_, by simp [hooks0], hookOk_keepsTrace Pt.hookKeyCreate_ok_nf (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Pt.hookSetSpecific_ok_nf (fun _ => rfl)⟩,
    ⟨_, by simp [hooks0], hookOk_keepsTrace Pt.hookZero_ok_lock_nf (fun _ => rfl)⟩⟩

instance (a b : BitVec 64) (n : Nat) : Decidable (Link.InRange a b n) := by
  unfold Link.InRange; infer_instance

instance (b1 n1 b2 n2 : Nat) : Decidable (RangesDisjoint b1 n1 b2 n2) := by
  unfold RangesDisjoint; infer_instance

theorem externFns_inj : ∀ e₁ ∈ Link.PlacedLib.externFns lib,
    ∀ e₂ ∈ Link.PlacedLib.externFns lib, Pl.pl0.ρ e₁ = Pl.pl0.ρ e₂ → e₁ = e₂ := by
  decide +kernel

theorem linkOk : Link.PlacedLib.LinkOk lib Pl.pl0 hooks0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ h
    rw [externFns_inj e₁ h₁ e₂ h₂ h]
  · decide +kernel
  · decide +kernel
  · unfold Link.DataDisjoint; decide +kernel
  · decide +kernel

theorem envOk : EnvOk cpu0 env1 hooks0 :=
  ⟨⟨by decide, by decide⟩, Pl.placeable, linkOk, by decide, by decide, rfl, hooksOk,
    fun _ => reliableHooks⟩

end AeadNoLeaksNonvac
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

end AeadNoLeaksFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AeadNoLeaksFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

abbrev T : CodeBlock := bsslAeadText

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

theorem text_weak : bsslAeadText.weakRefs = ["OPENSSL_memory_alloc", "OPENSSL_memory_free"] := by unfold bsslAeadText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (bsslAeadPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AeadNoLeaksFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_stp64_pre_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps
        ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_str64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ha,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (sp + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Flags of `cmp` -/

end AeadNoLeaksFw
end

section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

/-! ## Decoding by masks -/

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_adr_class (w : BitVec 32) (hK : w &&& 0x1f000000#32 = 0x10000000#32) :
    decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide), hK]
  simp

theorem decode_addimm_class (w : BitVec 32) (hK : w &&& 0x1f800000#32 = 0x11000000#32) :
    decode w = some (
      let op := AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)
      .addSubImm (RegWidth.ofBool (w.getLsbD 31)) op
        (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide), hK]
  simp

theorem decode_ldr64 (w : BitVec 32) (hK : w &&& 0xffc00000#32 = 0xf9400000#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        (((w.extractLsb' 10 12).zeroExtend 64) <<< 3))) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  have hb := fun i => (show (w.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hK])
  have hc : (w &&& 0x3f000000#32 == 0x39000000#32) = true := by
    simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and] at this ⊢
    interval_cases i <;> simp_all
  have e30 : BitVec.extractLsb' 30 2 w = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (30 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  have e22 : BitVec.extractLsb' 22 2 w = 1#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (22 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  rw [if_pos hc, e30, e22]
  rfl

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

/-! ## Page arithmetic -/

theorem hi_bits32 (D : BitVec 64) (h1 : -(2^32:Int) ≤ D.toInt) (h2 : D.toInt < 2^32) :
    ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits20 (D : BitVec 64) (h1 : -(2^20:Int) ≤ D.toInt) (h2 : D.toInt < 2^20) :
    ∀ i, 20 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 20 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem pageOf_eq (x : BitVec 64) : pageOf x = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pageOf, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem pageOf_toNat (x : BitVec 64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  rw [pageOf_eq]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem lo_bits (a b : BitVec 64) : ∀ i, i < 12 → (pageOf a - pageOf b).getLsbD i = false := by
  intro i hi
  have h : (pageOf a - pageOf b).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub, pageOf_toNat, pageOf_toNat]
    have := a.isLt; have := b.isLt; omega
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize (pageOf a - pageOf b).toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

/-! ## The patched words decode -/

theorem decode_adrp {W : BitVec 32} (hW : W &&& 0x9f000000#32 = 0x90000000#32) {Pl Tg : BitVec 64}
    (hr : AdrpInRange Pl Tg) :
    decode (adrpWord W Pl Tg) =
      some (.adr true (Reg.fromZRBits (W.extractLsb' 0 5)) (pageOf Tg - pageOf Pl)) := by
  unfold adrpWord
  have hlo := lo_bits Tg Pl
  have hhi := hi_bits32 _ hr.1 hr.2
  generalize pageOf Tg - pageOf Pl = D at hlo hhi
  have hb := fun i => (show (W.getLsbD i && (0x9f000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : adrpWordOff W D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b31 : (adrpWordOff W D).getLsbD 31 = true := by
    have := hb 31
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp_all
  have rd : (adrpWordOff W D).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have off : ((adrpWordOff W D).extractLsb' 5 19 ++
      (adrpWordOff W D).extractLsb' 29 2).signExtend 64 <<< 12 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getMsbD]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_pos rfl, off]

theorem decode_adrRelaxed (A : BitVec 32) {Pl Tg : BitVec 64} (hr : AdrInRange Pl Tg) :
    decode (adrWord (adrTemplate A) Pl Tg) =
      some (.adr false (Reg.fromZRBits (A.extractLsb' 0 5)) (Tg - Pl)) := by
  have hhi := hi_bits20 _ hr.1 hr.2
  unfold adrWord
  generalize Tg - Pl = D at hhi
  have hm : adrWordOff (adrTemplate A) D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have b31 : (adrWordOff (adrTemplate A) D).getLsbD 31 = false := by
    simp [adrWordOff, adrTemplate]
  have rd : (adrWordOff (adrTemplate A) D).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have hoff : ((adrWordOff (adrTemplate A) D).extractLsb' 5 19 ++
      (adrWordOff (adrTemplate A) D).extractLsb' 29 2).signExtend 64 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | rfl | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_neg (by decide), hoff]

theorem decode_addLo12 {W : BitVec 32} (hW : W &&& 0xffc00000#32 = 0x91000000#32) (Tg : BitVec 64) :
    decode (lo12Word 0 W Tg) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (W.extractLsb' 0 5))
        (Reg.fromSPBits (W.extractLsb' 5 5)) (Tg.extractLsb' 0 12) false) := by
  have hb := fun i => (show (W.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : lo12Word 0 W Tg &&& 0x1f800000#32 = 0x11000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b : ∀ i, 22 ≤ i → i < 32 → (lo12Word 0 W Tg).getLsbD i =
      (0x91000000#32 : BitVec 32).getLsbD i := by
    intro i h1 h2
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have imm : (lo12Word 0 W Tg).extractLsb' 10 12 = Tg.extractLsb' 0 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  have r0 : (lo12Word 0 W Tg).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 0 W Tg).extractLsb' 5 5 = W.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [decode_addimm_class _ hm, b 31 (by omega) (by omega), b 30 (by omega) (by omega),
    b 29 (by omega) (by omega), b 22 (by omega) (by omega), imm, r0, r5]
  rfl

theorem ldrToAdd_class (A : BitVec 32) :
    ldrToAddWord A &&& 0xffc00000#32 = 0x91000000#32 ∧
      (ldrToAddWord A).extractLsb' 0 5 = A.extractLsb' 0 5 ∧
      (ldrToAddWord A).extractLsb' 5 5 = A.extractLsb' 5 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ldrToAddWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp

theorem decode_ldrLo12 {A : BitVec 32} (hA : A &&& 0xffc00000#32 = 0xf9400000#32) (Tg : BitVec 64)
    (hal : Lo12Aligned 3 Tg) :
    decode (lo12Word 3 A Tg) =
      some (.ldr .W64 .X64 false (Reg.fromZRBits (A.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (A.extractLsb' 5 5)) (Tg &&& 0xfff#64))) := by
  have hb := fun i => (show (A.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hA])
  have hm : lo12Word 3 A Tg &&& 0xffc00000#32 = 0xf9400000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have r0 : (lo12Word 3 A Tg).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 3 A Tg).extractLsb' 5 5 = A.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have himm : ((lo12Word 3 A Tg).extractLsb' 10 12).zeroExtend 64 <<< 3 = Tg &&& 0xfff#64 := by
    have hz : ∀ i, i < 3 → Tg.getLsbD i = false := by
      intro i hi
      have := congrArg (fun x => x.getLsbD i) hal
      simp only [lo12AlignMask, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      interval_cases i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      exact hz _ (by omega)
  rw [decode_ldr64 _ hm, r0, r5, himm]

theorem decode_nopWord : decode nopWord = some .nop := by decide

theorem decode_branchWord (W : BitVec 32) (hW : W &&& 0x7c000000#32 = 0x14000000#32)
    {Pl Tg : BitVec 64} (hr : BranchInRange Pl Tg) :
    decode (branchWord W Pl Tg) =
      some (if W.getLsbD 31 then .bl (Tg - Pl) else .b (Tg - Pl)) := by
  have hhi := hi_bits27 _ hr.2.1 hr.2.2
  have hal := hr.1
  unfold branchWord
  have hlo : ∀ i, i < 2 → (Tg - Pl).getLsbD i = false := by
    intro i hi
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    generalize (Tg - Pl).toNat = n at hal ⊢
    interval_cases i <;> simp <;> omega
  generalize Tg - Pl = D at hhi hlo
  have hb := fun i => (show (W.getLsbD i && (0x7c000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  generalize hX : (W &&& 0xfc000000#32) ||| (((D >>> 2).setWidth 32) &&& 0x03ffffff#32) = X
  have hm : X &&& 0x7c000000#32 = 0x14000000#32 := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp_all
  have b31 : X.getLsbD 31 = W.getLsbD 31 := by subst hX; simp
  have off : ((X.extractLsb' 0 26).signExtend 64) <<< 2 = D := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact (hlo _ (by omega)).symm | exact hlo _ (by omega) | rfl |
        exact hhi _ (by omega) (by omega) | exact (hhi _ (by omega) (by omega)).symm
  rw [decode_branch _ hm, b31, off]

/-! ## Relocation entries of the block -/

theorem reloc_mem {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r ∈ T.relocs :=
  List.mem_of_find?_eq_some h

theorem reloc_off {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r.off = off := by
  have := List.find?_some h
  simpa using this

theorem reloc_range {pl : Placement} (hP : bsslAeadLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 28888 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = bsslAeadPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-- A relocation other than a direct branch is never an undefined weak branch. -/
theorem undefWeakBranch_nonbranch (pl : Placement) (r : RelocEntry)
    (h : (r.kind == .call26 || r.kind == .jump26) = false) : T.undefWeakBranch pl r = false := by
  unfold CodeBlock.undefWeakBranch; rw [h]; simp

/-! ## Branches -/

/-- The target of a relocation against an external symbol with addend `0`. -/
theorem target_extern {pl : Placement} {r : RelocEntry} {sym : String} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = none) : T.target pl r = pl.ρ sym := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

theorem fromZR_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromZRBits n = .gpr n := by
  simp [Reg.fromZRBits, hn]

theorem fromSP_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromSPBits n = .gpr n := by
  simp [Reg.fromSPBits, hn]

theorem pageOf_pc (x : BitVec 64) : x &&& 0xfffffffffffff000#64 = pageOf x := rfl

theorem ex_adr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (page : Bool)
    (d : BitVec 5) (hd : d ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr page (.gpr d) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if page then pageOf pc else pc) + off)) sp ps m v := by
  cases page <;> simp [execInstWithSvc, hd, pageOf_pc]

theorem and_1f (w : BitVec 32) : w &&& 0x1f#32 = (w.extractLsb' 0 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem shr5_and_1f (w : BitVec 32) :
    (w >>> 5) &&& 0x1f#32 = (w.extractLsb' 5 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem setWidth5_inj {a b : BitVec 5} (h : a.setWidth 32 = b.setWidth 32) : a = b := by
  have := congrArg (BitVec.setWidth 5) h
  simpa using this

theorem adrp_regs {w1 w2 : BitVec 32} {n : BitVec 5} (e12 : w1 &&& 0x1f#32 = w2 &&& 0x1f#32)
    (e51 : (w2 >>> 5) &&& 0x1f#32 = w1 &&& 0x1f#32) (ne31 : ¬ w1 &&& 0x1f#32 = 0x1f#32)
    (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧ w2.extractLsb' 0 5 = n ∧ w2.extractLsb' 5 5 = n := by
  rw [and_1f, and_1f] at e12
  rw [shr5_and_1f, and_1f] at e51
  rw [and_1f, hrd] at ne31
  refine ⟨fun e => ne31 (by rw [e]; rfl), ?_, ?_⟩
  · rw [← hrd]; exact (setWidth5_inj e12).symm
  · rw [← hrd]; exact setWidth5_inj e51

/-! ## GOT accesses -/

/-- The two relocated instructions of a GOT access, in the linker's three shapes. -/
theorem got_site {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧
    (pl.relax off = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some .nop ∧
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.adr false (.gpr n) (T.target pl r1 - (pl.base + BitVec.ofNat 64 (off + 4))))) ∧
    (pl.relax off = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
        some (.adr true (.gpr n)
          (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)))) ∧
    (pl.relax off = false → pl.relax (off + 4) = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) ((T.target pl r1).extractLsb' 0 12) false)) ∧
    (pl.relax off = false → pl.relax (off + 4) = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.ldr .W64 .X64 false (.gpr n)
          (.Offset (.gpr n) (T.target pl r1 &&& 0xfff#64)))) := by
  have hg' := hg
  unfold CodeBlock.gotPairAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, a1⟩, a2⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0xf9400000#32 := by simpa [isLdr64UnsignedWord] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, hr2⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, a1, a2]
  have hnu1 : T.undefWeakBranch pl r1 = false := undefWeakBranch_nonbranch pl r1 (by rw [k1]; decide)
  have hnu2 : T.undefWeakBranch pl r2 = false := undefWeakBranch_nonbranch pl r2 (by rw [k2]; decide)
  have nr1 : T.relaxableAt off = false := by
    unfold CodeBlock.relaxableAt; rw [h1, h2]; simp [k1]
  have x1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [nr1]; rfl
  have x2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h1]
      split
      · rename_i q1 q2 e1 e2
        cases e2
        simp [k1]
      · simp
    · simp [h4]
  have gprev : (decide (4 ≤ off) && (T.gotPairAt (off - 4) && pl.relax (off - 4))) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have gprev' : (decide (4 ≤ off) && T.gotPairAt (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have g1 : r1.kind.isGotOrTlsIe = true := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = true := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [x1, hprev, g1, hnu1, ht1, hw1, hg, Bool.and_assoc, gprev, gprev', Bool.true_and,
      Bool.false_eq_true, if_false, Bool.true_or, Bool.or_false]
    cases pl.relax off
    · simp only [Bool.false_eq_true, if_false]; rw [k1]; rfl
    · simp only [if_true]; rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) =
      if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else if pl.relax (off + 4) then lo12Word 0 (ldrToAddWord w2) (T.target pl r1)
      else lo12Word 3 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [x2, e4, d4, x1, g2, hnu2, ht2, tt, hw2, hg, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.false_eq_true, if_false, Bool.or_true]
    cases pl.relax off
    · cases pl.relax (off + 4)
      · simp only [Bool.false_eq_true, if_false]; rw [k2]; rfl
      · simp only [Bool.false_eq_true, if_false, if_true]; rw [k2]; rfl
    · simp only [if_true]
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  refine ⟨hn, fun c1 => ?_, fun c1 => ?_, fun c1 c2 => ?_, fun c1 c2 => ?_⟩
  · simp only [c1, if_true] at f1 f2
    rw [decode_nopWord] at f1
    have hrg : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, Bool.and_self, if_true] at hr2
      exact hr2
    rw [decode_adrRelaxed _ hrg, rd2, fromZR_ne hn] at f2
    exact ⟨f1, f2⟩
  · simp only [c1, Bool.false_eq_true, if_false] at f1
    have hrg : AdrpInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
      rw [ht1, k1] at hr1
      simp only [CodeBlock.relocInRange, c1, Bool.and_false, Bool.false_eq_true, if_false] at hr1
      exact hr1
    rw [f1, decode_adrp cA hrg, hrd, fromZR_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false, if_true] at f2
    obtain ⟨q1, q2, q3⟩ := ldrToAdd_class w2
    rw [f2, decode_addLo12 q1, q2, q3, rd2, rn2, fromSP_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false] at f2
    have hrg : Lo12Aligned 3 (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, c2, Bool.and_false,
        Bool.false_eq_true, if_false] at hr2
      exact hr2
    rw [f2, decode_ldrLo12 cB _ hrg, rd2, rn2, fromZR_ne hn, fromSP_ne hn]

end AeadNoLeaksFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-! ## Reading -/

/-! ## Writing -/

end AeadNoLeaksFw
end

section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl
open VerifiedLibraries.Musl

/-! ## Judgments -/

/-! ## Calls -/

/-! ## Hooks -/

section
variable {env : LibEnv} {ex : String → Option (State → State)}

end

end AeadNoLeaksFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AeadNoLeaksFw
end

section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

end ChachaPolyPort
end

section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

/-- Keeps the names that the `open … (…)` lines list reachable when a solution is pruned. -/
instance portKeep : Inhabited Unit :=
  have _ := (@AeadNoLeaksFw.lo, @AeadNoLeaksFw.hi, @AeadNoLeaksFw.pm, @AeadNoLeaksFw.revD)
  have _ := @AeadNoLeaksFw.trunc64_eq_lo
  have _ := @AeadNoLeaksFw.ext8_eq
  have _ := @AeadNoLeaksFw.lo_append
  have _ := @AeadNoLeaksFw.hi_append
  have _ := @AeadNoLeaksFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (lo hi revD lo_append hi_append)

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AeadNoLeaksFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
/-! # The memory `M1` of the counterexample, and heaps over it

`M1`: the placed code at `Pl.pl0.base` (read-execute), the library's read-only data objects and the two
weak GOT slots (read-only, holding the bytes the assertions `roData` and `weakGot` name), the 8 bytes
`08 00 .. 00` at `hdrA` (the size header of an allocator block), and zero read-write everywhere else.
A heap over `M1` is built by `Hp`: a heap without ghost state, with its footprint, matching `M1`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksDisp

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 (lib zeros)

/-! ## The memory -/

/-- The read-only data objects under `Pl.pl0` and the two weak GOT slots, with their bytes. -/
def roImg : List (BitVec 64 × List (BitVec 8)) :=
  ((lib.data.filter (·.readOnly)).map fun d => (Pl.pl0.ρ d.sym, lib.patchedData Pl.pl0 d)) ++
    [(Pl.pl0.ρ "OPENSSL_memory_alloc", zeros 8), (Pl.pl0.ρ "OPENSSL_memory_free", zeros 8)]

/-- The byte of the read-only image at `a`, if `a` lies in one of its objects. -/
def roAt (a : BitVec 64) : Option (BitVec 8) :=
  roImg.findSome? fun e => if (a - e.1).toNat < e.2.length then some (e.2.getD (a - e.1).toNat 0#8) else none

/-- The placed code, byte `a`. -/
def codeB (a : BitVec 64) : BitVec 8 := (bsslAeadLib.text.patched Pl.pl0).getD (a - Pl.pl0.base).toNat 0#8

/-- The token cell of the allocator block: the size header `8` (the block is `n = 0` bytes plus 8). -/
def hdrA : BitVec 64 := 0x2ffff0#64

def zeroByte (a : BitVec 64) : BitVec 8 := if a = hdrA then 8#8 else 0#8

def M1 : Memory :=
  ⟨fun a => if InRegion Pl.pl0.base 28888 a then some (some Perm.rx, codeB a)
    else match roAt a with
      | some b => some (some Perm.ro, b)
      | none => some (some Perm.rw, zeroByte a)⟩

/-- The region `[b, b + n)` meets neither the code nor the read-only image. -/
def Clear0 (b : BitVec 64) (n : Nat) : Prop :=
  b.toNat + n < 2 ^ 64 ∧ (b.toNat + n ≤ Pl.pl0.base.toNat ∨ Pl.pl0.base.toNat + 28888 ≤ b.toNat) ∧
    ∀ e ∈ roImg, e.1.toNat + e.2.length < 2 ^ 64 ∧
      (b.toNat + n ≤ e.1.toNat ∨ e.1.toNat + e.2.length ≤ b.toNat)

/-- The region meets neither the code, nor the read-only image, nor the token cell `hdrA`. -/
def Clear (b : BitVec 64) (n : Nat) : Prop :=
  Clear0 b n ∧ (b.toNat + n ≤ hdrA.toNat ∨ hdrA.toNat < b.toNat)

theorem base_toNat : Pl.pl0.base.toNat = 1048576 := by decide
theorem hdr_toNat : hdrA.toNat = 3145712 := by decide

instance (b : BitVec 64) (n : Nat) : Decidable (Clear0 b n) := by unfold Clear0; infer_instance
instance (b : BitVec 64) (n : Nat) : Decidable (Clear b n) := by unfold Clear; infer_instance

theorem roAt_none_of_clear {b : BitVec 64} {n : Nat} (h : Clear0 b n) {a : BitVec 64}
    (ha : InRegion b n a) : roAt a = none := by
  unfold roAt
  rw [List.findSome?_eq_none_iff]
  intro e he
  have := h.2.2 e he
  have hb := h.1
  unfold InRegion at ha
  rw [if_neg]
  have := a.isLt; have := b.isLt; have := e.1.isLt
  bv_omega

theorem not_code_of_clear {b : BitVec 64} {n : Nat} (h : Clear0 b n) {a : BitVec 64}
    (ha : InRegion b n a) : ¬ InRegion Pl.pl0.base 28888 a := by
  have := h.2.1
  have hb := h.1
  rw [base_toNat] at this
  unfold InRegion at *
  have := a.isLt; have := b.isLt
  rw [show Pl.pl0.base = 0x100000#64 from rfl]
  bv_omega

theorem M1_cells (a : BitVec 64) : M1.cells a =
    if InRegion Pl.pl0.base 28888 a then some (some Perm.rx, codeB a)
    else match roAt a with
      | some b => some (some Perm.ro, b)
      | none => some (some Perm.rw, zeroByte a) := rfl

theorem M1_rw_cells {a : BitVec 64} (hc : ¬ InRegion Pl.pl0.base 28888 a) (hr : roAt a = none) :
    M1.cells a = some (some Perm.rw, zeroByte a) := by
  rw [M1_cells, if_neg hc, hr]

theorem M1_ro_cells {a : BitVec 64} {x : BitVec 8} (hc : ¬ InRegion Pl.pl0.base 28888 a)
    (hr : roAt a = some x) : M1.cells a = some (some Perm.ro, x) := by
  rw [M1_cells, if_neg hc, hr]

theorem M1_rw {a : BitVec 64} (hc : ¬ InRegion Pl.pl0.base 28888 a) (hr : roAt a = none) :
    M1.perm a = some Perm.rw ∧ M1.read8 a = zeroByte a ∧ M1.isLazyFree a = false := by
  have e := M1_rw_cells hc hr
  refine ⟨?_, ?_, ?_⟩
  · unfold Memory.perm; rw [e]; rfl
  · unfold Memory.read8; rw [e]
  · unfold Memory.isLazyFree; rw [e]; rfl

theorem M1_ro {a : BitVec 64} {x : BitVec 8} (hc : ¬ InRegion Pl.pl0.base 28888 a)
    (hr : roAt a = some x) :
    M1.perm a = some Perm.ro ∧ M1.read8 a = x ∧ M1.isLazyFree a = false := by
  have e := M1_ro_cells hc hr
  refine ⟨?_, ?_, ?_⟩
  · unfold Memory.perm; rw [e]; rfl
  · unfold Memory.read8; rw [e]
  · unfold Memory.isLazyFree; rw [e]; rfl

theorem M1_clear0 {b : BitVec 64} {n : Nat} (h : Clear0 b n) {a : BitVec 64} (ha : InRegion b n a) :
    M1.perm a = some Perm.rw ∧ M1.read8 a = zeroByte a ∧ M1.isLazyFree a = false :=
  M1_rw (not_code_of_clear h ha) (roAt_none_of_clear h ha)

theorem M1_clear_zero {b : BitVec 64} {n : Nat} (h : Clear b n) {a : BitVec 64}
    (ha : InRegion b n a) : M1.read8 a = 0#8 := by
  rw [(M1_clear0 h.1 ha).2.1, zeroByte, if_neg]
  have := h.2
  have hb := h.1.1
  rw [hdr_toNat] at this
  unfold InRegion at ha
  intro e; subst e
  have := b.isLt
  rw [show hdrA = 0x2ffff0#64 from rfl] at ha
  bv_omega

/-! ## Heaps without ghost state -/

def Plain (h : Heap) : Prop :=
  (∀ γ k, h.auth γ k = none) ∧ (∀ γ k, h.frag γ k = none) ∧ ∀ a, h.mapped a = false

theorem plain_empty : Plain Heap.empty := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem plain_region (b : BitVec 64) (n : Nat) (m : Memory) : Plain (regionHeap b n m) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem plain_regionRO (b : BitVec 64) (n : Nat) (m : Memory) : Plain (regionHeapRO b n m) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem plain_union {h1 h2 : Heap} (p1 : Plain h1) (p2 : Plain h2) : Plain (h1.union h2) := by
  refine ⟨fun γ k => ?_, fun γ k => ?_, fun a => ?_⟩
  · simp [Heap.union, p1.1 γ k, p2.1 γ k]
  · simp [Heap.union, p1.2.1 γ k, p2.2.1 γ k]
  · simp [Heap.union, p1.2.2 a, p2.2.2 a]

theorem disj_of_phys {h1 h2 : Heap} (p1 : Plain h1) (p2 : Plain h2)
    (h : ∀ a, h1.phys a = none ∨ h2.phys a = none) : h1.Disjoint h2 := by
  refine ⟨fun a => ?_, fun γ k => Or.inl (p1.1 γ k), fun γ k => Or.inl (p1.2.1 γ k), ?_,
    fun a => Or.inl (p1.2.2 a)⟩
  · rcases h a with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · intro γ k oa v hc
    rcases hc with ⟨e, _⟩ | ⟨_, e⟩
    · rw [p1.1 γ k] at e; cases e
    · rw [p1.2.1 γ k] at e; cases e

theorem matches_union {h1 h2 : Heap} {m : Memory} (p1 : Plain h1) (p2 : Plain h2)
    (m1 : h1.Matches m) (m2 : h2.Matches m) : (h1.union h2).Matches m := by
  refine ⟨fun a c hc => ?_, ⟨0, fun γ _ k => ?_⟩, fun a ha => ?_⟩
  · simp only [Heap.union] at hc
    split at hc
    · rename_i b e; cases hc; exact m1.1 a _ e
    · exact m2.1 a c hc
  · exact ⟨(plain_union p1 p2).1 γ k, (plain_union p1 p2).2.1 γ k⟩
  · rw [(plain_union p1 p2).2.2 a] at ha; cases ha

theorem matches_empty (m : Memory) : Heap.empty.Matches m := by
  refine ⟨fun _ _ hc => ?_, ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun _ ha => ?_⟩
  · simp [Heap.empty] at hc
  · simp [Heap.empty] at ha

theorem matches_region {b : BitVec 64} {n : Nat} {m : Memory}
    (h : ∀ a, InRegion b n a → m.perm a = some Perm.rw ∧ m.isLazyFree a = false) :
    (regionHeap b n m).Matches m := by
  refine ⟨fun a c hc => ?_, ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun _ ha => by cases ha⟩
  simp only [regionHeap] at hc
  split at hc
  · rename_i hr; cases hc; exact ⟨rfl, h a hr⟩
  · cases hc

theorem matches_regionRO {b : BitVec 64} {n : Nat} {m : Memory}
    (h : ∀ a, InRegion b n a → (m.perm a).r = true ∧ m.isLazyFree a = false) :
    (regionHeapRO b n m).Matches m := by
  refine ⟨fun a c hc => ?_, ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun _ ha => by cases ha⟩
  simp only [regionHeapRO] at hc
  split at hc
  · rename_i hr; cases hc; exact ⟨rfl, h a hr⟩
  · cases hc

theorem region_phys_none {b a : BitVec 64} {n : Nat} {m : Memory} (h : ¬ InRegion b n a) :
    (regionHeap b n m).phys a = none := by simp [regionHeap, h]

theorem regionRO_phys_none {b a : BitVec 64} {n : Nat} {m : Memory} (h : ¬ InRegion b n a) :
    (regionHeapRO b n m).phys a = none := by simp [regionHeapRO, h]

theorem inRegion_succ {a x : BitVec 64} {n : Nat} (hn : n + 1 < 2 ^ 64) (hx : x ≠ a) :
    InRegion a (n + 1) x ↔ InRegion (a + 1#64) n x := by
  simp only [InRegion]
  have hx' : x.toNat ≠ a.toNat := fun e => hx (BitVec.eq_of_toNat_eq e)
  have := x.isLt; have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

theorem not_inRegion_self_succ {a : BitVec 64} {n : Nat} (hn : n + 1 < 2 ^ 64) :
    ¬ InRegion (a + 1#64) n a := by
  simp only [InRegion]
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

theorem points_region : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (pointsToBytes a (m.readBytes a n)).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show regionHeap a 0 m = Heap.empty
    apply Heap.ext
    · funext x; simp [regionHeap, InRegion, Heap.empty]
    all_goals rfl
  | n + 1, a, m, hn => by
    refine ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m, ?_, ?_, rfl,
      points_region n (a + 1#64) m (by omega)⟩
    · refine disj_of_phys ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ (plain_region _ _ _)
        fun x => ?_
      by_cases e : x = a
      · subst e; exact Or.inr (region_phys_none (not_inRegion_self_succ hn))
      · exact Or.inl (by simp [Heap.singleton, e])
    · apply Heap.ext
      · funext x
        by_cases e : x = a
        · subst e
          have : InRegion x (n + 1) x := by simp [InRegion]
          simp [regionHeap, Heap.union, Heap.singleton, this]
        · have := inRegion_succ hn e
          simp only [regionHeap, Heap.union, Heap.singleton, e, if_false]
          by_cases r : InRegion (a + 1#64) n x
          · simp [r, this.2 r]
          · have r' : ¬ InRegion a (n + 1) x := fun h => r (this.1 h)
            simp [r, r']
      all_goals rfl

theorem points_regionRO : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (pointsToBytesRO a (m.readBytes a n)).holds (regionHeapRO a n m)
  | 0, a, m, _ => by
    show regionHeapRO a 0 m = Heap.empty
    apply Heap.ext
    · funext x; simp [regionHeapRO, InRegion, Heap.empty]
    all_goals rfl
  | n + 1, a, m, hn => by
    refine ⟨Heap.singletonRO a (m.read8 a), regionHeapRO (a + 1#64) n m, ?_, ?_, rfl,
      points_regionRO n (a + 1#64) m (by omega)⟩
    · refine disj_of_phys ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ (plain_regionRO _ _ _)
        fun x => ?_
      by_cases e : x = a
      · subst e; exact Or.inr (regionRO_phys_none (not_inRegion_self_succ hn))
      · exact Or.inl (by simp [Heap.singletonRO, e])
    · apply Heap.ext
      · funext x
        by_cases e : x = a
        · subst e
          have : InRegion x (n + 1) x := by simp [InRegion]
          simp [regionHeapRO, Heap.union, Heap.singletonRO, this]
        · have := inRegion_succ hn e
          simp only [regionHeapRO, Heap.union, Heap.singletonRO, e, if_false]
          by_cases r : InRegion (a + 1#64) n x
          · simp [r, this.2 r]
          · have r' : ¬ InRegion a (n + 1) x := fun h => r (this.1 h)
            simp [r, r']
      all_goals rfl

/-! ## Satisfaction over `M1` -/

/-- `P` holds of a ghost-free heap of footprint within `S` that matches `M1`. -/
def Hp (P : SepProp) (S : BitVec 64 → Prop) : Prop :=
  ∃ h : Heap, P.holds h ∧ Plain h ∧ (∀ a, h.phys a ≠ none → S a) ∧ h.Matches M1

theorem hp_sat {P : SepProp} {S : BitVec 64 → Prop} (h : Hp P S) : M1 ⊨ P := by
  obtain ⟨h, hh, _, _, hm⟩ := h
  exact SepProp.satisfies_iff.mpr ⟨h, hh, hm⟩

theorem hp_mono {P : SepProp} {S T : BitVec 64 → Prop} (h : Hp P S) (hst : ∀ a, S a → T a) :
    Hp P T := by
  obtain ⟨h, hh, p, f, m⟩ := h
  exact ⟨h, hh, p, fun a ha => hst a (f a ha), m⟩

theorem hp_emp : Hp emp (fun _ => False) :=
  ⟨Heap.empty, rfl, plain_empty, fun a ha => (ha rfl).elim, matches_empty _⟩

theorem hp_pure {φ : Prop} {P : SepProp} {S : BitVec 64 → Prop} (hφ : φ) (hp : Hp P S) :
    Hp (⌜φ⌝ ∗ P) S := by
  obtain ⟨h, hh, p, f, m⟩ := hp
  refine ⟨Heap.empty.union h, ⟨Heap.empty, h, ?_, rfl, ⟨rfl, hφ⟩, hh⟩, ?_, ?_, ?_⟩
  · exact disj_of_phys plain_empty p fun _ => Or.inl rfl
  · exact plain_union plain_empty p
  · intro a ha
    simp only [Heap.union, Heap.empty] at ha
    exact f a ha
  · exact matches_union plain_empty p (matches_empty _) m

theorem hp_ex {α : Sort _} {P : α → SepProp} {S : BitVec 64 → Prop} (x : α) (hp : Hp (P x) S) :
    Hp (∃∗ y, P y) S := by
  obtain ⟨h, hh, p, f, m⟩ := hp
  exact ⟨h, ⟨x, hh⟩, p, f, m⟩

theorem hp_sep {P Q : SepProp} {S T : BitVec 64 → Prop} (hP : Hp P S) (hQ : Hp Q T)
    (hd : ∀ a, S a → T a → False) : Hp (P ∗ Q) (fun a => S a ∨ T a) := by
  obtain ⟨h1, hh1, p1, f1, m1⟩ := hP
  obtain ⟨h2, hh2, p2, f2, m2⟩ := hQ
  have d : h1.Disjoint h2 := disj_of_phys p1 p2 fun a => by
    by_cases e1 : h1.phys a = none
    · exact Or.inl e1
    · by_cases e2 : h2.phys a = none
      · exact Or.inr e2
      · exact (hd a (f1 a e1) (f2 a e2)).elim
  refine ⟨h1.union h2, ⟨h1, h2, d, rfl, hh1, hh2⟩, plain_union p1 p2, fun a ha => ?_,
    matches_union p1 p2 m1 m2⟩
  simp only [Heap.union] at ha
  cases e1 : h1.phys a with
  | none => rw [e1] at ha; exact Or.inr (f2 a ha)
  | some c => exact Or.inl (f1 a (by rw [e1]; simp))

/-- Owned region of `M1` that is read-write. -/
theorem hp_region {b : BitVec 64} {n : Nat}
    (h : ∀ a, InRegion b n a → M1.perm a = some Perm.rw ∧ M1.isLazyFree a = false) :
    Hp (memRegion b n) (InRegion b n) := by
  refine ⟨regionHeap b n M1, ⟨M1, rfl⟩, plain_region _ _ _, fun a ha => ?_, matches_region h⟩
  by_contra hn
  exact ha (region_phys_none hn)

theorem readBytes_zero : ∀ (n : Nat) (b : BitVec 64),
    (∀ i, i < n → M1.read8 (b + BitVec.ofNat 64 i) = 0#8) → M1.readBytes b n = List.replicate n 0#8
  | 0, _, _ => rfl
  | n + 1, b, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := readBytes_zero n (b + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show b + BitVec.ofNat 64 (i + 1) = b + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.readBytes, List.replicate_succ, h0, ih]

theorem inRegion_add {b : BitVec 64} {n i : Nat} (hi : i < n) (hn : b.toNat + n ≤ 2 ^ 64) :
    InRegion b n (b + BitVec.ofNat 64 i) := by
  unfold InRegion
  bv_omega

/-- Zero bytes of a clear region. -/
theorem hp_zeros {b : BitVec 64} {n : Nat} (h : Clear b n) :
    Hp (b ↦ₛ List.replicate n 0#8) (InRegion b n) := by
  have hn : n < 2 ^ 64 := by have := h.1.1; have := b.isLt; omega
  have e : M1.readBytes b n = List.replicate n 0#8 :=
    readBytes_zero n b fun i hi => M1_clear_zero h (inRegion_add hi (Nat.le_of_lt h.1.1))
  refine ⟨regionHeap b n M1, ?_, plain_region _ _ _, fun a ha => ?_,
    matches_region fun a ha => ⟨(M1_clear0 h.1 ha).1, (M1_clear0 h.1 ha).2.2⟩⟩
  · rw [← e]; exact points_region n b M1 hn
  · by_contra hn'
    exact ha (region_phys_none hn')

end AeadNoLeaksDisp
end

section
/-! # The entry state meets `OPENSSL_free`'s precondition

`s0`: `sp = 0x400000`, `x0 = pBlk`, `x30 = lrA`, the pc at `OPENSSL_free`, memory `M1`, trace empty. The ghost is
`(.none, pBlk, 0)`: the thread holds no blocks, and `pBlk` is an `OPENSSL_malloc` block of 0 bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksDisp

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (lib zeros withData roData weakGot frame leN)
open AeadNoLeaksNonvac

/-! ## The read-only image -/

/-- The part of `roImg` that is the library's read-only data. -/
def roPart : List (BitVec 64 × List (BitVec 8)) :=
  (lib.data.filter (·.readOnly)).map fun d => (Pl.pl0.ρ d.sym, lib.patchedData Pl.pl0 d)

/-- The part of `roImg` that is the two weak GOT slots. -/
def weakPart : List (BitVec 64 × List (BitVec 8)) :=
  [(Pl.pl0.ρ "OPENSSL_memory_alloc", zeros 8), (Pl.pl0.ρ "OPENSSL_memory_free", zeros 8)]

theorem roImg_eq : roImg = roPart ++ weakPart := rfl

/-- Two image entries do not overlap. -/
def Dj (e1 e2 : BitVec 64 × List (BitVec 8)) : Prop :=
  e1.1.toNat + e1.2.length ≤ e2.1.toNat ∨ e2.1.toNat + e2.2.length ≤ e1.1.toNat

instance (e1 e2 : BitVec 64 × List (BitVec 8)) : Decidable (Dj e1 e2) := by unfold Dj; infer_instance

/-- The facts about the read-only image that the kernel checks. -/
def RoOk : Prop :=
  roImg.Pairwise Dj ∧
    ∀ e ∈ roImg, e.1.toNat + e.2.length < 2 ^ 64 ∧
      (e.1.toNat + e.2.length ≤ 1048576 ∨ 1048576 + 28888 ≤ e.1.toNat)

theorem roOk : RoOk := by
  unfold RoOk
  decide +kernel

/-- In a pairwise disjoint image the byte at `e.1 + i` is the `i`-th byte of `e`. -/
theorem findSome_of_mem : ∀ (L : List (BitVec 64 × List (BitVec 8))),
    L.Pairwise Dj → (∀ e ∈ L, e.1.toNat + e.2.length < 2 ^ 64) →
    ∀ e ∈ L, ∀ i (hi : i < e.2.length),
      (L.findSome? fun e' => if (e.1 + BitVec.ofNat 64 i - e'.1).toNat < e'.2.length then
        some (e'.2.getD (e.1 + BitVec.ofNat 64 i - e'.1).toNat 0#8) else none) = some e.2[i]
  | [], _, _, e, he, _, _ => by cases he
  | e0 :: L, hpw, hnw, e, he, i, hi => by
    rw [List.findSome?_cons]
    have hp := List.pairwise_cons.mp hpw
    have hn0 := hnw e0 (List.mem_cons_self ..)
    have hne := hnw e he
    rcases List.mem_cons.mp he with rfl | he'
    · have h1 : (e.1 + BitVec.ofNat 64 i - e.1).toNat = i := by
        rw [show e.1 + BitVec.ofNat 64 i - e.1 = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
        omega
      rw [h1, if_pos hi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · have hd := hp.1 e he'
      unfold Dj at hd
      have h1 : ¬ (e.1 + BitVec.ofNat 64 i - e0.1).toNat < e0.2.length := by
        have := e.1.isLt; have := e0.1.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [if_neg h1]
      exact findSome_of_mem L hp.2 (fun x hx => hnw x (List.mem_cons_of_mem _ hx)) e he' i hi

theorem roAt_of_mem {e : BitVec 64 × List (BitVec 8)} (he : e ∈ roImg) {i : Nat}
    (hi : i < e.2.length) : roAt (e.1 + BitVec.ofNat 64 i) = some e.2[i] :=
  findSome_of_mem roImg roOk.1 (fun x hx => (roOk.2 x hx).1) e he i hi

theorem not_code_of_mem {e : BitVec 64 × List (BitVec 8)} (he : e ∈ roImg) {i : Nat}
    (hi : i < e.2.length) : ¬ InRegion Pl.pl0.base 28888 (e.1 + BitVec.ofNat 64 i) := by
  have h := roOk.2 e he
  have := e.1.isLt
  unfold InRegion
  rw [show Pl.pl0.base = 0x100000#64 from rfl, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  omega

theorem M1_ro_entry {e : BitVec 64 × List (BitVec 8)} (he : e ∈ roImg) {i : Nat}
    (hi : i < e.2.length) :
    M1.perm (e.1 + BitVec.ofNat 64 i) = some Perm.ro ∧ M1.read8 (e.1 + BitVec.ofNat 64 i) = e.2[i] ∧
      M1.isLazyFree (e.1 + BitVec.ofNat 64 i) = false :=
  M1_ro (not_code_of_mem he hi) (roAt_of_mem he hi)

theorem readBytes_of : ∀ (bs : List (BitVec 8)) (b : BitVec 64),
    (∀ i (hi : i < bs.length), M1.read8 (b + BitVec.ofNat 64 i) = bs[i]) →
    M1.readBytes b bs.length = bs
  | [], _, _ => rfl
  | x :: bs, b, h => by
    have h0 := h 0 (by simp)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := readBytes_of bs (b + 1#64) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      rwa [show b + BitVec.ofNat 64 (i + 1) = b + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [List.length_cons, Memory.readBytes, ih]
    simp only [List.getElem_cons_zero] at h0
    rw [h0]

theorem hp_ro_entry {e : BitVec 64 × List (BitVec 8)} (he : e ∈ roImg) :
    Hp (e.1 ↦ᵣ e.2) (InRegion e.1 e.2.length) := by
  have hn : e.2.length < 2 ^ 64 := by
    have := (roOk.2 e he).1; have := e.1.isLt; omega
  have hb : M1.readBytes e.1 e.2.length = e.2 :=
    readBytes_of e.2 e.1 fun i hi => (M1_ro_entry he hi).2.1
  have hreg : ∀ a, InRegion e.1 e.2.length a → ∃ i, ∃ hi : i < e.2.length, a = e.1 + BitVec.ofNat 64 i := by
    intro a ha
    refine ⟨(a - e.1).toNat, ha, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  refine ⟨regionHeapRO e.1 e.2.length M1, ?_, plain_regionRO _ _ _, fun a ha => ?_, ?_⟩
  · have := points_regionRO e.2.length e.1 M1 hn
    rw [hb] at this
    exact this
  · by_contra hn'
    exact ha (regionRO_phys_none hn')
  · refine matches_regionRO fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := hreg a ha
    obtain ⟨p, _, l⟩ := M1_ro_entry he hi
    exact ⟨by rw [p]; rfl, l⟩

theorem dj_regions {e1 e2 : BitVec 64 × List (BitVec 8)} (h1 : e1.1.toNat + e1.2.length < 2 ^ 64)
    (h2 : e2.1.toNat + e2.2.length < 2 ^ 64) (hd : Dj e1 e2) {a : BitVec 64}
    (r1 : InRegion e1.1 e1.2.length a) (r2 : InRegion e2.1 e2.2.length a) : False := by
  unfold Dj at hd
  unfold InRegion at r1 r2
  have := a.isLt; have := e1.1.isLt; have := e2.1.isLt
  bv_omega

theorem hp_sepAll : ∀ (L : List (BitVec 64 × List (BitVec 8))), (∀ e ∈ L, e ∈ roImg) → L.Pairwise Dj →
    Hp (sepAll (L.map fun e => e.1 ↦ᵣ e.2)) (fun a => ∃ e ∈ L, InRegion e.1 e.2.length a)
  | [], _, _ => hp_mono hp_emp (fun a h => h.elim)
  | [e], hL, _ => by
    have := hp_ro_entry (hL e (List.mem_singleton_self e))
    refine hp_mono this fun a ha => ⟨e, List.mem_singleton_self e, ha⟩
  | e :: e' :: rest, hL, hp => by
    have hp' := List.pairwise_cons.mp hp
    have ih := hp_sepAll (e' :: rest) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hp'.2
    have h1 := hp_ro_entry (hL e (List.mem_cons_self ..))
    have := hp_sep h1 ih (fun a r1 ⟨x, hx, r2⟩ =>
      dj_regions (roOk.2 e (hL e (List.mem_cons_self ..))).1
        (roOk.2 x (hL x (List.mem_cons_of_mem _ hx))).1 (hp'.1 x hx) r1 r2)
    refine hp_mono this fun a ha => ?_
    rcases ha with ha | ⟨x, hx, ha⟩
    · exact ⟨e, List.mem_cons_self .., ha⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, ha⟩

theorem hp_ro : Hp (roData Pl.pl0 ∗ weakGot Pl.pl0)
    (fun a => ∃ e ∈ roImg, InRegion e.1 e.2.length a) := by
  have hpw := roOk.1
  rw [roImg_eq] at hpw
  have hpa := List.pairwise_append.mp hpw
  have h1 := hp_sepAll roPart (fun e he => by rw [roImg_eq]; exact List.mem_append_left _ he) hpa.1
  have h2 := hp_sepAll weakPart (fun e he => by rw [roImg_eq]; exact List.mem_append_right _ he) hpa.2.1
  have e1 : roData Pl.pl0 = sepAll (roPart.map fun e => e.1 ↦ᵣ e.2) := by
    unfold roData roPart
    rw [List.map_map]
    rfl
  have e2 : weakGot Pl.pl0 = sepAll (weakPart.map fun e => e.1 ↦ᵣ e.2) := rfl
  rw [e1, e2]
  have := hp_sep h1 h2 (fun a ⟨x, hx, r1⟩ ⟨y, hy, r2⟩ =>
    dj_regions (roOk.2 x (by rw [roImg_eq]; exact List.mem_append_left _ hx)).1
      (roOk.2 y (by rw [roImg_eq]; exact List.mem_append_right _ hy)).1 (hpa.2.2 x hx y hy) r1 r2)
  refine hp_mono this fun a ha => ?_
  rcases ha with ⟨x, hx, ha⟩ | ⟨x, hx, ha⟩
  · exact ⟨x, by rw [roImg_eq]; exact List.mem_append_left _ hx, ha⟩
  · exact ⟨x, by rw [roImg_eq]; exact List.mem_append_right _ hx, ha⟩

theorem clear_ro {b : BitVec 64} {n : Nat} (h : Clear0 b n) {a : BitVec 64} (ha : InRegion b n a)
    (e : BitVec 64 × List (BitVec 8)) (he : e ∈ roImg) : ¬ InRegion e.1 e.2.length a := by
  have := h.2.2 e he
  have hb := h.1
  unfold InRegion at *
  have := a.isLt; have := b.isLt; have := e.1.isLt
  bv_omega

/-! ## The entry state -/

def pBlk : BitVec 64 := 0x300008#64
/-- The return address: not a multiple of 4, so nothing is fetched there. -/
def lrA : BitVec 64 := 0x500001#64
def sp0 : BitVec 64 := 0x400000#64

def s0 : State :=
  (({ sp := sp0, mem := M1, pc := Pl.pl0.base + BitVec.ofNat 64 10012 } : State).writeReg64 .x0 pBlk).writeReg64
    .lr lrA

theorem s0_x0 : s0.readReg64 .x0 = pBlk := by
  simp [s0, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

theorem s0_sp : s0.sp = sp0 := rfl
theorem s0_trace : s0.trace = [] := rfl
theorem s0_status : s0.status = .Running := rfl

theorem s0_aligned : s0.spAligned = true := by
  show ((sp0 &&& 0b1111#64) == 0#64) = true
  decide

/-! ## Footprints given as lists of regions -/

def InAny (L : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop := ∃ r ∈ L, InRegion r.1 r.2 a

/-- No region of `L` wraps. -/
def LOk (L : List (BitVec 64 × Nat)) : Prop := ∀ r ∈ L, r.1.toNat + r.2 < 2 ^ 64

/-- The regions of `L1` and of `L2` do not meet. -/
def LDj (L1 L2 : List (BitVec 64 × Nat)) : Prop :=
  ∀ r1 ∈ L1, ∀ r2 ∈ L2, r1.1.toNat + r1.2 ≤ r2.1.toNat ∨ r2.1.toNat + r2.2 ≤ r1.1.toNat

/-- Every region of `L` is clear of the code, the read-only image and the token cell. -/
def LClear (L : List (BitVec 64 × Nat)) : Prop := ∀ r ∈ L, Clear0 r.1 r.2

instance (L : List (BitVec 64 × Nat)) : Decidable (LOk L) := by unfold LOk; infer_instance
instance (L1 L2 : List (BitVec 64 × Nat)) : Decidable (LDj L1 L2) := by unfold LDj; infer_instance
instance (L : List (BitVec 64 × Nat)) : Decidable (LClear L) := by unfold LClear; infer_instance

theorem hr_leaf {P : SepProp} {b : BitVec 64} {n : Nat} (h : Hp P (InRegion b n)) :
    Hp P (InAny [(b, n)]) :=
  hp_mono h fun a ha => ⟨(b, n), List.mem_singleton_self _, ha⟩

theorem hr_sep {P Q : SepProp} {L1 L2 : List (BitVec 64 × Nat)} (hP : Hp P (InAny L1))
    (hQ : Hp Q (InAny L2)) (hd : LDj L1 L2) (h1 : LOk L1) (h2 : LOk L2) :
    Hp (P ∗ Q) (InAny (L1 ++ L2)) := by
  have := hp_sep hP hQ (fun a ⟨r1, m1, a1⟩ ⟨r2, m2, a2⟩ => by
    have := hd r1 m1 r2 m2
    have := h1 r1 m1; have := h2 r2 m2
    unfold InRegion at a1 a2
    have := a.isLt; have := r1.1.isLt; have := r2.1.isLt
    bv_omega)
  refine hp_mono this fun a ha => ?_
  rcases ha with ⟨r, m, h⟩ | ⟨r, m, h⟩
  · exact ⟨r, List.mem_append_left _ m, h⟩
  · exact ⟨r, List.mem_append_right _ m, h⟩

theorem hr_ro {P : SepProp} {L : List (BitVec 64 × Nat)} (hP : Hp P (InAny L)) (hc : LClear L) {Q : SepProp}
    (hQ : Hp Q (fun a => ∃ e ∈ roImg, InRegion e.1 e.2.length a)) :
    Hp (P ∗ Q) (fun a => InAny L a ∨ ∃ e ∈ roImg, InRegion e.1 e.2.length a) :=
  hp_sep hP hQ fun a ⟨r, m, h⟩ ⟨e, he, h'⟩ => clear_ro (hc r m) h e he h'

end AeadNoLeaksDisp
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksDisp

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (lib zeros withData roData weakGot frame leN keyCreatedSym keySym onceSym
  destructorsSym lockSym errFreeSym addr)
open AeadNoLeaksNonvac

/-! ## Leaves -/

theorem hz {b : BitVec 64} {n : Nat} (h : Clear b n) : Hp (b ↦ₛ zeros n) (InAny [(b, n)]) :=
  hr_leaf (hp_zeros h)

theorem hz64 {a : BitVec 64} (h : Clear a 8) : Hp (a ↦₆₄ 0#64) (InAny [(a, 8)]) := by
  rw [pointsTo64_eq_bytes, show unpack64 0#64 = List.replicate 8 0#8 by decide]
  exact hr_leaf (hp_zeros h)

theorem hz32 {a : BitVec 64} (h : Clear a 4) : Hp (a ↦₃₂ 0#32) (InAny [(a, 4)]) := by
  rw [Gen.pointsTo32_eq_bytes, show Gen.unpack32 0#32 = List.replicate 4 0#8 by decide]
  exact hr_leaf (hp_zeros h)

theorem hreg {b : BitVec 64} {n : Nat} (h : Clear0 b n) : Hp (memRegion b n) (InAny [(b, n)]) :=
  hr_leaf (hp_region fun a ha => ⟨(M1_clear0 h ha).1, (M1_clear0 h ha).2.2⟩)

theorem hp_within_any {P : SepProp} {L : List (BitVec 64 × Nat)} (h : Hp P (InAny L))
    (hb : ∀ r ∈ L, r.1.toNat + r.2 ≤ 2 ^ 48) : Hp (UserSpace.within P) (InAny L) := by
  obtain ⟨h, hh, p, f, m⟩ := h
  refine ⟨h, ⟨hh, fun a ha => ?_⟩, p, f, m⟩
  rcases ha with ha | ha
  · obtain ⟨r, mr, hr⟩ := f a (by intro e; rw [e] at ha; simp at ha)
    have := hb r mr
    unfold UserSpace.Addr
    unfold InRegion at hr
    have := a.isLt; have := r.1.isLt
    bv_omega
  · rw [p.2.2 a] at ha; cases ha

/-! ## The library state, the block and the frame -/

theorem hD : Hp (∃∗ d : BitVec 64, ⌜(d = 0#64 ∨ d = addr env1.pl errFreeSym) ∧
      (TlBlocks.none.hasState = true → d = addr env1.pl errFreeSym)⌝ ∗
      env1.pl.ρ destructorsSym ↦ₛ (leN 8 d.toNat ++ zeros 32))
    (InAny [(env1.pl.ρ destructorsSym, 40)]) := by
  refine hp_ex 0#64 (hp_pure ⟨Or.inl rfl, fun h => absurd h (by decide)⟩ ?_)
  rw [show leN 8 (0#64).toNat ++ zeros 32 = zeros 40 by decide]
  exact hz (by decide +kernel)

theorem hZ : Hp (∃∗ z : Bool, if z = true then env1.pl.ρ lockSym ↦ₛ zeros 40
      else env1.T.mutexUnlocked (env1.pl.ρ lockSym)) (InAny [(env1.pl.ρ lockSym, 40)]) :=
  hp_ex true (hz (by decide +kernel))

theorem hO : Hp (∃∗ fresh : Bool, if fresh = true then env1.pl.ρ onceSym ↦ₛ zeros 4 ∗ env1.T.keyFree
      else ⌜env1.reliable = false⌝ ∗ env1.T.onceDone (env1.pl.ρ onceSym) ∗ env1.T.keyFree)
    (InAny ([(env1.pl.ρ onceSym, 4)] ++ [(Pt.slotA, 8)])) :=
  hp_ex true (hr_sep (hz (by decide +kernel)) (hz64 (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

theorem hV : Hp (⌜True⌝ ∗ env1.pl.ρ keyCreatedSym ↦₃₂ 0#32 ∗ memRegion (env1.pl.ρ keySym) 4)
    (InAny ([(env1.pl.ρ keyCreatedSym, 4)] ++ [(env1.pl.ρ keySym, 4)])) :=
  hp_pure trivial (hr_sep (hz32 (by decide +kernel)) (hreg (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

theorem hPool : Hp (env1.A.pool []) (InAny ([(curA, 8)] ++ [(arenaA + BitVec.ofNat 64 (used []), cap - used [])])) := by
  show Hp (poolP []) _
  unfold poolP
  exact hp_pure ⟨fun q k h => (by simp at h), Nat.zero_le _⟩
    (hr_sep (by rw [pointsTo64_eq_bytes, show unpack64 (BitVec.ofNat 64 (used [])) = List.replicate 8 0#8 by decide]
                exact hr_leaf (hp_zeros (by decide +kernel)))
      (hr_leaf (hp_zeros (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem hErr : Hp (Libc.errnoAny env1.ea) (InAny [(eaA, 4)]) :=
  hp_ex 0#32 (hz32 (by decide +kernel))

theorem hTok : Hp ((pBlk - 8#64 - 16#64) ↦₆₄ BitVec.ofNat 64 (0 + 8)) (InAny [(hdrA, 8)]) := by
  have hb : M1.readBytes hdrA 8 = unpack64 (BitVec.ofNat 64 (0 + 8)) := by
    have := readBytes_of (unpack64 (BitVec.ofNat 64 (0 + 8))) hdrA (by
      intro i hi
      have hi' : i < 8 := by simpa [unpack64] using hi
      have hc : Clear0 hdrA 8 := by decide +kernel
      have ha := inRegion_add (b := hdrA) hi' (by decide)
      rw [(M1_clear0 hc ha).2.1, zeroByte]
      interval_cases i <;> decide +revert)
    simpa [unpack64] using this
  have hc : Clear0 hdrA 8 := by decide +kernel
  rw [show pBlk - 8#64 - 16#64 = hdrA by decide, pointsTo64_eq_bytes]
  refine hr_leaf ⟨regionHeap hdrA 8 M1, ?_, plain_region _ _ _, fun a ha => ?_,
    matches_region fun a ha => ⟨(M1_clear0 hc ha).1, (M1_clear0 hc ha).2.2⟩⟩
  · rw [← hb]; exact points_region 8 hdrA M1 (by decide)
  · by_contra hn'
    exact ha (region_phys_none hn')

theorem hBlk : Hp (opensslBlock env1.A pBlk 0 ∗ memRegion pBlk 0)
    (InAny (([(hdrA, 8)] ++ [(pBlk - 8#64, 8)]) ++ [(pBlk, 0)])) := by
  unfold opensslBlock
  refine hr_sep (hp_pure ⟨by decide, by decide⟩ (hp_within_any ?_ (by decide))) (hreg (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  show Hp (liveP (pBlk - 8#64) (0 + 8) ∗ ((pBlk - 8#64) ↦ₛ leN 8 0)) _
  unfold liveP
  refine hr_sep (hp_pure (by decide) hTok) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show leN 8 0 = zeros 8 by decide]
  exact hz (by decide +kernel)

theorem hFrame : Hp (memRegion (sp0 - 4128#64) 4128) (InAny [(sp0 - 4128#64, 4128)]) :=
  hreg (by decide +kernel)

theorem hp_ex_of {α : Sort _} {P : α → SepProp} {S : BitVec 64 → Prop} (x : α) {Q : SepProp}
    (hQ : Q = P x) (hp : Hp Q S) : Hp (∃∗ y, P y) S := by
  subst hQ; exact hp_ex x hp

theorem pre_sat : M1 ⊨ ((withData Pl.pl0 (opensslFreeSpec 4128 repC cpu0 env1)).pre
    (TlBlocks.none, pBlk, 0) s0 ∗ emp) := by
  simp only [withData, opensslFreeSpec]
  unfold libState repC tlRest tsdView
  simp only [stackFrame, frame, s0_x0, s0_sp, s0_trace, allocLog_nil]
  rw [sepConj_emp, if_neg (by decide)]
  apply hp_sat
  apply hr_ro
  case hQ => exact hp_ro
  case hP =>
    apply hp_pure trivial
    apply hr_sep
    case hP =>
      apply hp_ex_of false rfl
      exact hr_sep (hr_sep hD (hr_sep hZ hO (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (hr_sep hV (hr_sep hPool hErr (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    case hQ =>
      apply hr_sep
      case hP => exact hBlk
      case hQ => exact hFrame
      all_goals decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

end AeadNoLeaksDisp
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksDisp

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 (lib zeros withData roData weakGot frame leN)
open AeadNoLeaksNonvac

theorem codeLoaded : (P Pl.pl0 hooks0).CodeLoaded M1 := by
  have hb : (P Pl.pl0 hooks0).base = Pl.pl0.base := prog_base _ _
  have hc : (P Pl.pl0 hooks0).code = bsslAeadLib.text.patched Pl.pl0 := prog_code _ _
  have hl : (bsslAeadLib.text.patched Pl.pl0).length = 28888 := patched_length _
  unfold Program.CodeLoaded
  rw [hb, hc]
  refine ⟨by decide, by rw [hl]; decide, fun i hi => ?_⟩
  have hi' : i < 28888 := hl ▸ hi
  have hr : InRegion Pl.pl0.base 28888 (Pl.pl0.base + BitVec.ofNat 64 i) := by
    unfold InRegion
    rw [show Pl.pl0.base = 0x100000#64 from rfl]
    bv_omega
  have e : M1.cells (Pl.pl0.base + BitVec.ofNat 64 i) =
      some (some Perm.rx, codeB (Pl.pl0.base + BitVec.ofNat 64 i)) := by
    rw [M1_cells, if_pos hr]
  have hidx : (Pl.pl0.base + BitVec.ofNat 64 i - Pl.pl0.base).toNat = i := by
    rw [show Pl.pl0.base = 0x100000#64 from rfl]
    bv_omega
  refine ⟨?_, ?_, ?_⟩
  · unfold Memory.read8; rw [e]
    show codeB _ = _
    rw [codeB, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · unfold Memory.perm; rw [e]; rfl
  · unfold Memory.isLazyFree; rw [e]; rfl

/-! ## Determinism of the v2 step on fetched instructions -/

/-- Every state reachable from `s` satisfies `Q`. -/
def Alw (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∀ sf, V2.Steps V2.isa cpu p s sf → Q sf

theorem v2_step_det {cpu : V2.Cpu} {p : Program} {s s' : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : V2.Step V2.isa cpu p s s') : s' = p.evalInst i s := by
  have hf2 := fetchMem_of_v1' hf
  cases h with
  | exec _ h_fetch =>
    rename_i d
    rw [hf2] at h_fetch
    cases h_fetch
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  | halt_unmapped _ h_fetch _ => rw [hf2] at h_fetch; cases h_fetch
  | externHook _ h_ext _ _ =>
    unfold V2.fetchMem at hf2
    rw [h_ext] at hf2
    simp at hf2
  | extern_fault _ h_ext _ =>
    unfold V2.fetchMem at hf2
    rw [h_ext] at hf2
    simp at hf2

/-- A state with nothing to fetch and no hook halts, and stays halted. -/
theorem Alw.halt {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop}
    (hrun : s.status = .Running) (hf : V2.fetchMem V2.isa p s.mem s.pc = none)
    (he : p.externAt? s.pc = none) (hQ : Q s) (hQ' : Q { s with status := .Halted }) :
    Alw cpu p s Q := by
  intro sf hst
  cases hst with
  | refl => exact hQ
  | step h1 h2 =>
    cases h1 with
    | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch
    | halt_unmapped _ _ _ =>
      cases h2 with
      | refl => exact hQ'
      | step h3 _ => cases h3 <;> simp_all
    | externHook _ h_ext _ _ => rw [he] at h_ext; cases h_ext
    | extern_fault _ h_ext _ => rw [he] at h_ext; cases h_ext

theorem Alw.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i) (hQ : Q (mkS s0 pc r sp ps m v))
    (h : Alw cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Alw cpu p (mkS s0 pc r sp ps m v) Q := by
  intro sf hst
  cases hst with
  | refl => exact hQ
  | step h1 h2 =>
    have e := v2_step_det (s := mkS s0 pc r sp ps m v) hrun hf hg h1
    subst e
    exact h sf h2

/-! ## Stores into owned cells keep the code loaded -/

theorem write64_ne {m : Memory} {a : BitVec 64} (w : BitVec 64) {y : BitVec 64}
    (h : ∀ k : Nat, k < 8 → y ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a w).read8 y = m.read8 y ∧ (m.write64 a w).perm y = m.perm y ∧
      ((m.isLazyFree y = false) → (m.write64 a w).isLazyFree y = false) := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  refine ⟨?_, ?_, fun hl => ?_⟩
  · simp only [Memory.write64, Memory.read8_write8_ne' _ _ h0, Memory.read8_write8_ne' _ _ h1,
      Memory.read8_write8_ne' _ _ h2, Memory.read8_write8_ne' _ _ h3, Memory.read8_write8_ne' _ _ h4,
      Memory.read8_write8_ne' _ _ h5, Memory.read8_write8_ne' _ _ h6, Memory.read8_write8_ne' _ _ h7]
  · simp only [Memory.write64, Memory.perm_write8']
  · simp only [Memory.write64, Memory.isLazyFree_write8_ne' _ _ h0, Memory.isLazyFree_write8_ne' _ _ h1,
      Memory.isLazyFree_write8_ne' _ _ h2, Memory.isLazyFree_write8_ne' _ _ h3,
      Memory.isLazyFree_write8_ne' _ _ h4, Memory.isLazyFree_write8_ne' _ _ h5,
      Memory.isLazyFree_write8_ne' _ _ h6, Memory.isLazyFree_write8_ne' _ _ h7, hl]

theorem codeLoaded_write64 {p : Program} {m : Memory} {a v : BitVec 64} {F : SepProp}
    (hCL : p.CodeLoaded m) (hs : m ⊨ (a ↦₆₄ v) ∗ F) (w : BitVec 64) :
    p.CodeLoaded (m.write64 a w) := by
  unfold Program.CodeLoaded at hCL ⊢
  obtain ⟨h1, h2, h3⟩ := hCL
  refine ⟨h1, h2, fun i hi => ?_⟩
  obtain ⟨r, pe, lz⟩ := h3 i hi
  have hne : ∀ k : Nat, k < 8 → p.base + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 k := by
    intro k hk e
    have := (sat64_byte hs k hk).2.1
    rw [← e, pe] at this
    exact absurd (Option.some.inj this) (by decide)
  obtain ⟨e1, e2, e3⟩ := write64_ne (m := m) w hne
  exact ⟨by rw [e1]; exact r, by rw [e2]; exact pe, e3 lz⟩

end AeadNoLeaksDisp
end

section
/-! # Fetching the instructions of `OPENSSL_free` (offsets 10012 to 10052)

Copied from the proof of `OPENSSL_free` under the missing hypothesis (`AeadNoLeaksMf/Code.lean`, `Free.lean`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksDisp

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open AeadNoLeaksBoringssl

theorem sl_mem : Slice 9892 [0xa9be7bfd#32, 0xf9000bf3#32, 0x90000008#32, 0xaa0003f3#32, 0xf9400108#32, 0x910003fd#32, 0xb40000c8#32, 0xaa1303e0#32, 0x94000000#32, 0xb4000253#32, 0xb4000120#32, 0x14000010#32, 0xb100267f#32, 0x540000c8#32, 0x91002260#32, 0x94000000#32, 0xb4000060#32, 0xf8008413#32, 0x14000009#32, 0x90000003#32, 0x91000063#32, 0x528001c0#32, 0x2a1f03e1#32, 0x52800822#32, 0x52801c44#32, 0x94000000#32, 0xaa1f03e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32, 0xb40000a0#32, 0x90000008#32, 0xf9400108#32, 0xb40000a8#32, 0x94000000#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0xf85f8c08#32, 0xb1002102#32, 0x540000a0#32, 0x2a1f03e1#32, 0xaa0003f3#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32] := by
  unfold Slice; decide +kernel

theorem seg_9996 : (bsslAeadText.relocs.all fun r => decide (r.off < 9996 ∨ 9996 + 32 ≤ r.off)) = true := by
  decide +kernel

theorem seg_10036 : (bsslAeadText.relocs.all fun r => decide (r.off < 10036 ∨ 10036 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_10044 : (bsslAeadText.relocs.all fun r => decide (r.off < 10044 ∨ 10044 + 32 ≤ r.off)) = true := by
  decide +kernel

theorem c_10012 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10012) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) := by
  exact fetch_slice hP hCL sl_mem 30 10012 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10016 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10016) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_mem 31 10016 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10020 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10020) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_mem 32 10020 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10024 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10024) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x0000000000000014#64) := by
  exact fetch_slice hP hCL sl_mem 33 10024 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10036 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10036) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x08#5) 0x0000000000000014#64) := by
  exact fetch_slice hP hCL sl_mem 36 10036 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10036 (by decide) (by decide)) (by rfl)

theorem c_10044 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10044) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_mem 38 10044 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10048 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10048) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_mem 39 10048 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10052 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10052) =
      some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  exact fetch_slice hP hCL sl_mem 40 10052 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10040 {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {m : Memory} (hCL : (P pl ex).CodeLoaded m)
    (hu : pl.undefWeak "OPENSSL_memory_free" = true) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10040) = some (.bl 4#64) := by
  have h : T.relocAt? 10040 = some ⟨10040, .call26, "OPENSSL_memory_free", 0, false⟩ := by
    decide +kernel
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have hw : T.wordAt 10040 = 0x94000000#32 := wordAt_of_slice sl_mem 37 (by decide)
  have hnu : T.undefWeakBranch pl ⟨10040, .call26, "OPENSSL_memory_free", 0, false⟩ = true := by
    unfold CodeBlock.undefWeakBranch
    rw [show T.weakRefs = ["OPENSSL_memory_alloc", "OPENSSL_memory_free"] from text_weak]
    simp [hu]
  have h1 : T.relaxedAt pl 10040 = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      simp
    · rfl
  have hprev : (decide (4 ≤ 10040) && T.relaxedAt pl (10040 - 4)) = false := by
    have g : T.relaxableAt 10036 = false := by decide +kernel
    unfold CodeBlock.relaxedAt
    rw [show 10040 - 4 = 10036 from rfl, g]
    rfl
  have hpw : T.patchedWord pl 10040 =
      branchWord 0x94000000#32 (pl.base + BitVec.ofNat 64 10040)
        (pl.base + BitVec.ofNat 64 10040 + 4#64) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hnu, hw, RelocKind.isGotOrTlsIe, Bool.false_and, Bool.false_eq_true,
      if_false, if_true]
    rfl
  have e : ∀ a : BitVec 64, a + 4#64 - a = 4#64 := fun a => by bv_omega
  have hrg : BranchInRange (pl.base + BitVec.ofNat 64 10040)
      (pl.base + BitVec.ofNat 64 10040 + 4#64) := by
    unfold BranchInRange; rw [e]; decide
  rw [fetch_word hP hCL hal hlen, hpw, decode_branchWord _ (by decide) hrg, e]
  rfl


end AeadNoLeaksDisp
end

section
/-! # The run of `OPENSSL_free` on the entry state `s0`

Under the placement `Pl.pl0` (GOT access to `OPENSSL_memory_free` relaxed to `nop; adr x8, sym`) the call with a
non-null pointer executes `stp; str; add; cbz x0; nop; adr x8; cbz x8; bl; ldr; ldp; ret` and returns to `lrA`,
with the trace unchanged. `free_alw`: every state reachable from `s0` keeps the trace and is not a panic,
an exit or an out-of-memory end. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksDisp

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 (lib zeros withData roData weakGot frame leN)
open AeadNoLeaksBoringssl AeadNoLeaksNonvac

/-- The trace is `t` and the run has not ended in a panic, an exit or for lack of memory. -/
def Safe (t : List TraceEvent) (s : State) : Prop :=
  s.trace = t ∧ s.status ≠ .Panicked ∧ (∀ c, s.status ≠ .Exited c) ∧ s.status ≠ .OutOfMemory

theorem safe_s0 : Safe [] s0 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [s0_status]; intro h; cases h
  · intro c; rw [s0_status]; intro h; cases h
  · rw [s0_status]; intro h; cases h

theorem safe_mkS (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : Safe [] (mkS s0 pc r sp ps m v) := safe_s0

theorem r0_x0 : s0.regs.regs 0#5 = pBlk := by
  simp [s0, State.writeReg64, RegFile.write]

theorem r0_x30 : s0.regs.regs 30#5 = lrA := by
  simp [s0, State.writeReg64, RegFile.write, Reg.lr]

/-- The three stack cells the prologue and the epilogue use, in the entry memory. -/
theorem stk_sat : M1 ⊨ ((sp0 + 0xffffffffffffffe0#64) ↦₆₄ 0#64) ∗
    (((sp0 + 0xffffffffffffffe0#64 + 8#64) ↦₆₄ 0#64) ∗ ((sp0 + 0xffffffffffffffe0#64 + 16#64) ↦₆₄ 0#64)) :=
  hp_sat (hr_sep (hz64 (by decide +kernel)) (hr_sep (hz64 (by decide +kernel)) (hz64 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem externAt_lr : (P Pl.pl0 hooks0).externAt? lrA = none := by
  have hall : ∀ e ∈ bsslAeadText.externs,
      ((Pl.pl0.ρ e - Pl.pl0.base).toNat == (lrA - Pl.pl0.base).toNat) = false := by decide +kernel
  rw [prog_externAt, findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    simp only [hall e' he', Bool.false_eq_true, ite_false]

theorem externAt_lr' : (P Pl.pl0 hooks0).externAt? lrA = none := externAt_lr

theorem free_alw (cpu : V2.Cpu) : Alw cpu (P Pl.pl0 hooks0) s0 (Safe []) := by
  have hP := Pl.placeable
  have hrun : s0.status = .Running := rfl
  have hCL := codeLoaded
  have hal : (sp0 &&& 0b1111#64) = 0#64 := by decide
  obtain ⟨A, eA⟩ : ∃ A, A = sp0 + 0xffffffffffffffe0#64 := ⟨_, rfl⟩
  have hS := stk_sat
  rw [← eA] at hS
  have hS' : M1 ⊨ ((A + 8#64) ↦₆₄ 0#64) ∗ ((A ↦₆₄ 0#64) ∗ ((A + 16#64) ↦₆₄ 0#64)) :=
    Satisfies.of_eq hS (by ac_rfl)
  have hS'' : M1 ⊨ ((A + 16#64) ↦₆₄ 0#64) ∗ ((A ↦₆₄ 0#64) ∗ ((A + 8#64) ↦₆₄ 0#64)) :=
    Satisfies.of_eq hS (by ac_rfl)
  have w1 := sat64_write hS (s0.regs.regs 29#5)
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = (M1.write64 A (s0.regs.regs 29#5)).write64 (A + 8#64) (s0.regs.regs 30#5) :=
    ⟨_, rfl⟩
  have w1' : M1.write64 A (s0.regs.regs 29#5) ⊨ ((A + 8#64) ↦₆₄ 0#64) ∗ ((A ↦₆₄ s0.regs.regs 29#5) ∗
      ((A + 16#64) ↦₆₄ 0#64)) := Satisfies.of_eq w1 (by ac_rfl)
  have w2 := sat64_write w1' (s0.regs.regs 30#5)
  rw [← em1] at w2
  have w2' : m1 ⊨ ((A + 16#64) ↦₆₄ 0#64) ∗ (((A + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ (A ↦₆₄ s0.regs.regs 29#5)) :=
    Satisfies.of_eq w2 (by ac_rfl)
  have w3 := sat64_write w2' (s0.regs.regs 19#5)
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = m1.write64 (A + 16#64) (s0.regs.regs 19#5) := ⟨_, rfl⟩
  rw [← em2] at w3
  have w3a : m2 ⊨ (A ↦₆₄ s0.regs.regs 29#5) ∗ (((A + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      ((A + 16#64) ↦₆₄ s0.regs.regs 19#5)) := Satisfies.of_eq w3 (by ac_rfl)
  have w3b : m2 ⊨ ((A + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ ((A ↦₆₄ s0.regs.regs 29#5) ∗
      ((A + 16#64) ↦₆₄ s0.regs.regs 19#5)) := Satisfies.of_eq w3 (by ac_rfl)
  have hCLa : (P Pl.pl0 hooks0).CodeLoaded (M1.write64 A (s0.regs.regs 29#5)) :=
    codeLoaded_write64 hCL hS _
  have hCL1 : (P Pl.pl0 hooks0).CodeLoaded m1 := by rw [em1]; exact codeLoaded_write64 hCLa w1' _
  have hCL2 : (P Pl.pl0 hooks0).CodeLoaded m2 := by rw [em2]; exact codeLoaded_write64 hCL1 w2' _
  show Alw cpu (P Pl.pl0 hooks0) (mkS s0 (Pl.pl0.base + BitVec.ofNat 64 10012) s0.regs.regs sp0 s0.pstate M1
    s0.vregs.regs) (Safe [])
  -- stp x29, x30, [sp, #-32]!
  refine Alw.mk hrun (c_10012 hP hCL) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [← eA]; exact (sat64_read hS).2.2)
    (by rw [← eA]; exact (sat64_read hS').2.2)]
  rw [← eA, ← em1, pc4]
  -- str x19, [sp, #16]
  refine Alw.mk hrun (c_10016 hP hCL1) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_str64_sp _ (by decide) _ (by rw [eA]; decide) (sat64_read w2').2.2]
  rw [← em2, pc4]
  -- add x29, sp, #0
  refine Alw.mk hrun (c_10020 hP hCL2) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- cbz x0, 10044
  refine Alw.mk hrun (c_10024 hP hCL2) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_cbz _ (by decide), upd_ne _ _ (by decide), r0_x0, if_neg (by decide), pc4]
  -- nop; adr x8, OPENSSL_memory_free (the relaxed GOT access)
  have h1r : T.relocAt? 10028 =
      some ⟨10028, .adrGotPage, "OPENSSL_memory_free", 0, false⟩ := by decide +kernel
  have h2r : T.relocAt? (10028 + 4) =
      some ⟨10032, .ld64GotLo12Nc, "OPENSSL_memory_free", 0, false⟩ := by decide +kernel
  have hgp : T.gotPairAt 10028 = true := Pl.got_pair
  have hw1 : T.wordAt 10028 = 0x90000008#32 := wordAt_of_slice sl_mem 34 (by decide)
  have hw2 : T.wordAt (10028 + 4) = 0xf9400108#32 := wordAt_of_slice sl_mem 35 (by decide)
  have ht : T.target Pl.pl0 ⟨10028, .adrGotPage, "OPENSSL_memory_free", 0, false⟩ =
      Pl.pl0.ρ "OPENSSL_memory_free" := target_extern rfl rfl (by decide +kernel)
  obtain ⟨hn, s1, -, -, -⟩ := got_site hP hCL2 h1r h2r hgp hw1 hw2 (n := 8#5) (by decide)
  obtain ⟨f1, f2⟩ := s1 Pl.relax_free
  refine Alw.mk hrun f1 (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_nop, pc4]
  refine Alw.mk hrun f2 (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4, BitVec.add_comm (Pl.pl0.base + _),
    BitVec.sub_add_cancel, ht]
  -- cbz x8, 10056 (not taken)
  refine Alw.mk hrun (c_10036 hP hCL2) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_cbz _ (by decide), upd_same, if_neg Pl.rho_free_ne, pc4]
  -- bl OPENSSL_memory_free (an undefined weak reference: the next instruction)
  refine Alw.mk hrun (c_10040 hP hCL2 Pl.undef_free) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_bl, pc4]
  -- ldr x19, [sp, #16]
  refine Alw.mk hrun (c_10044 hP hCL2) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_ldr64_sp _ (by decide) _ (by rw [eA]; decide) (sat64_read w3).2.1, (sat64_read w3).1, pc4]
  -- ldp x29, x30, [sp], #32
  refine Alw.mk hrun (c_10048 hP hCL2) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ (by rw [eA]; decide) (sat64_read w3a).2.1
    (sat64_read w3b).2.1, (sat64_read w3a).1, (sat64_read w3b).1, pc4]
  -- ret
  refine Alw.mk hrun (c_10052 hP hCL2) (safe_mkS _ _ _ _ _ _) ?_
  rw [ex_ret, upd_same, r0_x30]
  refine Alw.halt hrun ?_ ?_ (safe_mkS _ _ _ _ _ _) ⟨rfl, ?_, ?_, ?_⟩
  · show V2.fetchMem V2.isa (P Pl.pl0 hooks0) m2 lrA = none
    unfold V2.fetchMem
    rw [externAt_lr']
    simp
    intro h; exact absurd h (by decide)
  · exact externAt_lr'
  · intro h; cases h
  · intro c h; cases h
  · intro h; cases h

end AeadNoLeaksDisp
end

section
/-! # `internalOkAll "OPENSSL_free"` is false

The environment: the non-vacuity witness's (`env1`, `hooks0`) with the placement `Pl.pl0`, which relaxes the GOT access
to the weak reference `OPENSSL_memory_free` to `nop; adr x8, OPENSSL_memory_free`. The entry state `s0`: `OPENSSL_free`
called on a 0-byte `OPENSSL_malloc` block, the thread holding no blocks. The code skips the free path (`x8 ≠ 0`),
returns with the trace unchanged, and the postcondition asks the block to have been freed. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksDisp

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 (lib withData)
open AeadNoLeaksNonvac

theorem lookup_free : lookup "OPENSSL_free" bsslAeadText.symbols = some 10012 := by decide +kernel

theorem fr_free : AeadNoLeaksBoringssl.fr "OPENSSL_free" = 4128 := by decide +kernel

/-- No return of the call satisfies the postcondition. -/
theorem not_post {sf : State} (hs : Safe [] sf) :
    ¬ (sf.mem ⊨ (withData Pl.pl0 (AeadNoLeaksBoringssl.opensslFreeSpec 4128 AeadNoLeaksBoringssl.repC cpu0 env1)).post
      (AeadNoLeaksBoringssl.TlBlocks.none, pBlk, 0) s0 sf ∗ emp) := by
  intro h
  simp only [withData, AeadNoLeaksBoringssl.opensslFreeSpec] at h
  rw [sepConj_emp, if_neg (by decide), sepConj_assoc] at h
  unfold AeadNoLeaksBoringssl.libAfter at h
  rw [sepExists_sepConj] at h
  obtain ⟨o', ho'⟩ := sat_sepExists.mp h
  rw [sepConj_assoc, sat_pure_sep] at ho'
  obtain ⟨⟨hok, L, htr, _, _, hnet⟩, _⟩ := ho'
  have e : o' = AeadNoLeaksBoringssl.TlBlocks.none := hok
  subst e
  have hL : L = [] := by
    have := htr
    rw [hs.1, s0_trace, List.nil_append] at this
    cases L with
    | nil => rfl
    | cons x L => simp at this
  subst hL
  obtain ⟨-, -, hrep⟩ := hnet
  have := congrFun hrep (pBlk - 8#64)
  simp [Libc.AllocLog.Blocks.sizeAt, AeadNoLeaksBoringssl.TlBlocks.blocks] at this

theorem not_free : ¬ AeadNoLeaksBoringssl.internalOkAll "OPENSSL_free"
    (AeadNoLeaksBoringssl.opensslFreeSpec (AeadNoLeaksBoringssl.fr "OPENSSL_free") AeadNoLeaksBoringssl.repC) := by
  intro h
  have hs := h.2 cpu0 env1 hooks0 envOk
  rw [fr_free] at hs
  have hent : lib.fnAddr env1.pl "OPENSSL_free" = s0.pc := by
    rw [fnAddr_of lookup_free]; rfl
  have hr := hs (AeadNoLeaksBoringssl.TlBlocks.none, pBlk, 0) emp s0 hent.symm rfl pre_sat s0_aligned
    codeLoaded
  obtain ⟨sf, hst, hout⟩ := hr
  have hsafe := free_alw cpu0 sf hst
  rcases hout with ⟨-, -, hpost⟩ | ⟨hp, -⟩ | ⟨c, hc, -⟩ | ⟨ho, -⟩
  · exact not_post hsafe hpost
  · exact hsafe.2.1 hp
  · exact hsafe.2.2.1 c hc
  · exact hsafe.2.2.2 ho

theorem not_both : ¬ (AeadNoLeaksBoringssl.internalOkAll "OPENSSL_malloc"
      (AeadNoLeaksBoringssl.opensslMallocSpec (AeadNoLeaksBoringssl.fr "OPENSSL_malloc") AeadNoLeaksBoringssl.repC) ∧
    AeadNoLeaksBoringssl.internalOkAll "OPENSSL_free"
      (AeadNoLeaksBoringssl.opensslFreeSpec (AeadNoLeaksBoringssl.fr "OPENSSL_free") AeadNoLeaksBoringssl.repC)) :=
  fun h => not_free h.2

end AeadNoLeaksDisp
end

open AeadNoLeaksBoringssl in
theorem solution : ¬ (internalOkAll "OPENSSL_malloc" (opensslMallocSpec (fr "OPENSSL_malloc") repC) ∧
    internalOkAll "OPENSSL_free" (opensslFreeSpec (fr "OPENSSL_free") repC)) :=
  AeadNoLeaksDisp.not_both
