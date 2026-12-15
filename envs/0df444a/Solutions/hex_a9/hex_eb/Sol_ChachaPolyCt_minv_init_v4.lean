-- Prove2me | solution 1 for ChachaPolyCt.minv_init_v4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T02:45:02.958654+00:00
-- url     : https://prove2.me/submissions/c2e1da93-b76d-484d-97ab-33df788e2df7

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4

section
section
open ChachaPolyCt

namespace Q812I2

open Arm64 Mng ChachaPolyCt

theorem stateInv_empty (brk0 : BitVec 64) (hmin : PURE_MMAP_MIN_ADDR ≤ brk0.toNat) :
    StateInv (MallocngState.empty brk0) := by
  unfold StateInv MallocngState.empty META_AREA_NSLOTS
  dsimp only
  refine ⟨by omega, by omega, by simp, by simp, by simp, by simp, ?_, ?_, ?_, hmin,
    Nat.le_refl _, by omega, ?_, ?_, ?_, ?_, List.nodup_nil, ?_, List.nodup_nil, ?_,
    List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; omega
  · intro h; omega
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro ⟨h0, _⟩; exact False.elim (h0 rfl)
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro _ h; nomatch h
  · intro _ h; nomatch h
  · intro _ hm; cases hm
  · intro _ hm; cases hm
  · intro _ hg; cases hg
  · intro _ hg; cases hg
  · intro sc hsc
    simp only [List.getElem_replicate]
    refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
    · intro _ h; nomatch h
    · intro _ h; nomatch h
    · intro _ h; nomatch h
  · exact ⟨List.nodup_nil, fun _ hg => nomatch hg⟩
  · exact ⟨fun h => by simp at h, by simp, by simp, by simp⟩

theorem ctx_toNat (j : Nat) (hj : j < 0x3a0) :
    (mallocCtxAddr + BitVec.ofNat 64 j).toNat = 0x1011218 + j := by
  unfold mallocCtxAddr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem zeroAt (m : Memory)
    (hz : ∀ a, HeapStatic a → IsRw m a ∧ m.read8 a = 0#8)
    (k : Nat) (bs : List (BitVec 8)) (hk : k + bs.length ≤ 0x3a0) (hbs : ∀ x ∈ bs, x = 0#8) :
    BytesAt m (mallocCtxAddr + BitVec.ofNat 64 k) bs := by
  intro i hi
  have he : mallocCtxAddr + BitVec.ofNat 64 k + BitVec.ofNat 64 i =
      mallocCtxAddr + BitVec.ofNat 64 (k + i) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [he]
  have hs : HeapStatic (mallocCtxAddr + BitVec.ofNat 64 (k + i)) := by
    left
    unfold InRange
    rw [ctx_toNat _ (by omega)]
    unfold mallocCtxAddr
    simp
    omega
  obtain ⟨h1, h2⟩ := hz _ hs
  refine ⟨h1, ?_⟩
  rw [h2, hbs _ (List.getElem_mem hi)]

theorem le64_zero : ∀ x ∈ leBytes64 0#64, x = 0#8 := by
  decide

theorem le32_zero : ∀ x ∈ leBytes32 0#32, x = 0#8 := by
  decide

theorem lockAt (m : Memory)
    (hz : ∀ a, HeapStatic a → IsRw m a ∧ m.read8 a = 0#8) :
    U32At m mallocLockAddr 0#32 ∧ U32At m mallocReplacedAddr 0#32 := by
  constructor
  · intro i hi
    have hi' : i < 4 := by simpa [leBytes32] using hi
    have hs : HeapStatic (mallocLockAddr + BitVec.ofNat 64 i) := by
      right; left
      unfold InRange mallocLockAddr
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp
      omega
    obtain ⟨h1, h2⟩ := hz _ hs
    refine ⟨h1, ?_⟩
    rw [h2]
    exact (le32_zero _ (List.getElem_mem hi)).symm
  · intro i hi
    have hi' : i < 4 := by simpa [leBytes32] using hi
    have hs : HeapStatic (mallocReplacedAddr + BitVec.ofNat 64 i) := by
      right; right
      unfold InRange mallocReplacedAddr
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp
      omega
    obtain ⟨h1, h2⟩ := hz _ hs
    refine ⟨h1, ?_⟩
    rw [h2]
    exact (le32_zero _ (List.getElem_mem hi)).symm

theorem ctxRep_empty (m : Memory) (brk0 : BitVec 64)
    (hz : ∀ a, HeapStatic a → IsRw m a ∧ m.read8 a = 0#8) :
    CtxRep m (MallocngState.empty brk0) := by
  have z64 : ∀ k, k + 8 ≤ 0x3a0 → U64At m (mallocCtxAddr + BitVec.ofNat 64 k) 0#64 :=
    fun k hk => zeroAt m hz k _ (by simpa [leBytes64] using hk) le64_zero
  have z32 : ∀ k, k + 4 ≤ 0x3a0 → U32At m (mallocCtxAddr + BitVec.ofNat 64 k) 0#32 :=
    fun k hk => zeroAt m hz k _ (by simpa [leBytes32] using hk) le32_zero
  have z1 : ∀ k, k + 1 ≤ 0x3a0 → BytesAt m (mallocCtxAddr + BitVec.ofNat 64 k) [0#8] :=
    fun k hk => zeroAt m hz k _ (by simpa using hk) (by simp)
  have h0 : mallocCtxAddr = mallocCtxAddr + BitVec.ofNat 64 0 := by simp
  unfold CtxRep MallocngState.empty
  dsimp only
  refine ⟨?_, z32 8 (by omega), z32 12 (by omega), z64 0x10 (by omega), z64 0x18 (by omega),
    z64 0x20 (by omega), z64 0x28 (by omega), z64 0x30 (by omega), z64 0x38 (by omega),
    z64 0x40 (by omega), z64 0x48 (by omega), ?_, ?_, ?_, ?_, z1 0x390 (by omega),
    zeroAt m hz 0x391 _ (by simp) (by simp), z64 0x398 (by omega), lockAt m hz⟩
  · rw [h0]; exact z64 0 (by omega)
  · intro sc hsc
    have hr : (List.replicate 48 ([] : List Nat)).getD sc [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hsc]
    have : activeHeadMeta (MallocngState.empty brk0) sc = 0#64 := by
      unfold activeHeadMeta
      show (match ((List.replicate 48 ([] : List Nat)).getD sc []).head? with
        | none => 0#64
        | some gid => match ([] : List GroupDesc).find? (fun g => g.groupId == gid) with
          | some g => g.metaAddr
          | none => 0#64) = 0#64
      rw [hr]; rfl
    unfold MallocngState.empty at this
    rw [this]; exact z64 _ (by omega)
  · intro sc hsc
    have : (List.replicate 48 (0#64)).getD sc 0#64 = 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hsc]
    rw [this]; exact z64 _ (by omega)
  · intro i hi
    have : (List.replicate 32 (0#8)).getD i 0#8 = 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi]
    rw [this]; exact z1 _ (by omega)
  · intro i hi
    have : (List.replicate 32 (0#8)).getD i 0#8 = 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi]
    rw [this]; exact z1 _ (by omega)

end Q812I2

end
end

section
section
/-!
# q812: generic facts about `MInv_v3` and `MExtra3`

Transfers between `MInv_v3`/`MInvZ_v3` and `MInv_v2`/`MInvZ_v2`, and preservation of `MExtra3`
under memory changes that keep permissions and VM metadata, and under pure-state changes that keep
every group's mapping (`groupAddr`, `mapPages`) and the `meta` bookkeeping.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X3

/-! ## Unpacking and packing -/

/-! ## `isAnon` is a function of `vmMeta` -/

/-! ## `MExtra3` under memory changes -/

/-! ## `MExtra3` under pure-state changes -/

end Q812X3

end
end

section
section
/-! q812: the start state satisfies `MInv_v3` (`ChachaPolyCt.minv_init_v3`): `Init2`'s witness
(the empty pure state, no reservations) and `MExtra3` for it: no groups, no `meta_area` pages, an
empty ring, no uncarved pages, an empty break area, and `others` mapped by `HeapEnvOk`. -/

open ChachaPolyCt Arm64 Mng

namespace Q812I3

theorem mextra3_empty (env : HeapEnv) (s : State) (brk0 : BitVec 64)
    (hoth : ∀ a, env.others a → (s.mem.perm a).isSome) :
    MExtra3 env s (MallocngState.empty brk0) [] := by
  unfold MExtra3
  refine ⟨fun g hg => (by cases hg), hoth, fun h => absurd h (by simp [MallocngState.empty]), ?_, ?_⟩
  · intro a h
    rcases h with ⟨r, hr, _⟩ | ⟨h1, h2⟩
    · cases hr
    · simp only [MallocngState.empty] at h1 h2
      have : brk0.toNat ≤ Arm64.pageAlignUp brk0.toNat := by
        simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]
        omega
      omega
  · simp [MetaAccounted, MallocngState.empty]

end Q812I3

end
end

section
section
/-!
# q812: generic facts about `MInv_v4` and `AvailNotLazy`

Transfers between `MInv_v4`/`MInvZ_v4` and `MInv_v3`/`MInvZ_v3`, and preservation of `AvailNotLazy`
under memory changes that keep VM metadata (or only clear `lazyFree`), under `HeapFrame`, and under
pure-state changes that keep `availMetaAreas` and `availMetaAreaBrk`.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X4

/-! ## Unpacking and packing -/

/-! ## `isLazyFree` is a function of `vmMeta` -/

/-! ## `AvailNotLazy` under memory changes -/

/-! ## `AvailNotLazy` under pure-state changes -/

/-- `AvailNotLazy` holds trivially with no uncarved pages. -/
theorem availNotLazy_zero {s : State} {st : MallocngState} (h0 : st.availMetaAreas = 0) :
    AvailNotLazy s st := by
  intro i hi
  rw [h0] at hi
  exact absurd hi (Nat.not_lt_zero _)

end Q812X4

end
end

section
section
/-! q812: the start state satisfies `MInv_v4` (`ChachaPolyCt.minv_init_v4`): `Init3`'s witness
(the empty pure state, no reservations); the empty state has no uncarved `meta_area` pages, so
`AvailNotLazy` is vacuous. -/

open ChachaPolyCt Arm64 Mng

theorem ChachaPolyCt.minv_init_v4_dev :
    ∀ env s R b n t I T, HeapInit s → HeapEnvOk_v2 env s →
      b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail → MappedWithin s.mem I T →
      HeapVaFits R n t I T → MInv_v4 env [] R b n t s := by
  intro env s R b n t I T hinit henv hphys hmap hva
  obtain ⟨_, _, hz, h3, h48, hauxv, _, hbrk, hbrkS⟩ := hinit
  have hmin : Mng.PURE_MMAP_MIN_ADDR ≤ s.os.brkStart.toNat := by
    unfold Mng.PURE_MMAP_MIN_ADDR; omega
  refine ⟨Mng.MallocngState.empty s.os.brkStart, [], Q812I2.stateInv_empty _ hmin, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, h3, h48,
    Q812I3.mextra3_empty env s _ henv.1.1, Q812X4.availNotLazy_zero rfl⟩
  · -- MExtraInv
    refine ⟨?_, ?_, ?_⟩ <;> intro g hg <;> cases hg
  · -- NoEmptyTrimmed
    intro g hg; cases hg
  · -- MRep
    refine ⟨Q812I2.ctxRep_empty _ _ hz, ?_, ?_, ?_, ?_, hbrk, rfl⟩
    · intro ma hma; cases hma
    · intro i hi; exact absurd hi (by simp [Mng.MallocngState.empty])
    · intro g hg; cases hg
    · intro i hi; exact absurd hi (by simp [Mng.MallocngState.empty])
  · -- MSep
    have hnone : ∀ a, ¬ InMRegion (Mng.MallocngState.empty s.os.brkStart) [] a := by
      intro a ha
      rcases ha with ⟨g, hg, _⟩ | ⟨ma, hma, _⟩ | ⟨r, hr, _⟩ | ⟨h1, h2⟩
      · cases hg
      · cases hma
      · cases hr
      · simp only [Mng.MallocngState.empty] at h1 h2
        have : s.os.brkStart.toNat ≤ Arm64.pageAlignUp s.os.brkStart.toNat := by
          simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]
          omega
        omega
    refine ⟨fun a ha => absurd ha (hnone a), ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · intro g hg; cases hg
    · intro a ha; exact absurd (Or.inl ha) (hnone a)
    · intro i _ hi; simp at hi
    · intro a ha; exact absurd (Or.inr (Or.inr (Or.inl ha))) (hnone a)
    · intro a ha; exact absurd (Or.inr (Or.inl ha)) (hnone a)
    · intro k hk; simp at hk
  · -- MAbs
    simp [MAbs, userBlocks, Mng.MallocngState.empty]
  · -- HeapLive
    exact ⟨List.Pairwise.nil, fun e he => by cases he⟩
  · -- MStart
    intro _
    exact ⟨rfl, henv, hauxv⟩
  · -- MAcct
    obtain ⟨ivs, hl, hs, hc⟩ := hmap
    refine ⟨b, n, t, I, T, ivs, by simp, by simp, by simp, ?_, hl, hs, ?_, hva, ?_⟩
    · simp [mPhys, Mng.MallocngState.empty]; omega
    · intro a ha hp; exact Or.inl (hc a ha hp)
    · simp [Mng.MallocngState.empty]

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ env s R b n t I T, HeapInit s → HeapEnvOk_v2 env s →
      b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail → MappedWithin s.mem I T →
      HeapVaFits R n t I T → MInv_v4 env [] R b n t s := by
  apply ChachaPolyCt.minv_init_v4_dev <;> assumption

end
