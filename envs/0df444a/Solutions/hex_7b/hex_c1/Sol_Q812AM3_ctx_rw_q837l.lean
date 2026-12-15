-- Prove2me | solution 1 for Q812AM3.ctx_rw_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:48.057796+00:00
-- url     : https://prove2.me/submissions/7a2508ed-1e7f-40de-a23a-43e782070ee2

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem ctx_rw_q837l_oai {m : Memory} {st : MallocngState} (h : CtxRep m st) {a : BitVec 64}
    (ha : HeapStatic a) : IsRw m a := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at ha
  rcases ha with ha | ha | ha
  · have hx : ∃ o, o < 0x3a0 ∧ a = 0x1011218#64 + BitVec.ofNat 64 o :=
      ⟨a.toNat - 0x1011218, by
        have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl; omega, by
        apply BitVec.eq_of_toNat_eq
        have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
        rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    have g8 : ∀ (c : Nat) (v : BitVec 64), U64At m (mallocCtxAddr + BitVec.ofNat 64 c) v →
        c ≤ o → o < c + 8 → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c v hu h1 h2
      have := (hu (o - c) (by simp [leBytes64]; omega)).1
      rwa [add_ofNat_add_q837l, show c + (o - c) = o by omega] at this
    have g4 : ∀ (c : Nat) (v : BitVec 32), U32At m (mallocCtxAddr + BitVec.ofNat 64 c) v →
        c ≤ o → o < c + 4 → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c v hu h1 h2
      have := (hu (o - c) (by simp [leBytes32]; omega)).1
      rwa [add_ofNat_add_q837l, show c + (o - c) = o by omega] at this
    have g1 : ∀ (c : Nat) (bs : List (BitVec 8)), BytesAt m (mallocCtxAddr + BitVec.ofNat 64 c) bs →
        c ≤ o → o < c + bs.length → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c bs hu h1 h2
      have := (hu (o - c) (by omega)).1
      rwa [add_ofNat_add_q837l, show c + (o - c) = o by omega] at this
    have z : mallocCtxAddr = mallocCtxAddr + BitVec.ofNat 64 0 := by simp
    by_cases o0 : o < 8
    · exact g8 0 _ (by rw [← z]; exact c1) (by omega) (by omega)
    by_cases o1 : o < 0xc
    · exact g4 8 _ c2 (by omega) (by omega)
    by_cases o2 : o < 0x10
    · exact g4 0xc _ c3 (by omega) (by omega)
    by_cases o3 : o < 0x18
    · exact g8 0x10 _ c4 (by omega) (by omega)
    by_cases o4 : o < 0x20
    · exact g8 0x18 _ c5 (by omega) (by omega)
    by_cases o5 : o < 0x28
    · exact g8 0x20 _ c6 (by omega) (by omega)
    by_cases o6 : o < 0x30
    · exact g8 0x28 _ c7 (by omega) (by omega)
    by_cases o7 : o < 0x38
    · exact g8 0x30 _ c8 (by omega) (by omega)
    by_cases o8 : o < 0x40
    · exact g8 0x38 _ c9 (by omega) (by omega)
    by_cases o9 : o < 0x48
    · exact g8 0x40 _ c10 (by omega) (by omega)
    by_cases o10 : o < 0x50
    · exact g8 0x48 _ c11 (by omega) (by omega)
    by_cases o11 : o < 0x1d0
    · exact g8 (0x50 + 8 * ((o - 0x50) / 8)) _ (c12 ((o - 0x50) / 8) (by omega)) (by omega)
        (by omega)
    by_cases o12 : o < 0x350
    · exact g8 (0x1d0 + 8 * ((o - 0x1d0) / 8)) _ (c13 ((o - 0x1d0) / 8) (by omega)) (by omega)
        (by omega)
    by_cases o13 : o < 0x370
    · exact g1 (0x350 + (o - 0x350)) _ (c14 (o - 0x350) (by omega)) (by omega) (by simp; omega)
    by_cases o14 : o < 0x390
    · exact g1 (0x370 + (o - 0x370)) _ (c15 (o - 0x370) (by omega)) (by omega) (by simp; omega)
    by_cases o15 : o < 0x391
    · exact g1 0x390 _ c16 (by omega) (by simp; omega)
    by_cases o16 : o < 0x398
    · exact g1 0x391 _ c17 (by omega) (by simp; omega)
    · exact g8 0x398 _ c18 (by omega) (by omega)
  · have hx : ∃ o, o < 4 ∧ a = mallocLockAddr + BitVec.ofNat 64 o :=
      ⟨a.toNat - 0x1011000, by
        have : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl; omega, by
        apply BitVec.eq_of_toNat_eq
        have : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl
        simp only [mallocLockAddr]; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    exact (c19 o (by simp [leBytes32]; omega)).1
  · have hx : ∃ o, o < 4 ∧ a = mallocReplacedAddr + BitVec.ofNat 64 o :=
      ⟨a.toNat - 0x1011004, by
        have : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl; omega, by
        apply BitVec.eq_of_toNat_eq
        have : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl
        simp only [mallocReplacedAddr]; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    exact (c20 o (by simp [leBytes32]; omega)).1

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.ctx_rw_q837l_oai := @Q812AM3.ctx_rw_q837l_oai
