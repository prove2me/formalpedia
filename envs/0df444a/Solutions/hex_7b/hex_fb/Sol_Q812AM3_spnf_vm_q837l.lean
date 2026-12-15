-- Prove2me | solution 1 for Q812AM3.spnf_vm_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:09.240121+00:00
-- url     : https://prove2.me/submissions/b699a6a6-a107-4505-b347-3f9619772aae

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Y
/-!
# q812 `__malloc_alloc_meta` (Brief R): a successful `mprotect(P, 4096, PROT_READ|PROT_WRITE)`

`mprotect_ok`: on a page-aligned, all-`protNone` page below `2^48` with `4096` bytes of budget,
`execMprotect` sets the page read-write, charges `4096`, and returns `0`.
Projections of `setPermNonFrozen` (`spnf_perm`, `spnf_vm`, `spnf_rd`), `wrote_spnf`, and the
wrapped memory (`wrap_mp`).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem spnf_cells_pos {m : Memory} {P : BitVec 64} {n : Nat} {q : Perm} {a : BitVec 64}
    (h : (decide ((a - P).toNat < n) && (m.perm a).mapped && !(m.perm a).frozen) = true) :
    (m.setPermNonFrozen P n q).cells a =
      some (some (q, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a) := by
  unfold Mem.setPermNonFrozen; dsimp only; rw [if_pos h]

theorem spnf_cells_neg {m : Memory} {P : BitVec 64} {n : Nat} {q : Perm} {a : BitVec 64}
    (h : ¬ (decide ((a - P).toNat < n) && (m.perm a).mapped && !(m.perm a).frozen) = true) :
    (m.setPermNonFrozen P n q).cells a = m.cells a := by
  unfold Mem.setPermNonFrozen; dsimp only; rw [if_neg h]

theorem spnf_vm_q837l_oai (m : Memory) (P : BitVec 64) (n : Nat) (q : Perm) (a : BitVec 64) :
    (m.setPermNonFrozen P n q).vmMeta a = m.vmMeta a := by
  by_cases h : (decide ((a - P).toNat < n) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hm : (m.perm a).isSome = true := by simp only [Bool.and_eq_true] at h; exact h.1.2
    unfold Mem.vmMeta; rw [spnf_cells_pos h]
    unfold Mem.isLazyFree Mem.isAnon
    unfold Mem.perm at hm
    rcases hc : m.cells a with _ | ⟨_ | ⟨pp, v⟩, bb⟩
    · rw [hc] at hm; simp at hm
    · rw [hc] at hm; simp at hm
    · cases v; rfl
  · unfold Mem.vmMeta; rw [spnf_cells_neg h]

end Q812AM3
end

theorem solution : type_of% @Q812AM3.spnf_vm_q837l_oai := @Q812AM3.spnf_vm_q837l_oai
