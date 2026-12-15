-- Prove2me | solution 1 for Q812L2.allPerm_congr_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:23.503911+00:00
-- url     : https://prove2.me/submissions/09c70643-5d16-4b2d-ae9a-2b0d9fd0d6bc

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

section
-- module Solutions.Q837L.Q812.L2Kern
/-!
# q812 level 2: the kernel's allocator calls under `KernelOk` (Brief K, item 3)

- `k_brk`, `k_munmap`, `k_mprotect`: under `KernelOk k` the kernel's result at a `brk`, `munmap`,
  `mprotect` call is the deterministic function of upstream's table; `k_mmap`: at an `mmap` call
  it is a transition of `execMmapRel`.
- `KRet s s'`: `s'` is a normal return of a system call at `s` (only `x0`, memory and the OS
  state changed, pc + 4); `mmap_ret`, `munmap_ret`, `mprotect_ret`, `brk_ret`: every outcome of
  these calls in which the process keeps running is a `KRet`.
- `munmap_eq`, `mprotect_eq`, `brk_eq`: the cross-run equality of the returned `x0` and of the
  status of the non-placing calls, from the two runs' agreement on what the call reads (the
  `PlacementView`: arguments, perms, VM metadata, `physMemAvail`, status; for `brk` also `brk`
  and `brkStart`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

/-! ## The kernel's relation at each call -/

/-! ## Normal returns -/

/-! ## Cross-run equality of the non-placing calls -/

theorem allPerm_congr_q837l_oai {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m₁.allPerm p a n = m₂.allPerm p a n
  | 0, _ => rfl
  | n + 1, a => by
    unfold Mem.allPerm
    rw [hp a, allPerm_congr_q837l_oai hp p n]

/-! ## One allocator `svc #0` in both runs, on the `SV` view -/

end Q812L2
end

theorem solution : type_of% @Q812L2.allPerm_congr_q837l_oai := @Q812L2.allPerm_congr_q837l_oai
