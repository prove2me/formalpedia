-- Prove2me | solution 1 for ChachaPolyCt.Inst.isRw_of_perm_vmMeta
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:46.857827+00:00
-- url     : https://prove2.me/submissions/b3ce4cb3-d137-4f47-bb12-248be7a73b3d

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

section
section
/-!
# Instance layer, part A: the loaded image, the shared environment, the static layout

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `ImageLoaded`, code at
`0x1001000`, `EnvOk`/`EnvKept`, the image's fixed static regions and the return-site table.
Lifted from q770 (Env), q772 (Common), q789 (Compose, SealErrBase), q793, q794 (Bridge) and
q812 (Wrap, Calloc4, ReallocC, Frame2, AllocMetaV3_A, Realloc3W).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Helpers -/

theorem h_metaReadable_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-! ## Layout facts -/

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

theorem isRw_of_perm_vmMeta_dev {m m' : Memory} {a : BitVec 64} (hm : IsRw m a)
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) : IsRw m' a :=
  ⟨hp.trans hm.1, h_metaReadable_of hp hv hm.2⟩

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {m m' : Memory} {a : BitVec 64} (hm : IsRw m a)
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) : IsRw m' a := by
  apply ChachaPolyCt.Inst.isRw_of_perm_vmMeta_dev <;> assumption

end
