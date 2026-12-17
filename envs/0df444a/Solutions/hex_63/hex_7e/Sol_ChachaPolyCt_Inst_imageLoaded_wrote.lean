-- Prove2me | solution 1 for ChachaPolyCt.Inst.imageLoaded_wrote
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:40.067341+00:00
-- url     : https://prove2.me/submissions/589b91e2-976d-47d5-991e-6169d2191f6f

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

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

theorem h_toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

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

theorem h_got_in (i : Nat) (hi : i < gotLen) : InGot (gotAddr + BitVec.ofNat 64 i) := by
  have hi' : i < 0x68 := hi
  unfold InGot
  rw [h_toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
  exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

theorem imageLoaded_wrote_dev {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Arm64Ct.Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x)
    (hrw : ∀ x, A x → IsRw s.mem x) : ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    refine ⟨(w.perm _).trans a, h_metaReadable_of (w.perm _) (w.vm _) b, (w.rd _ ?_).trans c⟩
    intro ha
    have hp := (hrw _ ha).1
    rw [a] at hp
    have e : r.perm = Perm.rw := Option.some.inj hp
    rw [e] at hfr
    exact absurd hfr (by decide)
  · obtain ⟨a, b, c⟩ := h.2 i hi
    exact ⟨(w.perm _).trans a, h_metaReadable_of (w.perm _) (w.vm _) b,
      (w.rd _ fun ha => hg _ ha (h_got_in i hi)).trans c⟩

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Arm64Ct.Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x)
    (hrw : ∀ x, A x → IsRw s.mem x) : ImageLoaded s' := by
  apply ChachaPolyCt.Inst.imageLoaded_wrote_dev <;> assumption

end
