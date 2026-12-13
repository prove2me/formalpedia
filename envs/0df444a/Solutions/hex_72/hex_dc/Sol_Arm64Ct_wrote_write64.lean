-- Prove2me | solution 1 for Arm64Ct.wrote_write64
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:26.350657+00:00
-- url     : https://prove2.me/submissions/2627c0b1-a035-4161-a975-d704f3d99851

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2

theorem wrote_refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Same-set transitivity. -/
theorem wrote_trans' {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem isRw_of_wrote {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · exact vmMeta_write8_ne m a x v e

theorem wrote_w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩

theorem wrote_next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : ∀ i, i < n → A (a + BitVec.ofNat 64 i)) (h : RwN m a n) (hi : i < n)
    (v : BitVec 8) : Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  wrote_trans' w (wrote_w8 v (ha i hi) (isRw_of_wrote w (h i hi)))

theorem wrote_write64 {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') (a v : BitVec 64)
    (hrw : RwN m' a 8) (hA : ∀ i, i < 8 → A (a + BitVec.ofNat 64 i)) :
    Wrote A m (m'.write64 a v) := by
  refine wrote_trans' h ?_
  unfold Mem.write64
  exact wrote_next (wrote_next (wrote_next (wrote_next (wrote_next (wrote_next (wrote_next
    (wrote_next (wrote_refl A m') hA hrw (i := 0) (by omega) _) hA hrw (i := 1) (by omega) _)
    hA hrw (i := 2) (by omega) _) hA hrw (i := 3) (by omega) _) hA hrw (i := 4) (by omega) _)
    hA hrw (i := 5) (by omega) _) hA hrw (i := 6) (by omega) _) hA hrw (i := 7) (by omega) _

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem wrote_write64_dev : type_of% @Arm64Ct.PartD.wrote_write64 := @Arm64Ct.PartD.wrote_write64

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') (a v : BitVec 64)
    (hrw : RwN m' a 8) (hA : ∀ i, i < 8 → A (a + BitVec.ofNat 64 i)) :
    Wrote A m (m'.write64 a v) := by
  apply Arm64Ct.DevD.wrote_write64_dev <;> assumption

end
