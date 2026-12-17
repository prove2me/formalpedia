-- Prove2me | solution 1 for ChachaPolyCt.ml2_allocSlotOk_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:13:07.204754+00:00
-- url     : https://prove2.me/submissions/0d1a83f1-92fb-49ca-8581-5c232fe1ce52

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000
import Theorems.hex_9d.hex_ee.Thm_Q812AS_allocSlot_dev29_q851l

section
-- module Solutions.Q851L.Q772.Common
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

end Q772
end

section
-- module Solutions.Q851L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-! ## `frame` and `bound` -/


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

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem rwN_write8 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 8)
    (h : RwN m x n) : RwN (m.write8 a v) x n := fun i hi => isRw_write8 _ _ _ _ (h i hi)

end Q772
end

section
-- module Solutions.Q851L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open Arm64 ChachaPolyCt

namespace Q772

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


theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw (hx i hi)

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

theorem Wrote.w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩

theorem Wrote.next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : InSet A a n) (h : RwN m a n) (hi : i < n) (v : BitVec 8) :
    Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  w.trans (Wrote.w8 v (ha i hi) (w.isRw (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

theorem Wrote.w64 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _


end Q772
end

section
-- module Solutions.Q851L.Q812.Frame2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd (by rw [hab]; exact List.mem_map_of_mem hb') hn.1
    · subst hb'; exact absurd (by rw [← hab]; exact List.mem_map_of_mem ha') hn.1
    · exact nodup_map_inj hn.2 ha' hb' hab

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

theorem toNat_add_ofNat (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Nat.mod_eq_of_lt h

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_ids {st : MallocngState} (hsi : StateInv st) : (st.groups.map GroupDesc.groupId).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_freeMeta {st : MallocngState} (hsi : StateInv st) :
    ∀ m ∈ st.freeMetaRing, m ≠ 0#64 ∧ ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

theorem gfacts {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1


theorem wf_slot {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩

theorem parent_of {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add, toNat_add_ofNat]
  omega

theorem slotInt_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega

theorem child_geom {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem fp_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩


/-! ## User blocks -/

theorem mem_userBlocks {st : MallocngState} {e : BitVec 64 × Nat} (he : e ∈ userBlocks st) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ e = (h.slotAddr j + BitVec.ofNat 64 (16 * off), req) := by
  unfold userBlocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨h, hh, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨sl, j⟩, hx, hfx⟩ := he
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hx
  obtain ⟨hj, hsl⟩ := hx
  cases sl with
  | free _ => simp at hfx
  | nestedGroup _ _ _ => simp at hfx
  | userAlloc aid req off =>
    simp only [Option.some.injEq] at hfx
    exact ⟨h, hh, j, hj, aid, req, off, hsl, hfx.symm⟩

theorem live_slot {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts (si_wf hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega

theorem live_top {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) : InTopGroup st a := by
  obtain ⟨h, hh, j, hj, _, _, _, _, hb, hin⟩ := live_slot hsi habs ha
  exact fp_top hsi _ h hh (Nat.lt_succ_self _) (slotInt_fp hsi hh hj hb hin)

theorem meta_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {a : BitVec 64}
    (ha : InMetaArea st a) : ¬ InLive L a := by
  intro hl
  have ht := live_top hsi habs hl
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a ha with h | h
  · exact h3.1 h
  · exact h3.2 h


/-! ## Memory transfer -/

theorem metaReadable_eq {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  rcases hc : m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;> simp_all

theorem readLe_congr {m m' : Memory} :
    ∀ n (a : BitVec 64), (∀ j < n, m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) →
      readLe m' a n = readLe m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold readLe
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have e : ∀ j, a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := fun j => by bv_omega
    have hr : readLe m' (a + 1#64) n = readLe m (a + 1#64) n := by
      apply readLe_congr n (a + 1#64)
      intro j hj
      have := h (j + 1) (by omega)
      rw [e, this]
    rw [h0, hr]

theorem len_leBytes64 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl
theorem len_leBytes32 (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
theorem len_leBytes16 (v : BitVec 16) : (leBytes16 v).length = 2 := rfl

/-! ## Groups in memory -/

theorem sa_sub4 (g : GroupDesc) (idx : Nat) :
    g.slotAddr idx - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off_sub4 (g : GroupDesc) (idx o : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * o) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride + 16 * o) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off (g : GroupDesc) (idx x : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 x = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + x) := by
  unfold GroupDesc.slotAddr; rw [add_ofNat_add]

theorem se_sub5 (g : GroupDesc) (idx : Nat) :
    g.slotEndAddr idx - 5#64 = g.groupAddr + BitVec.ofNat 64 (7 + idx * g.stride + g.stride) := by
  unfold GroupDesc.slotEndAddr; rw [Nat.succ_mul]; bv_omega


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

theorem libc_image {a : BitVec 64} (h : InRange libcAddr 0x68 a) : InImage a := by
  simp only [InImage, InRange, libcAddr] at *
  bv_omega

theorem libc_in (j : Nat) (x : Nat) (h : x + j < 0x68) :
    InRange libcAddr 0x68 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := by
  simp only [InRange, libcAddr]; bv_omega

end Q812Fr2
end

section
-- module Solutions.Q851L.Q812.ReallocQa
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-! ## `StateInv` -/

theorem sc_of {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) (idx : Nat)
    (hidx : idx < g.slots.length) :
    SC st g idx (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx))
      (g.slots[idx]'hidx) := by
  have := wf_slot hwf idx hidx
  unfold SC
  split <;> rename_i h <;> rw [h] at this <;> exact this

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

theorem ub_eq (st : MallocngState) : userBlocks st = st.groups.flatMap UB := rfl

end Q812Rq
end

section
-- module Solutions.Q851L.Q812.Calloc3
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

theorem roData_of_loaded {s : State} (h : ImageLoaded s) : RoData s.mem := by
  intro i hi
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, Q772.len_fileBytes]; exact hi)
  rw [hb, Q772.getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact ⟨⟨_, this.1, rfl⟩, this.2.1, this.2.2⟩

theorem units_le : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc ∧ sizeClassUnits sc ≤ 8191 := by
  decide

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q851L.Q812.Extra3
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

theorem isAnon_eq (m : Memory) (a : BitVec 64) :
    m.isAnon a = match m.vmMeta a with
      | some v => v.anon
      | none => false := by
  unfold Mem.isAnon Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isAnon_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isAnon a = m.isAnon a := by
  rw [isAnon_eq, isAnon_eq, h]

/-! ## `MExtra3` under memory changes -/

/-! ## `MExtra3` under pure-state changes -/

end Q812X3
end

section
-- module Solutions.Q851L.Q812.Extra4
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

theorem isLazyFree_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazyFree_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazyFree_eq, isLazyFree_eq, h]

/-! ## `AvailNotLazy` under memory changes -/

/-! ## `AvailNotLazy` under pure-state changes -/

end Q812X4
end

section
-- module Solutions.Q851L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-! ## The generic step -/

/-! ## Step shapes -/

/-! ## Instruction semantics -/

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem toNat_addc (x : BitVec 64) (o : Nat) (h : x.toNat + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt h

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

end Q812L2
end

section
-- module Solutions.Q851L.Q812.CoreFreeV4_23
/-!
# q812 `__libc_free` (Brief M): the representation carried over byte by byte

`Ag m m' a` and the representation pieces under it (copied from `Q812My`, `Realloc3Y4`, which this
file does not import); `mrep_ag`, `mbody_ag`: `MRep`, `MBody` carried to a memory that agrees on the
allocator's regions, the image and the live blocks, with the permissions of `others` kept (the
`munmap` of a range off all of them, and stack writes).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CF4

theorem Ag.isRw {m m' : Memory} {a : BitVec 64} (h : Ag m m' a) (hr : IsRw m a) : IsRw m' a :=
  Q772.isRw_congr ⟨h.1, h.2.1⟩ hr

theorem bytesAt_ag {m m' : Memory} {P : BitVec 64 → Prop} (hP : ∀ a, P a → Ag m m' a)
    {a : BitVec 64} {bs : List (BitVec 8)} (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  have := hP _ (h i hi)
  exact ⟨this.isRw h1, by rw [this.2.2]; exact h2⟩

theorem bytesAt_agO {m m' : Memory} (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → Ag m m' (G + BitVec.ofNat 64 y)) (x : Nat) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, Q (x + i)) (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) :
    BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_ag (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add _ _ _⟩) hb

theorem bytesAt_agO0 {m m' : Memory} (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → Ag m m' (G + BitVec.ofNat 64 y)) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, Q i) (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_ag (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

/-! ## Groups -/

theorem slotRep_ag {m m' : Memory} {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 12 + idx * g.stride + g.stride →
      Ag m m' (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      Ag m m' (g.groupAddr + BitVec.ofNat 64 y) := fun y hy => hb y hy.1 hy.2
  generalize g.slots[idx] = sl at h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · unfold SlotPrefixRep at h1 ⊢
      split
      · rename_i h0
        rw [if_pos h0, sa_sub4] at h1; rw [sa_sub4]
        exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [ibHeaderBytes, len_leBytes16] at hi; omega⟩) h1
      · rename_i h0
        rw [if_neg h0, sa_sub4, sa_off_sub4] at h1; rw [sa_sub4, sa_off_sub4]
        exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.1,
          bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [ibHeaderBytes, len_leBytes16] at hi; omega⟩) h1.2⟩
    · unfold SlotSuffixRep at h2 ⊢
      rw [sa_off, se_sub5] at *
      split
      · trivial
      · rename_i h0; rw [if_neg h0] at h2
        split
        · rename_i h1'; rw [if_pos h1'] at h2
          exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2
        · rename_i h1'; rw [if_neg h1'] at h2
          split
          · rename_i h2'; rw [if_pos h2'] at h2
            exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32] at hi; omega⟩) h2
          · rename_i h2'; rw [if_neg h2'] at h2
            exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2.1,
              bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32] at hi; omega⟩) h2.2⟩
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · unfold SlotPrefixRep at h1 ⊢
      split
      · rename_i h0
        rw [if_pos h0, sa_sub4] at h1; rw [sa_sub4]
        exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1
      · rename_i h0
        rw [if_neg h0, sa_sub4, sa_off_sub4] at h1; rw [sa_sub4, sa_off_sub4]
        exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.1,
          bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.2⟩
    · unfold SlotSuffixRep at h2 ⊢
      rw [sa_off, se_sub5] at *
      split
      · trivial
      · rename_i h0; rw [if_neg h0] at h2
        split
        · rename_i h1'; rw [if_pos h1'] at h2
          exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2
        · rename_i h1'; rw [if_neg h1'] at h2
          split
          · rename_i h2'; rw [if_pos h2'] at h2
            exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32] at hi; omega⟩) h2
          · rename_i h2'; rw [if_neg h2'] at h2
            exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2.1,
              bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32] at hi; omega⟩) h2.2⟩

/-- A group whose footprint and `meta` agree. -/
theorem groupRep_ag {m m' : Memory} {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → Ag m m' (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 → Ag m m' (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hfp := F.fp
  have hS := F.stride
  have hm' : ∀ y, y < 40 → Ag m m' (g.metaAddr + BitVec.ofNat 64 y) := hm
  have hb' : ∀ y, y < fpLen g → Ag m m' (g.groupAddr + BitVec.ofNat 64 y) := hb
  have a8 := hb 8 (by omega)
  simp only [BitVec.ofNat] at a8
  refine ⟨bytesAt_agO0 _ hm' (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_agO _ hm' 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_agO _ hm' 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_agO _ hm' 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_agO _ hm' 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_agO _ hm' 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_agO0 _ hb' (fun i hi => by rw [len_leBytes64] at hi; omega) h7,
    (hb 8 (by omega)).isRw h8, by rw [(hb 8 (by omega)).2.2]; exact h9,
    ?_, fun idx hidx => slotRep_ag F hidx (fun y y1 y2 => hb y (by
      have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
      omega)) (h11 idx hidx), ?_, ?_⟩
  · intro i hi
    have := (hb (9 + i) (by omega))
    rw [← add_ofNat_add] at this
    exact this.isRw (h10 i hi)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    have ht := F.top hpos
    have hfl : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [hpos]
    refine ⟨bytesAt_agO _ hb' _ (fun i hi => by simp at hi; omega) e1, fun i hi => ?_⟩
    exact (hb i (by omega)).isRw (e2 i hi)
  · intro h0 hlt
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact bytesAt_agO _ hb' _ (fun i hi => by simp at hi; omega) (h13 h0 hlt)


/-! ## `MRep` and `MBody` byte by byte -/

end Q812CF4
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_A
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

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem ctx_rw {m : Memory} {st : MallocngState} (h : CtxRep m st) {a : BitVec 64}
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
        rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    have g8 : ∀ (c : Nat) (v : BitVec 64), U64At m (mallocCtxAddr + BitVec.ofNat 64 c) v →
        c ≤ o → o < c + 8 → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c v hu h1 h2
      have := (hu (o - c) (by simp [leBytes64]; omega)).1
      rwa [add_ofNat_add, show c + (o - c) = o by omega] at this
    have g4 : ∀ (c : Nat) (v : BitVec 32), U32At m (mallocCtxAddr + BitVec.ofNat 64 c) v →
        c ≤ o → o < c + 4 → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c v hu h1 h2
      have := (hu (o - c) (by simp [leBytes32]; omega)).1
      rwa [add_ofNat_add, show c + (o - c) = o by omega] at this
    have g1 : ∀ (c : Nat) (bs : List (BitVec 8)), BytesAt m (mallocCtxAddr + BitVec.ofNat 64 c) bs →
        c ≤ o → o < c + bs.length → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c bs hu h1 h2
      have := (hu (o - c) (by omega)).1
      rwa [add_ofNat_add, show c + (o - c) = o by omega] at this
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
        simp only [mallocLockAddr]; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    exact (c19 o (by simp [leBytes32]; omega)).1
  · have hx : ∃ o, o < 4 ∧ a = mallocReplacedAddr + BitVec.ofNat 64 o :=
      ⟨a.toNat - 0x1011004, by
        have : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl; omega, by
        apply BitVec.eq_of_toNat_eq
        have : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl
        simp only [mallocReplacedAddr]; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    exact (c20 o (by simp [leBytes32]; omega)).1

end

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

theorem ma_nat {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) :
    ma.base.toNat % 4096 = 0 ∧ 65536 ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 ∧
      ma.carvedSlots ≤ 101 := by
  obtain ⟨-, h2, h3, h4, h5⟩ := si_metaAreas hsi ma hma
  unfold PURE_MMAP_MIN_ADDR at h3; unfold PURE_USER_VA_LIMIT at h4; unfold META_AREA_NSLOTS at h5
  exact ⟨h2, h3, h4, h5⟩

theorem SlotOf.at {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : SlotOf st x) :
    SlotAt st x := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  exact ⟨ma, hma, k, by have := (ma_nat hsi hma).2.2.2; omega, rfl⟩

theorem slot_nat {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : SlotAt st x) :
    ∃ ma k, SlotNat st x ma k := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  obtain ⟨h2, h3, h4, h5⟩ := ma_nat hsi hma
  exact ⟨ma, k, ⟨hma, hk, by rw [toNat_add_ofNat _ _ (by omega)]; omega, h2, h3, h4⟩⟩

theorem pages_apart {a b : Nat} (ha : a % 4096 = 0) (hb : b % 4096 = 0) (h : a ≠ b) :
    a + 4096 ≤ b ∨ b + 4096 ≤ a := by
  have e1 := Nat.div_add_mod a 4096
  have e2 := Nat.div_add_mod b 4096
  have : a / 4096 ≠ b / 4096 := fun e => h (by omega)
  rcases Nat.lt_or_gt_of_ne this with h1 | h1 <;> omega

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {x y : BitVec 64} (hx : SlotAt st x)
    (hy : SlotAt st y) (hne : x ≠ y) {a : BitVec 64} (ha : InRange x 40 a) : ¬ InRange y 40 a := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  obtain ⟨mb, j, Y⟩ := slot_nat hsi hy
  intro hb
  unfold InRange at ha hb
  have hxy : x.toNat ≠ y.toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
  have := X.eq; have := Y.eq; have := X.klt; have := Y.klt
  by_cases hb : ma.base.toNat = mb.base.toNat
  · omega
  · have := pages_apart X.al Y.al hb; omega

theorem slot_hdr {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {mb : MetaAreaDesc} (hmb : mb ∈ st.metaAreas) {i : Nat} (hi : i < 24) :
    ¬ InRange x 40 (mb.base + BitVec.ofNat 64 i) := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  obtain ⟨h2, h3, h4, h5⟩ := ma_nat hsi hmb
  intro hb
  unfold InRange at hb
  rw [toNat_add_ofNat _ _ (by omega)] at hb
  have := X.eq; have := X.klt
  by_cases hb' : ma.base.toNat = mb.base.toNat
  · omega
  · have := pages_apart X.al h2 hb'; omega

theorem slot_meta {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {a : BitVec 64} (ha : InRange x 40 a) : InMetaArea st a := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  refine ⟨ma, X.mem, ?_⟩
  unfold InRange at ha ⊢
  have := X.eq; have := X.klt
  omega

theorem slot_ne0 {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x) :
    65536 + 24 ≤ x.toNat ∧ x.toNat + 40 ≤ 2 ^ 48 := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  have := X.eq; have := X.klt; have := X.lo; have := X.hi
  omega

/-- A group's `meta` is a carved slot. -/
theorem group_slotOf {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups) :
    SlotOf st g.metaAddr := by
  obtain ⟨_, _, h, _⟩ := si_wf hsi g hg
  exact h

theorem group_slot {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups) :
    SlotAt st g.metaAddr := (group_slotOf hsi hg).at hsi

/-- A free ring entry is a carved slot. -/
theorem ring_slotOf {st : MallocngState} (hsi : StateInv st) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) : SlotOf st x :=
  (si_freeMeta hsi x hx).2

theorem ring_slot {st : MallocngState} (hsi : StateInv st) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) : SlotAt st x := (ring_slotOf hsi hx).at hsi

/-- A group's footprint is in a group mapping. -/
theorem group_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {y : Nat} (hy : y < fpLen g) : InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  exact fp_top hsi _ g hg (Nat.lt_succ_self _) hfp

/-! ## The free ring without its head -/

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_C
/-!
# q812 `__malloc_alloc_meta` (Brief R): what the call keeps

The bytes `__malloc_alloc_meta` changes (`W`) lie off the groups' mappings and live blocks, in the
image only in `__malloc_context`'s first `0x50` bytes and its `brk` word, and off every group's
`meta`. Then the groups, the live blocks, `MAnon`, the `libc` words and the rest of the context
carry over (`keepParts`), and `CtxRep` follows from its mutable words (`ctxRep_mod`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 groupRep_ag)

/-- The context's words at offset `o` lie in the context. -/
theorem ctx_word (o i : Nat) (h : o + i < 0x3a0) :
    InRange mallocCtxAddr 0x3a0 (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  simp only [InRange, mallocCtxAddr]
  rw [add_ofNat_add, toNat_add_ofNat _ _ (by
    have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl; omega)]
  have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  omega

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_R
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the representation)

`NPH`: what a path of the slow path leaves in memory and the OS state before the carve: bytes
changed outside the new mappings `NR` only in the context's mutable words, the old last page's
`next` word and `others`; the new page read-write with its `check` word and `nslots`; the
context's words for `npSt st a`; and the path's own facts about regions (`MSep`,
`AvailInReserve`, `RegionsMapped`, the `PROT_NONE` pages, the program break).
`npBody`: then `StateInv` and `MBody` hold for `npSt st a`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0)

theorem inRange_off {B x : BitVec 64} {n : Nat} (h : InRange B n x) :
    x = B + BitVec.ofNat 64 (x.toNat - B.toNat) ∧ x.toNat - B.toNat < n := by
  unfold InRange at h
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat - B.toNat < 2 ^ 64 by omega),
    show B.toNat + (x.toNat - B.toNat) = x.toNat by omega]
  exact (Nat.mod_eq_of_lt x.isLt).symm

theorem top_rw {st : MallocngState} {m : Memory} (hg : ∀ g ∈ st.groups, GroupRep m g)
    {x : BitVec 64} (h : InTopGroup st x) : IsRw m x := by
  obtain ⟨g, hgm, hp, hr⟩ := h
  obtain ⟨e, hlt⟩ := inRange_off hr
  have := ((hg g hgm).2.2.2.2.2.2.2.2.2.2.2.1 hp).2 _ hlt
  rwa [← e] at this

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_ZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch

`nimg_page`: a page-aligned unmapped range misses the image (every image page has a mapped byte).
`mz_*`: the memory of a `PROT_NONE` anonymous mapping over unmapped bytes. `wrap_eq`: the wrapped
`svc` memory when frozen cells are kept. `mpTail`: `0x100bdc8` (`cbnz w0`) through
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` to `0x100bdcc`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem mz_cells_out {m : Memory} {x a : BitVec 64} {n : Nat} (h : ¬ (a - x).toNat < n) :
    (m.mapZero x n).cells a = m.cells a := by
  unfold Mem.mapZero; dsimp only
  rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h' => h h'.1)]

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_ZL
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` success tail

`b2Ok`: at `0x100bd28` after a successful `brk(C + 4096)` (`C = ctx.brk = brkCur`): `x1 = ctx`,
`x0 = 4096 >> 12 = 1`, `ctx.avail_meta_area_count := 1`, `ctx.brk := C + 4096`, `b 0x100bdcc`,
then `slowTail` with the new page `C` (`bArgs`), the reservations unchanged and `NR = [C, C + 4096)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem allPerm_get {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (a : BitVec 64), m.allPerm p a n = true →
      ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, h, i, hi => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := allPerm_get n _ h.2 i (by omega)
      rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem canMap_none {m : Memory} {a : BitVec 64} {n : Nat} (h : m.canMap a n = true) {i : Nat}
    (hi : i < n) : m.perm (a + BitVec.ofNat 64 i) = none := by
  have := allPerm_get n a h i hi
  cases hp : m.perm (a + BitVec.ofNat 64 i) with
  | none => rfl
  | some q => rw [hp] at this; simp at this

theorem mapZ_out {m : Memory} {x a : BitVec 64} {n : Nat} (h : ¬ (a - x).toNat < n) :
    (m.mapZero x n).perm a = m.perm a ∧ (m.mapZero x n).vmMeta a = m.vmMeta a ∧
      (m.mapZero x n).read8 a = m.read8 a := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Mem.perm; rw [mz_cells_out h]
  · unfold Mem.vmMeta; rw [mz_cells_out h]
  · unfold Mem.read8; rw [mz_cells_out h]

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.CoreImplE
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `enframe`

From `0x100caa0` (stride in `x4`) to the epilogue at `0x100cb90`: the offset `off` from the slot's
old header or the counter, reduced below the slack, the header bytes, the suffix bytes. Addresses
are `tA G S idx c`, byte `c` of the slot's region (from 4 bytes before the slot).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem tA_add (G : BitVec 64) (S idx c d : Nat) :
    tA G S idx c + BitVec.ofNat 64 d = tA G S idx (c + d) := by
  unfold tA; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

/-! ## Writes -/

theorem rw_wS {m : Memory} {a : BitVec 64} (sz : MemWidth) (ea x : BitVec 64) (h : IsRw m a) :
    IsRw (m.writeSized sz ea x) a := by
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64] <;>
    repeat (first | exact h | apply Q772.isRw_write8)

theorem rd_wS_ne {m : Memory} (sz : MemWidth) (ea x a : BitVec 64)
    (h : ∀ j, j < sz.bytes → a ≠ ea + BitVec.ofNat 64 j) :
    (m.writeSized sz ea x).read8 a = m.read8 a := by
  cases sz
  · simp only [Mem.writeSized]; rw [Q772.read8_write8, if_neg]
    have := h 0 (by decide); simpa using this
  · simp only [Mem.writeSized, Mem.write16]
    rw [Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write32]
    rw [Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write64]
    rw [Q772.read8_write8, if_neg (h 7 (by decide)), Q772.read8_write8, if_neg (h 6 (by decide)),
      Q772.read8_write8, if_neg (h 5 (by decide)), Q772.read8_write8, if_neg (h 4 (by decide)),
      Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]

theorem bytesAt_wS {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (sz : MemWidth)
    (ea x : BitVec 64) (hb : BytesAt m a bs)
    (h : ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j) :
    BytesAt (m.writeSized sz ea x) a bs := fun i hi =>
  ⟨rw_wS sz ea x (hb i hi).1, by rw [rd_wS_ne sz ea x _ (h i hi)]; exact (hb i hi).2⟩

/-- Distinct bytes of the region are distinct addresses. -/
theorem tA_ne {G : BitVec 64} {S idx c c' : Nat} (hb : G.toNat + 12 + idx * S + S < 2 ^ 64)
    (hc : c < S) (hc' : c' < S) (h : c ≠ c') : tA G S idx c ≠ tA G S idx c' := by
  intro e
  have := congrArg BitVec.toNat e
  unfold tA at this
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplP
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 level 2, Brief N: the pure commit of a claimed slot (`Q812CI`)

`__libc_malloc_impl` hands out slot `idx` of group `gid`: its bit leaves `avail_mask` and the slot
becomes a user block with a fresh allocation id (`cmS`). Every invariant of the pure state that
`MInv_v3` asks for carries over (`StateInv`, from `MExtraExcept` also `MExtraInv` and
`NoEmptyTrimmed`, `MSep`), and the user blocks gain the new block (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-! ## Bits -/

/-! ## The commit -/

theorem clG_ne {gid idx : Nat} {x : GroupDesc} (h : x.groupId ≠ gid) : clG gid idx x = x := by
  unfold clG; rw [if_neg h]

theorem nodup_idx {α : Type} : ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length)
    (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: l, h, i, j, hi, hj, e => by
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
        exact absurd (e ▸ List.getElem_mem (by simp at hj; omega)) h.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
        exact absurd (e ▸ List.getElem_mem (by simp at hi; omega)) h.1
      | succ j =>
        simp only [List.getElem_cons_succ] at e
        have := nodup_idx h.2 (by simp at hi; omega) (by simp at hj; omega) e
        omega

/-- `claimSlot` in the `map` form. -/
theorem claim_eq {st : MallocngState} {gPos idx : Nat} {g : GroupDesc}
    (hg : st.groups[gPos]? = some g) (hn : (st.groups.map GroupDesc.groupId).Nodup) :
    claimSlot st gPos idx = { st with groups := st.groups.map (clG g.groupId idx) } := by
  unfold claimSlot
  congr 1
  obtain ⟨hp, hgp⟩ := List.getElem?_eq_some_iff.1 hg
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_modify, List.getElem_map]
  by_cases hj : gPos = j
  · subst hj; rw [if_pos rfl, hgp]; unfold clG; rw [if_pos rfl]
  · rw [if_neg hj, clG_ne]
    intro he
    have hj' : j < st.groups.length := by simpa using h2
    have e1 : (st.groups.map GroupDesc.groupId)[j]'(by simpa using hj') =
        (st.groups.map GroupDesc.groupId)[gPos]'(by simpa using hp) := by
      simp only [List.getElem_map]; rw [he, hgp]
    exact hj (nodup_idx hn _ _ e1).symm

/-! ## The claim's facts -/

/-! ## `StateInv` -/

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, accounting, user blocks -/

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplG
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot's region

`GF`: a free slot `idx` of a group `g` of a well-formed, separated state. Its region
`[12 + idx S, 12 + (idx + 1) S)` lies in a top group's mapping, off every other group's bookkeeping
bytes, every `meta_area` page and every live block (copies of `Q812Rq.GX`'s lemmas for a free slot).
`grp_slot`, `mrep_cm`: the representation after a write confined to the region that makes the slot
the committed user slot.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

open Q812Rq (InReg )

/-! ## The group after a write confined to one slot's region -/

theorem fmeta_cl (st : MallocngState) (gid idx : Nat) (i : Nat) :
    Q812Rq.fmeta { st with groups := st.groups.map (clG gid idx) } i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (clG gid idx)).find? _ with
    | some x => x.metaAddr | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x => x.groupId == i) ∘ clG gid idx) = (fun x => x.groupId == i) := by
    funext x; unfold clG; simp only [Function.comp]; split <;> rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x => unfold clG; simp only [Option.map_some]; split <;> rfl

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplA
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim's `avail_mask` write

The inline claim stores the head group's new `avail_mask` (the old one minus its lowest bit) at
`meta + 24`. Those four bytes are no other representation byte: the `meta` records are 40-byte
slots `base + 24 + 40 k` of page-aligned `meta_area` pages, so they miss every other `meta`
record, every free `meta`'s 16 bytes, every page's 20-byte header, the context (in the image) and
every group's footprint (in a top group's mapping, apart from the `meta_area` pages).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-- A carved `meta` record: `base + 24 + 40 k` of a `meta_area` page. -/
theorem meta_geom {st : MallocngState} (hsi : StateInv st) {M : BitVec 64}
    (h : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k)) :
    ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  have := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at this
  exact ⟨ma, hma, k, by omega, rfl, this.2.1, this.2.2.2.1⟩

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD
/-!
# q812 `__libc_malloc_impl` (Brief N): `MBody` across a new mapping

`Mo m m'`: every byte mapped in `m` keeps its cell in `m'` (what a non-fixed `mmap` does:
`mapZero` changes only unmapped cells). `mbody_mo`: the allocator's representation survives it.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

section
variable {m m' : Memory}

theorem Mo.perm (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) : m'.perm a = m.perm a := by
  unfold Mem.perm; rw [h a ha]

theorem Mo.mr (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable; rw [h a ha]

theorem isSome_of_rw {a : BitVec 64} (ha : IsRw m a) : (m.perm a).isSome := by
  rw [ha.1]; rfl

theorem Mo.isRw (h : Mo m m') {a : BitVec 64} (ha : IsRw m a) : IsRw m' a := by
  have hs := isSome_of_rw ha
  unfold IsRw at *; rw [h.perm hs, h.mr hs]; exact ha

end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplQ
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed state `claimSlot`

`claimSlot st gPos idx` (in the `map clG` form `clS`) differs from `st` only in one group's
`avail_mask`: every region, the user blocks, the physical bytes and the counts are the same, so
`MSep`, `MAbs`, `MAnon`, `AvailInReserve`, `RegionsMapped`, `MetaAccounted`, `FlightOk` and
`MStart` carry over both ways.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

section
variable {gid idx : Nat} {x : GroupDesc}

theorem clG_id : (clG gid idx x).groupId = x.groupId := by unfold clG; split <;> rfl
theorem clG_addr : (clG gid idx x).groupAddr = x.groupAddr := by unfold clG; split <;> rfl
theorem clG_mp : (clG gid idx x).mapPages = x.mapPages := by unfold clG; split <;> rfl
theorem clG_meta : (clG gid idx x).metaAddr = x.metaAddr := by unfold clG; split <;> rfl
theorem clG_slots : (clG gid idx x).slots = x.slots := by unfold clG; split <;> rfl
theorem clG_stride : (clG gid idx x).stride = x.stride := by unfold clG; split <;> rfl
theorem clG_slotAddr (i : Nat) : (clG gid idx x).slotAddr i = x.slotAddr i := by
  unfold GroupDesc.slotAddr; rw [clG_addr, clG_stride]
end

theorem mem_cl {st : MallocngState} {gid idx : Nat} {y : GroupDesc} (hy : y ∈ (clS st gid idx).groups) :
    ∃ x ∈ st.groups, clG gid idx x = y := List.mem_map.1 hy

theorem cl_mem {st : MallocngState} {gid idx : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    clG gid idx x ∈ (clS st gid idx).groups := List.mem_map_of_mem hx

theorem top_cl {st : MallocngState} {gid idx : Nat} {a : BitVec 64} :
    InTopGroup (clS st gid idx) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_cl hy
    rw [clG_mp, clG_addr] at *
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, cl_mem hx, by rw [clG_mp]; exact h1, by rw [clG_mp, clG_addr]; exact h2⟩

theorem reg_cl {st : MallocngState} {gid idx : Nat} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (clS st gid idx) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [top_cl]; exact Iff.rfl

theorem msep_cl {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {gid idx : Nat} :
    MSep env (clS st gid idx) rs ↔ MSep env st rs := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_cl.2 ha), fun x1 hx1 x2 hx2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_cl.2 ha), h4, h5, h6, h7, h8⟩
    have := h2 _ (cl_mem hx1) _ (cl_mem hx2) (by rw [clG_mp]; exact p1) (by rw [clG_mp]; exact p2)
      (by rw [clG_id, clG_id]; exact hid) a (by rw [clG_mp, clG_addr]; exact r1)
    rw [clG_mp, clG_addr] at this; exact this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_cl.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_cl.1 ha), h4, h5, h6, h7, h8⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_cl hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_cl hy2
    rw [clG_mp] at p1 p2; rw [clG_id, clG_id] at hid; rw [clG_mp, clG_addr] at r1 ⊢
    exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem ub_cl (st : MallocngState) (gid idx : Nat) : userBlocks (clS st gid idx) = userBlocks st := by
  rw [Q812Rq.ub_eq, Q812Rq.ub_eq]
  show List.flatMap Q812Rq.UB (st.groups.map _) = _
  rw [List.flatMap_map]
  congr 1; funext x
  unfold Q812Rq.UB; rw [clG_slots]
  congr 1; funext y
  rcases y with ⟨sl, i⟩
  cases sl <;> simp only [clG_slotAddr]

theorem mabs_cl {st : MallocngState} {gid idx : Nat} {L : Live} :
    MAbs (clS st gid idx) L ↔ MAbs st L := by
  unfold MAbs; rw [ub_cl]

theorem manon_cl {s : State} {st : MallocngState} {gid idx : Nat} :
    MAnon s (clS st gid idx) ↔ MAnon s st := by
  constructor
  · intro h x hx hm i hi
    have := h _ (cl_mem hx) (by rw [clG_mp]; exact hm) i (by rw [clG_mp]; exact hi)
    rwa [clG_addr] at this
  · intro h y hy hm i hi
    obtain ⟨x, hx, rfl⟩ := mem_cl hy
    rw [clG_mp] at hm hi; rw [clG_addr]
    exact h x hx hm i hi

theorem len_cl (st : MallocngState) (gid idx : Nat) :
    (clS st gid idx).groups.length = st.groups.length := by
  unfold clS; simp

theorem metas_cl (st : MallocngState) (gid idx : Nat) :
    (clS st gid idx).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  unfold clS; rw [List.map_map]; exact List.map_congr_left (fun x _ => clG_meta)

theorem flight_cl {st : MallocngState} {gid idx : Nat} {fl : List (BitVec 64)} :
    FlightOk (clS st gid idx) fl ↔ FlightOk st fl := by
  unfold FlightOk; rw [metas_cl]; exact Iff.rfl

theorem mstart_cl {env : HeapEnv} {L : Live} {s : State} {st : MallocngState} {gid idx : Nat} :
    MStart env L (clS st gid idx) s ↔ MStart env L st s := Iff.rfl

/-- `MBody` of `st` and of its claimed state with the same memory facts, apart from `MRep`. -/
theorem mbody_cl {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s : State} {gid idx : Nat} :
    MBody env L (clS st gid idx) rs fl s ↔
      MRep s (clS st gid idx) ∧ MSep env st rs ∧ MAbs st L ∧ HeapLive env L s ∧ MStart env L st s ∧
      MAnon s st ∧ OthersMapped env s ∧ AvailInReserve st rs ∧ RegionsMapped s st rs ∧
      101 * st.metaAreas.length = st.groups.length + st.freeMetaRing.length + st.availMetaCount + fl.length ∧
      FlightOk st fl ∧
      s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 := by
  unfold MBody
  rw [msep_cl, mabs_cl, mstart_cl, manon_cl, flight_cl, len_cl]
  exact Iff.rfl

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplL
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim

The pure facts of the head group of a class with a nonzero `meta` (`headFacts`), the `MBody` of
the claimed state after the `avail_mask` store (`mbody_av`), and `inlinePath`: from `0x100c8b0`,
`inlineRun`, then `slotPath` (empty mask) or `finishM` (claimed slot).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

theorem si_rings {st : MallocngState} (hsi : StateInv st) (sc : Nat) (hsc : sc < st.activeRings.length) :
    ∀ gid ∈ st.activeRings[sc]'hsc, ∃ g ∈ st.groups, g.groupId = gid ∧ g.sc = sc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact (h sc hsc).2.1

theorem u32At_w32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Q772.RwN m a 4) :
    U32At (m.write32 a v) a v := by
  intro i hi
  have hi4 : i < 4 := by simpa [leBytes32] using hi
  refine ⟨(Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) h).isRw (h i hi4), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases this with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD5
/-!
# q812 `__libc_malloc_impl` (Brief N): size-class-63 instructions and the `unmap_seq` loop

Closed forms of the size-class-63 path's instructions (`cmn`, `ands`, `cmp` on 32 bits, the
post-indexed `strb`, the mask `and`/`orr`), the step for the post-indexed store, and `seqLoop`:
the loop `0x100c9fc`–`0x100ca04` zeroing `unmap_seq`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2


section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem zz_wrote (m : Memory) (A : BitVec 64) (hrw : ∀ j, j < 32 → IsRw m (A + BitVec.ofNat 64 j)) :
    ∀ n, n ≤ 32 → Q772.Wrote (fun a => ∃ j, j < 32 ∧ a = A + BitVec.ofNat 64 j) m (zz m A n)
  | 0, _ => Q772.Wrote.refl _ _
  | n + 1, hn => by
    have W := zz_wrote m A hrw n (by omega)
    exact W.trans (Q772.Wrote.w8 _ ⟨n, by omega, rfl⟩ (W.isRw (hrw n (by omega))))

end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD6
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, from `0x100c93c` to `0x100c980`

`preRun`: the `mmap` arguments (`len = req + 20`, read-write, private anonymous), the call of the
`mmap` wrapper (`mmapRunI`), the failure check (not taken), the `need_locks` byte (zero: no lock).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

/-- A read-write placement with the budget: memory `mapZero`, the budget less `size`. -/
theorem mmapRW (u : State) (x : BitVec 64) (size : Nat) (hs : size ≤ u.physMemAvail) :
    (execMmapAt u x size MMAP_PROT_RW).mem = u.mem.mapZero x size ∧
    (execMmapAt u x size MMAP_PROT_RW).os = { u.os with physMemAvail := u.physMemAvail - size } := by
  unfold execMmapAt
  rw [if_neg (by decide), if_neg (by simp; omega)]
  exact ⟨rfl, rfl⟩

theorem mo_mapZero (m : Memory) (x : BitVec 64) (size : Nat) : Mo m (m.mapZero x size) := by
  intro a ha
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ha
  show (if (a - x).toNat < size && !(m.perm a).mapped then _ else m.cells a) = _
  rw [if_neg (by rw [hq]; simp [Option.mapped])]

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplDA
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, memory facts

`mapZero` cell by cell, the `svc` wrapper over a `mapZero`, and the low equality through it.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

theorem mz_cells (m : Memory) (x a : BitVec 64) (n : Nat) :
    (m.mapZero x n).cells a = if (a - x).toNat < n ∧ m.perm a = none then
      some (some (Perm.rw, (VmMeta.defaultMeta : LinuxVmMeta)), 0#8) else m.cells a := by
  unfold Mem.mapZero
  dsimp only
  cases h : m.perm a <;> simp

theorem mz_new {m : Memory} {x a : BitVec 64} {n : Nat} (h1 : (a - x).toNat < n) (h2 : m.perm a = none) :
    (m.mapZero x n).read8 a = 0#8 ∧ IsRw (m.mapZero x n) a ∧ (m.mapZero x n).isAnon a = true ∧
      (m.mapZero x n).isLazyFree a = false := by
  have e := mz_cells m x a n
  rw [if_pos ⟨h1, h2⟩] at e
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Mem.read8; rw [e]
  · unfold Mem.perm; rw [e]
  · unfold Mem.metaReadable; rw [e]; rfl
  · unfold Mem.isAnon; rw [e]; rfl
  · unfold Mem.isLazyFree; rw [e]; rfl

end Q812CI
end

section
-- module Solutions.Q851L.Q812.NtFree_T1
/-!
# q812 `nontrivial_free` (Brief S): carrying `MBody` to a new pure state

`RT st st'`: every group of `st'` has a group of `st` with the same id, mapping length and address,
and `st'` has `st`'s `meta_area` pages, break and reservation count. Then `st'`'s regions lie in
`st`'s (`RT.reg`) and `MSep` carries over (`RT.msep`). `mbody_tr`: `MBody` of `st` at `s` gives
`MBody` of `st'` at `s'` from `MRep s' st'`, the same user blocks, the counts, the `meta` slots in
flight, and memory whose permissions, VM metadata and image bytes (outside the allocator's static
data) are unchanged.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

section
variable {st st' : MallocngState}

theorem gKey_eq {x y : GroupDesc} (h : gKey x = gKey y) :
    x.groupId = y.groupId ∧ x.mapPages = y.mapPages ∧ x.groupAddr = y.groupAddr := by
  unfold gKey at h
  simp only [Prod.mk.injEq] at h
  exact h

theorem RT.top (R : RT st st') {a : BitVec 64} (h : InTopGroup st' a) : InTopGroup st a := by
  obtain ⟨y, hy, h1, h2⟩ := h
  obtain ⟨x, hx, e⟩ := R.sub y hy
  obtain ⟨-, e2, e3⟩ := gKey_eq e
  exact ⟨x, hx, by rw [e2]; exact h1, by rw [e2, e3]; exact h2⟩

theorem RT.meta (R : RT st st') {a : BitVec 64} : InMetaArea st' a ↔ InMetaArea st a := by
  unfold InMetaArea; rw [R.ma]

theorem RT.brk (R : RT st st') {a : BitVec 64} : InBrkArea st' a ↔ InBrkArea st a := by
  unfold InBrkArea; rw [R.bs, R.bc]

theorem RT.reg (R : RT st st') {rs : List (BitVec 64 × Nat)} {a : BitVec 64}
    (h : InMRegion st' rs a) : InMRegion st rs a := by
  rcases h with h | h | h | h
  · exact Or.inl (R.top h)
  · exact Or.inr (Or.inl (R.meta.1 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (R.brk.1 h)))

end

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_F1a
/-!
# q812 `nontrivial_free` (Brief S): the postcondition when no group is freed

`stM st f ar`: every group mapped by `f`, which keeps each group's id, mapping, address, `meta` and
user blocks (masks and ring links may change), and active rings `ar`. `postM`: from the new state's
invariants and representation, the contract's pure and representation clauses with nothing to unmap
(`FreedMap` with length `0`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

section
variable {st : MallocngState} {f : GroupDesc → GroupDesc} {ar : List (List Nat)}

theorem GM.rt (hf : GM f) : RT st (stM st f ar) :=
  ⟨fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, (hf.key x).symm⟩, rfl, rfl, rfl, rfl⟩

theorem GM.rt' (hf : GM f) : RT (stM st f ar) st :=
  ⟨fun x hx => ⟨f x, List.mem_map_of_mem hx, hf.key x⟩, rfl, rfl, rfl, rfl⟩

theorem GM.phys (hf : GM f) : mPhys (stM st f ar) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map f).map GroupDesc.physBytes).sum = _
  rw [List.map_map]
  congr 2
  refine List.map_congr_left (fun x _ => ?_)
  have := gKey_eq (hf.key x)
  show (f x).mapPages * 4096 = x.mapPages * 4096
  rw [this.2.1]

end

end Q812NF
end

section
-- module Solutions.Q851L.Q851.AllocSlot_A
/-!
# q812 `alloc_slot` (Brief T): the call's context and its stop

* `SPre`, `SPost`: the contract's pre- and postcondition (`ml2_allocSlotOk_v2`);
* `SC`: what both runs have at the entry;
* `QS`: the stop condition `ctCallOut_of_treach` asks;
* `CS k env d`: the contract restricted to `slotDepth sc ≤ d` (the induction's statement);
* `finalS`: `QS` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.sec (c : SC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.2.2.1
theorem SC.stk (c : SC env p s) (b : Bool) : StackOk p.stackLo (allocSlotStack p.sc) (s b) :=
  (c.pre b).2.2.2.2.2.2.2.2.1
theorem SC.sc48 (c : SC env p s) : p.sc < 48 := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.1

theorem SC.sp (c : SC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_B
/-!
# q812 `alloc_slot` (Brief T): the prologue and the first dispatch, `0x100be24`–`0x100be5c`

`stp x29, x30, [sp, #-0x60]!; mov x29, sp; stp x23, x24, [sp, #0x30]; sxtw x23, w0;
stp x21, x22, [sp, #0x20]; adrp x22, ctx; add x3, x22, #0x218; stp x25, x26, [sp, #0x40];
mov x25, x1; add x1, x23, #0xa; mov x21, x23; ldr x2, [x3, x1, lsl #3]; cbz x2; ldr w0, [x2, #0x18];
cbnz w0` and, for an empty ring, `stp x19, x20, [sp, #0x10]; stp x27, x28, [sp, #0x50]`.

* `aM`, `aM2`: the frame after the prologue (and after the lazy saves of `x19`, `x20`, `x27`, `x28`);
* `aR`: the registers after the prologue;
* `mxA`: the context words and the head group's masks at any memory that only wrote the frame;
* `proRun`: the run from the entry to the three continuations (`0x100c02c` fast claim,
  `0x100be60` empty avail mask, `0x100c0a4` `alloc_group` with an empty ring).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag )
open Q812CI (fa MX hgOf avOf fmOf )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## The frame -/

theorem sxtw_sc : ∀ c, c < 48 → sxtwV (BitVec.ofNat 64 c) = BitVec.ofNat 64 c := by decide

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.sp96 (c : SC env p s) : 0x60 ≤ (s false).sp.toNat := by
  have := (c.stk false).1; unfold allocSlotStack at this; omega

theorem SC.aBn (c : SC env p s) : (aB (s false).sp).toNat = (s false).sp.toNat - 0x60 :=
  toNat_subc _ 0x60 c.sp96 (by decide) (by decide)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA7
/-!
# q812 `alloc_slot` (Brief T): the group's slot count, medium classes `0x100c118`–`0x100c154`

`cnt = med_cnt_tab[sc & 3]` (`and w1, w21, #3; adr x0, med_cnt_tab; ldrb w20, [x0, w1, sxtw]`),
halved while even and `usage < 4 * cnt` (`loopU`, `0x100c12c`–`0x100c13c`), then while
`size * cnt > 0xfffff` (`loopS`, `0x100c148`–`0x100c154`).

`grpD_of hK : GrpD k env NI`; with `grpS_of`, `grpM_of`: `grpM_of_K hK : GrpM k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem mT_b : ∀ i, i < 4 → 0 < (scriptElfAt (0x558 + i)).toNat ∧ (scriptElfAt (0x558 + i)).toNat ≤ 32 := by
  decide

theorem hvU_le (u : Nat) : ∀ n c, hvU u n c ≤ c := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show (if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c) ≤ c
    split
    · exact Nat.le_trans (ih _) (Nat.div_le_self _ _)
    · exact Nat.le_refl _

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA8
/-!
# q812 `alloc_slot` (Brief T): the size test, `0x100c158`–`0x100c17c` and `0x100c1d4`–`0x100c1f4`

`sxtw x28, w20; cmp w20, #1; lsr x1, x4, #1` (`pagesize / 2 = 2048`); `b.eq` to the `cnt == 1`
adjustment (`size + 16 ≤ 2048`: `cnt = 2`, back to the test; else straight to the mapped group);
`mul x0, x24, x28; add x3, x0, #16; cmp x3, x1; b.ls` to the nested group `0x100c488`, else
`lsl w6, w20, #2; sxtw x6, w6` and the mapped group `0x100c180`.

`c2 sc u`: the count after the adjustment. `KR3`; obligations `GrpMap` (`0x100c180`,
`2048 < size * c2 + 16`) and `GrpNst` (`0x100c488`, `size * c2 + 16 ≤ 2048`);
`grpK_of hP hN' : GrpK k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem hvS_le (size : Nat) : ∀ n c, hvS size n c ≤ c := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show (if 0xfffff < size * c then hvS size n (c / 2) else c) ≤ c
    split
    · exact Nat.le_trans (ih _) (Nat.div_le_self _ _)
    · exact Nat.le_refl _

theorem sT_le : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → sT sc i ≤ 32 := by decide

theorem cntOf_le (sc u : Nat) (hsc : sc < 48) : cntOf sc u ≤ 32 := by
  unfold cntOf
  split
  · unfold cS
    have := sT_le sc (by omega)
    split
    · exact this 0 (by decide)
    split
    · exact this 1 (by decide)
    · exact this 2 (by decide)
  · unfold cM
    have h1 := hvS_le (sizeClassUnits sc * 16) 6 (hvU u 6 (mT sc))
    have h2 := hvU_le u 6 (mT sc)
    have h3 : mT sc ≤ 32 := (mT_b (sc % 4) (by omega)).2
    omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA12
/-!
# q812 `alloc_slot` (Brief T): the mapped group's `step_seq`, `0x100c200`–`0x100c210`

`add x3, x22, #0x218` (`ctx`); `cmp w1, #0xff; b.eq 0x100c358` (wrap: obligation `GrpMW`);
`add w1, w1, #1; strb w1, [x3, #0x390]` (`seq + 1`), then `0x100c214`: obligation `GrpMS`.
`grpMB_of hS hW : GrpMB`; `grpPre_of_MSW hk hS hW hC : GrpPre`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem bMem_rw (m : Memory) (X : MallocngState) (sc : Nat) (a : BitVec 64) (n : Nat)
    (h : Q772.RwN m a n) : Q772.RwN (bMem m X sc) a n := by
  unfold bMem; split
  · exact Q772.rwN_write8 _ _ h
  · exact h

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA16
/-!
# q812 `alloc_slot` (Brief T): count reduction, `0x100c394`–`0x100c3e8`

`and w1, w21, #3`, then by `sc % 4` and the group size `A = size·cnt` against `4096 << k`:
`sc%4 = 0`: `A > 32768 → cnt = 3`, `A > 8192 → cnt = 5`; `sc%4 = 1`: `A > 32768 → cnt = 2`;
`sc%4 = 2`: `A > 16384 → cnt = 3`; otherwise no change (`0x100c230`). A new count goes to
`0x100c3ec` with `x0 = x20 = cnt`. One generic theorem `red_of` over the register predicate serves
both entries (`GrpMR`: usage of `sc`; `GrpMAR`: paired usage): `grpMR_of`, `grpMAR_of`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem c2_le (sc u : Nat) (hsc : sc < 48) : c2 sc u ≤ 32 := by
  unfold c2; split
  · omega
  · exact cntOf_le sc u hsc

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA22
/-!
# q812 `alloc_slot` (Brief T): trimming for every entry

`trim_of` (GA21) for the four `GrpX … 0x100c408 … trimC` entries (`grpXtrim_of`) and the two
reduced-count entries `GrpT408` (`grpT408_of`): obligations at the `mmap` set-up `0x100c260` with the
trimming outcome `TrimRes`. `grpPre_of_MM` collects every remaining obligation.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem newCnt_le (sc A n : Nat) (h : newCnt sc A = some n) : n ≤ 5 := by
  unfold newCnt at h
  split at h
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h
  · split at h
    · split at h
      · cases h; omega
      · cases h
    · split at h
      · split at h
        · cases h; omega
        · cases h
      · cases h

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM2
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 2 (`0x100c2c8`–`0x100c348`)

`usage_by_class[sc] += cnt`, `m->avail_mask = (2 << active_idx) - 1`, `m->mem = base`,
`m->freed_mask = (2 << (cnt - 1)) - 1 - avail`, `base->meta = m`, `base->active_idx`,
`m->avail_mask -= 1` (the claim of slot 0), the low half of the flags word (`last_idx`, `freeable`,
`sizeclass`), then `cbz m->next` (taken) to `queue` at `0x100c6f0`.

`segB`: generic in the memory and the registers; `mB` is the memory it leaves.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-! ## Values -/

/-! ## Facts -/

theorem u64At_w64 {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64 (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨W.isRw (h i hi8), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

/-- Distinct bytes of two disjoint ranges. -/
theorem neB {a e : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (he : e.toNat + k < 2 ^ 64)
    (h : a.toNat + n ≤ e.toNat ∨ e.toNat + k ≤ a.toNat) :
    ∀ i, i < n → ∀ j, j < k → a + BitVec.ofNat 64 i ≠ e + BitVec.ofNat 64 j := by
  intro i hi j hj hx
  have := congrArg BitVec.toNat hx
  rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)] at this
  omega

theorem nb {a ea : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (he : ea.toNat + k < 2 ^ 64)
    (h : a.toNat + n ≤ ea.toNat ∨ ea.toNat + k ≤ a.toNat) (bs : List (BitVec 8)) (hbs : bs.length = n)
    (sz : MemWidth) (hsz : sz.bytes = k) :
    ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j :=
  fun i hi j hj => neB ha he h i (by omega) j (by omega)

/-! ## Instructions -/

/-! ## The run -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM4
/-!
# q812 `alloc_slot` (Brief T): the mapped group from `mmap`'s return to `alloc_slot`'s return

`segAC` chains `segA` (`0x100c27c`), `segB` (`0x100c2c8`) and `segC` (`0x100c6f0` to the `ret`), with
every memory hypothesis stated on the memory at `0x100c27c` (the memory `mmap` leaves) and kept through
the stores. `mGF` is the memory at the return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-! ## Keeping bytes through stores -/

theorem kp {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {n k : Nat} (sz : MemWidth) (ea x : BitVec 64)
    (h : BytesAt m a bs) (hl : bs.length = n) (hk : sz.bytes = k) (ha : a.toNat + n < 2 ^ 64)
    (he : ea.toNat + k < 2 ^ 64) (hd : a.toNat + n ≤ ea.toNat ∨ ea.toNat + k ≤ a.toNat) :
    BytesAt (m.writeSized sz ea x) a bs :=
  Q812CI.bytesAt_wS sz ea x h (nb ha he hd bs hl sz hk)

theorem tCtx : mallocCtxAddr.toNat = 16847384 := rfl

theorem tUAd (sc : Nat) (hsc : sc < 48) : (uAd sc).toNat = 16847384 + 0x1d0 + 8 * sc := by
  unfold uAd; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tAAd (sc : Nat) (hsc : sc < 48) : (aAd sc).toNat = 16847384 + 0x50 + 8 * sc := by
  unfold aAd; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tC0c : (mallocCtxAddr + 0x0c#64).toNat = 16847384 + 12 := rfl

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM5
/-!
# q812 `alloc_slot` (Brief T): the mapped group from `mmap`'s entry to `alloc_slot`'s return

`mmAC`: the `mmap` wrapper (`Q812CI.mmapRunI`, read-write, private anonymous, placement and budget as
hypotheses), the failure branch dead (`x < 2^48`), then `segAC`. Every memory fact `segAC` needs is
taken on the memory at `mmap`'s entry and carried through the wrapper's stack window (`Win B 0x40`)
and the `mapZero`; the new group's bytes are the fresh zero page; the disjointness of the group from
`meta` and `ctx` comes from the placement (`canMap`: unmapped) against mapped bytes.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem addsub (x y : BitVec 64) : x + y - x = y := by
  rw [BitVec.add_comm]; exact BitVec.add_sub_cancel y x

theorem trR {m U M : Memory} {B x a : BitVec 64} {n : Nat}
    (W1 : Q772.Wrote (Win B 0x40) m U) (W2 : Q772.Wrote (Win B 0x40) (U.mapZero x n) M)
    (hb : IsRw m a) : IsRw M a :=
  W2.isRw ((Q812CI.mo_mapZero U x n).isRw (W1.isRw hb))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM8
/-!
# q812 `alloc_slot` (Brief T): the `seq` wrap, `0x100c358`–`0x100c378`

`ctx.seq = 255`: `add x1, x3, #0x350; add x3, x3, #0x370`, the loop `strb wzr, [x1], #1; cmp x3, x1; b.ne`
zeroing `ctx.unmap_seq[0..32)` (`wLoop`, the size-class-63 `seqLoop` at these addresses with `x3` the
bound), `add x1, x22, #0x218; mov w3, #1; strb w3, [x1, #0x390]` (`ctx.seq = 1`), `b 0x100c214`.

`grpMW_of`: `GrpMW` from `GrpMSW`, the obligation at `0x100c214` with the wrapped memory `mW` and the
registers `KRW` (`KRB`'s, `x1 = ctx`, `x3 = 1`). `GrpMS` cannot serve: its memory is
`bMem … ⟨seq + 1⟩` and its registers `x1 = seq + 1`, `x3 = ctx`; `GrpMSW` is the variant for the wrap.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CI (zz zz_wrote )

section
variable {k : State → State} {env : HeapEnv} {NI : NIT}

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem ctxB_rw {m : Memory} {st : MallocngState} (h : CtxRep m st) {o : Nat} (ho : o < 0x3a0) :
    IsRw m (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have := Q812AM3.ctx_rw h (a := mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 0)
    (Or.inl (Q812AM3.ctx_word o 0 (by omega)))
  simpa using this

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM9
/-!
# q812 `alloc_slot` (Brief T): the frame facts of `MF`

Ten fields of `MF` (`AllocSlot_GM6`) follow from `GrpMH` alone (`SC`: alignment, `StackOk`'s bounds, the
return address; the size table; `m_pub`: the new `meta` is public; the
low equality after alloc_meta: permissions, VM metadata, budget; `bMem` and the `seq` store write
`ctx` bytes only): `MF2` is `MF` without them, `GrpMMem2` the smaller residual,
`mmem_of2 : GrpMMem2 → GrpMMem`, and `grpPre_of_GM2` the packaged `GrpPre`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem mSq_perm (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) (a : BitVec 64) :
    (mSq U X sc b).perm a = (U b).mem.perm a := by
  unfold mSq bMem
  split <;> simp only [Mem.writeSized, Q772.perm_write8]

theorem mSq_vm (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) (a : BitVec 64)
    (hsc : sc < 48) (hb : 7 ≤ sc → IsRw (U b).mem (bAddr sc)) (hs : IsRw (bMem (U b).mem X sc) seqAddr) :
    (mSq U X sc b).vmMeta a = (U b).mem.vmMeta a := by
  unfold mSq
  simp only [Mem.writeSized]
  rw [Q772.vmMeta_write8 _ _ _ _ hs]
  unfold bMem
  split
  · next h =>
    have h7 : 7 ≤ sc := by unfold acct at h; simp at h; omega
    rw [Q772.vmMeta_write8 _ _ _ _ (hb h7)]
  · rfl

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM10
/-!
# q812 `alloc_slot` (Brief T): the `ctx` and `meta` words of `MF2`

Six more fields of `MF2` (`AllocSlot_GM9`) from `GrpMH`: `ctx` mapped (`hCm`), `ctx.mmap_counter`
(`hcn`), `ctx.usage_by_class[sc]` (`hu`), `ctx.active[sc] = 0` (`hac`: the ring is empty, `GS.emp`, and
alloc_meta keeps the rings), all from alloc_meta's `CtxRep` and kept through `bMem` and the `seq` store
(bytes `0x370…`, `0x390`); `meta->prev = meta->next = 0` (`hpv`, `hnx`) from `APost`, kept the same way
(`dMC`). `MF3` is what is left; `GrpMMem3`, `mf_of3`, `grpPre_of_GM3`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem ne_tn {x y : BitVec 64} (h : x.toNat ≠ y.toNat) : x ≠ y := fun e => h (congrArg BitVec.toNat e)

theorem tBA (sc : Nat) (hsc : sc < 48) : (bAddr sc).toNat = 16847384 + 0x370 + (sc - 7) := by
  unfold bAddr; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tSq : seqAddr.toNat = 16847384 + 0x390 := rfl

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC2
/-!
# q812 `alloc_slot` (Brief T, integration): `AvSX`, the `try_avail` state with `Ext`

`AvSX env p s X HW M := AvS … ∧ ExtS p X` (rings below `p.sc` as at entry, `meta_area` count and group
count unchanged in the sense of `Ext`). Every `try_avail` step keeps `ExtS`: the ring rotation and the
dequeue touch ring `p.sc` only, activation / `active_idx` extension / `bounces` change no ring, no
`meta_area` and no group count. Wrappers `avS_rotX`, `avS_acX`, `avS_bnX`, `avS_exX`, `avS_dqX` of the
`AvS` step lemmas.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (hgOf)
open Q812NF (cR cA cPv cN QD JCR mDq mD1 mAct)

theorem getD_set_ne {L : List (List Nat)} {i c : Nat} (x : List Nat) (h : c ≠ i) :
    (L.set i x).getD c [] = L.getD c [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP22
/-!
# q812 `alloc_slot` (Brief T): the nested group's pure insertion, part 1 (`GroupWf`)

The outer call commits slot `idx` of the parent group `g` (returned by the recursive call: free,
`avail_mask` bit set) to `.nestedGroup` of the new child group (`Q812CI.cmG`: bit cleared, slot
set) and appends the child group `niC` (its `meta` `cm`, the slot's block at offset `off` as its
memory, `lastIdx + 1` free slots, all available) onto the empty ring `sc`: `niS`.
Upstream: `Pure.insertNestedGroup_inv` (`AllocSlotNewPure.lean`), there for `idx = ctz avail`.

`NL`: the hypotheses (as `Q812CI.CL` for the user commit). Here: `GroupWf` of every group of `niS`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS

open Q812CI (cmG cmG_len )

theorem full_getLsbD (l i : Nat) (hl : l < 32) :
    (BitVec.ofNat 32 (2 ^ (l + 1) - 1)).getLsbD i = decide (i ≤ l ∧ i < 32) := by
  rw [BitVec.getLsbD_ofNat]
  have : 2 ^ (l + 1) - 1 = 2 ^ (l + 1) - 1 := rfl
  rw [Nat.testBit_two_pow_sub_one]
  by_cases h : i < 32 <;> by_cases h2 : i ≤ l <;> simp [h, h2] <;> omega

theorem full_toNat (l : Nat) (hl : l < 32) : (BitVec.ofNat 32 (2 ^ (l + 1) - 1)).toNat = 2 ^ (l + 1) - 1 := by
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : 2 ^ (l + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 0 < 2 ^ (l + 1) := Nat.two_pow_pos _
  omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP24
/-!
# q812 `alloc_slot` (Brief T): the nested group's pure insertion, part 3 (`StateInv`)

`stateInv_ni : NL … → StateInv (niS …)`; `ring_ni_ne`: every ring but `sc` unchanged (in particular
the rings below `sc`, `Ext`); `groups_ni_len`, `metaAreas` unchanged.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS

open Q812CI (cmG cmG_len )

section
variable {st : MallocngState} {g : GroupDesc} {idx off preq sc lastIdx : Nat} {cm : BitVec 64}

theorem getElem_set_if {α : Type} (l : List α) (i : Nat) (a : α) (k : Nat) (hk : k < (l.set i a).length) :
    (l.set i a)[k] = if k = i then a else l[k]'(by simpa using hk) := by
  by_cases h : k = i
  · subst h; simp
  · simp [List.getElem_set, h, Ne.symm h]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP44
/-!
# q812 `alloc_slot` (Brief T): alloc_meta's `meta` across the recursive call

The nested group's `meta` `mA` (alloc_meta's result, the last `meta` in flight `p'.fl`) is in no
call's footprint while in flight:
- `flight_frame`: a byte of a `meta` slot in flight keeps its permission, VM metadata and value
  across a call with `MCallPost` (it is in a `meta_area` page: not static, image, stack or `errno`);
- `bytes_keep`: `BytesAt` across such a frame;
- **`nestMeta`**: at the recursive call's return, in both runs, `x19 = mA`, `p'.fl = p.fl ++ [mA]`,
  `mA->prev = mA->next = 0` (alloc_meta's post), its 40 bytes read-write.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

/-- `errno` lies in the image (copy of `Q812C.errno_image`). -/
theorem errno_img {a : BitVec 64} (h : InErrno a) : InImage a := by
  unfold InErrno InRange at h; unfold InImage InRange
  have e1 : errnoAddr.toNat = 0x10110ac := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP45
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s separation fields (`hAm`, `hBs`, `dMB`, `dMC`, `dBC`, `hdj`)

The child group's `meta` `mA` is a `meta` slot in flight (its 40 bytes lie in a `meta_area` page),
the child group's header `P` is 16 bytes inside the parent's claimed slot (a group mapping), and
`ctx` (`[mallocCtxAddr, +0x398)`) is in the image. `MSep` keeps `meta_area` pages, group mappings
and the image apart, and every allocator byte below `2^48`:
- `meta_byte`, `slot_byte`: the facts for one byte;
- **`nestDisj`**: the six fields.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live} {g : GroupDesc}
  {idx : Nat}

theorem ctx_toNat : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP51
/-!
# q812 `alloc_slot` (Brief T): the write footprint of `nestRun`'s stores

`nestRun` stores into (`Wrote`):
- `enM`, the tag byte `P - 3`, the child slot headers `mLp`, `segB`'s `P` and `P + 8`: bytes of the
  parent's slot or just past it, in a group mapping (`slot_top`);
- the child `meta` `mA`'s fields at `mA + 16 .. mA + 40` (`mN1`, `segB`);
- `ctx.usage[sc]` (`segB`, the set `WB`).
`WL` (through `mLp`) and `WB` (through `mB`) are these sets; `wrote_nestL`, **`wrote_nestB`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM RegA rw_wS)

theorem addk (a : BitVec 64) (k i : Nat) :
    a + BitVec.ofNat 64 k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem wrote_gen {A : BitVec 64 → Prop} {m : Memory} (sz : MemWidth) {ea : BitVec 64} (x : BitVec 64)
    (hin : Q772.InSet A ea sz.bytes) (hn : Q772.RwN m ea sz.bytes) :
    Q772.Wrote A m (m.writeSized sz ea x) := by
  cases sz
  · have h0 := hin 0 (by decide)
    have r0 := hn 0 (by decide)
    rw [BitVec.add_zero] at h0 r0
    exact Q772.Wrote.w8 _ h0 r0
  · simp only [Mem.writeSized, Mem.write16]
    exact ((Q772.Wrote.refl _ m).next hin hn (i := 0) (by decide) _).next hin hn (i := 1) (by decide) _
  · exact Q772.Wrote.w32 _ hin hn
  · exact Q772.Wrote.w64 _ hin hn

/-- One more store, footprint and read-write state judged on the original memory. -/
theorem wrote_step {A : BitVec 64 → Prop} {m₀ m : Memory} (w : Q772.Wrote A m₀ m) (sz : MemWidth)
    {ea : BitVec 64} (x : BitVec 64) (hin : Q772.InSet A ea sz.bytes) (hn : Q772.RwN m₀ ea sz.bytes) :
    Q772.Wrote A m₀ (m.writeSized sz ea x) :=
  w.trans (wrote_gen sz x hin (w.rwN hn))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP52
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s values kept through `nestRun`'s stores

Outside the footprints `WL`/`WB` (`AllocSlot_NP51`) the bytes keep their values:
- `nWL_img`: an image byte (`ctx`) is in no group mapping and no `meta` slot;
- `nWL_lo`: `mA`'s `prev`/`next` (`mA + 0 .. mA + 16`) are not written;
- `nWB_aAd`, `nWB_lo`: `ctx.active[sc]` and `mA + 0 .. 16` are not `ctx.usage[sc]` either.
**`nestVals`**: `NestMem.hnx` (`mA->next = 0` after `mLp`), `hu` (`ctx.usage[sc]` after `mLp`),
`hpv` (`mA->prev = 0` after `segB`), `hac` (`ctx.active[sc]` after `segB`) from the same words on the
return memory.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem uAd_toNat (sc j : Nat) (hsc : sc < 48) (hj : j < 8) :
    (uAd sc + BitVec.ofNat 64 j).toNat = 0x1011218 + (0x1d0 + 8 * sc) + j := by
  unfold uAd
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]; omega),
    toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]

theorem aAd_toNat (sc j : Nat) (hsc : sc < 48) (hj : j < 8) :
    (aAd sc + BitVec.ofNat 64 j).toNat = 0x1011218 + (0x50 + 8 * sc) + j := by
  unfold aAd
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]; omega),
    toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP62
/-!
# q812 `alloc_slot` (Brief T): `NestFin`'s image and permission facts

- `wrote_final`: the nested path's final memory `nMF` is the recursive call's return memory with
  the bytes `WB ∨ WC` written (the parent slot, the new `meta`, `ctx.usage_by_class[sc]`,
  `ctx.active[sc]`), all read-write there.
- `wbc_img`: no image byte outside `HeapStatic` is written (slots and `meta`s are off the image,
  the two `ctx` words are `HeapStatic`).
- **`nestImg`**: `NestFin`'s five image/permission clauses: the image stays loaded, image
  permissions and VM metadata and the frozen bytes are the entry's (through both calls'
  `EnvKept` and the prologue's writes), permissions and VM metadata agree in the two runs.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CF4 (Ag)
open Q812CI (GF tA tO tRem enM clG clS cl_mem clG_addr clG_mp fa)

theorem hs_uAd (sc j : Nat) (hsc : sc < 48) (hj : j < 8) : HeapStatic (uAd sc + BitVec.ofNat 64 j) := by
  left
  unfold InRange
  rw [uAd_toNat sc j hsc hj]
  have e : mallocCtxAddr.toNat = 0x1011218 := rfl
  rw [e]; omega

theorem hs_aAd (sc j : Nat) (hsc : sc < 48) (hj : j < 8) : HeapStatic (aAd sc + BitVec.ofNat 64 j) := by
  left
  unfold InRange
  rw [aAd_toNat sc j hsc hj]
  have e : mallocCtxAddr.toNat = 0x1011218 := rfl
  rw [e]; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP78
/-!
# q812 `alloc_slot` (Brief T): the context on the nested path

- `ahm_head`, `ahm_none`: `activeHeadMeta` by the ring's head;
- `fmeta_s2`: `find?` by id in the final state is `niS`'s; **`ahm_s2_ne`**: the active head of every
  other class is the inner call's; **`ahm_s2_sc`**: class `sc`'s is the new `meta`;
- **`ctx_nest`**: `CtxRep` after stores into the context's `active[sc]` and `usage_by_class[sc]`
  only, given the two new words.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

theorem ahm_head {X : MallocngState} {sc gid : Nat} (h : (X.activeRings.getD sc []).head? = some gid) :
    activeHeadMeta X sc = Q812Rq.fmeta X gid := by
  unfold activeHeadMeta; rw [h]; rfl

theorem ahm_none {X : MallocngState} {sc : Nat} (h : (X.activeRings.getD sc []).head? = none) :
    activeHeadMeta X sc = 0#64 := by
  unfold activeHeadMeta; rw [h]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP85
/-!
# q812 `alloc_slot` (Brief T): the parent slot's bytes in the final memory

With `o = 16 * off + 4` (the child's base in the parent slot) and `n` the child's size, the stores
after `enframe` (`mN1`, the child's markers `mLp`, `mB`, `mC`) leave every parent-slot byte `e < Z`
outside the child (`e < o`, `e ≠ o - 3`, or `o + n ≤ e`) as `enframe` left it; byte `o - 3` holds
the nested tag `hd6 hb`.
- `tA_ne`, `WSE`, `insSE`, `insME`, `mLp_keep`, `post_keep`, `mN1_keep`;
- **`keep_fine`**, **`hdr_fine`**; `hd6_lo`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add enM RegA tRem)

theorem tA_ne (G : BitVec 64) {Z idx c1 c2 : Nat} (hne : c1 ≠ c2) (h1 : c1 ≤ Z) (h2 : c2 ≤ Z)
    (hZ : Z < 2 ^ 64) : tA G Z idx c1 ≠ tA G Z idx c2 := by
  unfold tA
  generalize 12 + idx * Z = K
  intro h
  have h3 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h3
  omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP88
/-!
# q812 `alloc_slot` (Brief T): the child's `meta` and header in the final memory

`segB` (`mB`) and `segC` (`mC`) store the child's `meta` fields at `mA` and its header at
`base = tA G Z idx o`; each field keeps its value through the later stores.
- values: `v_av`, `v_fr`, `v_hd`, `v_fm`, `v_pk`, `v_pk_lt`, `v_H`;
- `rd_w64_ne`, `rw_w64`, `bytes_rd`, `rw_fin`;
- **`child_meta`**: the child's `meta` words, header word and header byte in `mC (mB M2 …)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add enM rw_wS rd_wS_ne)

/-! ## Values -/

theorem v_hd (x a : BitVec 64) : (bfi5 x a).truncate 8 &&& 0x1f#8 = a.truncate 8 &&& 0x1f#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bfi5, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  rcases i with _|_|_|_|_|_|_|_|i <;> simp_all <;> omega

theorem v_hd5 : ∀ c, c < 32 → (BitVec.ofNat 64 c).truncate 8 &&& 0x1f#8 = BitVec.ofNat 8 (c % 32) := by
  decide

/-! ## Reads through the stores -/

theorem rw_w64 {m : Memory} {a : BitVec 64} (ea x : BitVec 64) (h : IsRw m a) : IsRw (m.write64 ea x) a :=
  rw_wS (m := m) .X64 ea x h

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP89
/-!
# q812 `alloc_slot` (Brief T): the child's `meta` fields and header after `segB`/`segC`

Each field is established by one store and kept through the later ones (`bytes_wS`, `bytes_w64`:
a store off the field's bytes keeps them). Addresses are put in a normal form (`addk`, `tA_add`)
and told apart by `CH`'s separation facts.
- `CH`; `bytes_wS`, `bytes_w64`, `rd1_wS`;
- **`ch_prev`**, **`ch_next`**, **`ch_mem`**, **`ch_avail`**, **`ch_freed`**, **`ch_flags_lo`**,
  **`ch_flags_hi`**, **`ch_hdr`**, **`ch_hb`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add enM rw_wS rd_wS_ne)

theorem bytes_wS {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (sz : MemWidth) (ea x : BitVec 64)
    (h : BytesAt m a bs)
    (hd : ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j) :
    BytesAt (m.writeSized sz ea x) a bs := fun i hi =>
  ⟨rw_wS _ _ _ (h i hi).1, (rd_wS_ne sz ea x _ (hd i hi)).trans (h i hi).2⟩

theorem bytes_w64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (ea x : BitVec 64)
    (h : BytesAt m a bs)
    (hd : ∀ i, i < bs.length → ∀ j, j < 8 → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j) :
    BytesAt (m.write64 ea x) a bs := bytes_wS (m := m) .X64 ea x h hd

theorem mm_ne' (mA : BitVec 64) {x y : Nat} (h : x ≠ y) (h1 : x < 2 ^ 63) (h2 : y < 2 ^ 63) :
    mA + BitVec.ofNat 64 x ≠ mA + BitVec.ofNat 64 y := by
  intro he
  have h3 := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h3
  omega

theorem add0 (a : BitVec 64) : a = a + BitVec.ofNat 64 0 := by simp

theorem rd1_wS {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : IsRw m a) :
    BytesAt (m.writeSized .B8 a v) a [v.truncate 8] := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  obtain rfl : i = 0 := by omega
  refine ⟨by rw [← add0]; exact rw_wS _ _ _ h, ?_⟩
  rw [← add0]
  simp only [Mem.writeSized, Q772.read8_write8, if_true, List.getElem_cons_zero]

theorem u16At_w16 {m : Memory} {a : BitVec 64} {v : BitVec 16} (h : Q772.RwN m a 2) :
    BytesAt (m.write16 a v) a (leBytes16 v) := by
  intro i hi
  have hi2 : i < 2 := by simpa [leBytes16] using hi
  refine ⟨?_, ?_⟩
  · unfold Mem.write16
    exact Q772.isRw_write8 _ _ _ _ (Q772.isRw_write8 _ _ _ _ (h i hi2))
  have : i = 0 ∨ i = 1 := by omega
  unfold Mem.write16
  rcases this with rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl


section
variable {M2 : Memory} {G : BitVec 64} {Z idx o : Nat} {mA : BitVec 64} {sc : Nat}
  {u x28 a1 c2 : BitVec 64} {hb : BitVec 8} {H : BitVec 16}

set_option maxHeartbeats 2000000 in
theorem ch_mem (C : CH M2 G Z idx o mA sc) :
    U64At (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (mA + 16#64) (tA G Z idx o) := by
  have ho := C.ho
  unfold mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  · exact u64At_w64 fun i hi => by (repeat (first | apply rw_wS | apply rw_w64)); (try simp only [addk, tA_add]); first | exact C.rM _ (by omega) | exact C.rS _ (by omega)
  all_goals
    intro i hi j hj
    try simp only [leBytes64, leBytes32, leBytes16, List.length_cons, List.length_nil, MemWidth.bytes,
      List.length_replicate] at hi hj
    try simp only [addk, tA_add]
    first
      | exact mm_ne' mA (by omega) (by omega) (by omega)
      | exact C.MS _ (by omega) _ (by omega)
      | exact (C.MS _ (by omega) _ (by omega)).symm
      | exact C.MA _ (by omega) _ (by omega)
      | exact C.MU _ (by omega) _ (by omega)
      | exact fun h => C.AS _ (by omega) _ (by omega) h.symm
      | exact fun h => C.US _ (by omega) _ (by omega) h.symm
      | exact tA_ne G (by omega) (by omega) (by omega) C.hZ

set_option maxHeartbeats 2000000 in
theorem ch_avail (C : CH M2 G Z idx o mA sc) :
    U32At (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (mA + 24#64) ((sub1V (avV a1)).truncate 32) := by
  have ho := C.ho
  unfold mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  · exact Q812CI.u32At_w32 _ fun i hi => by (repeat (first | apply rw_wS | apply rw_w64)); (try simp only [addk, tA_add]); first | exact C.rM _ (by omega) | exact C.rS _ (by omega)
  all_goals
    intro i hi j hj
    try simp only [leBytes64, leBytes32, leBytes16, List.length_cons, List.length_nil, MemWidth.bytes,
      List.length_replicate] at hi hj
    try simp only [addk, tA_add]
    first
      | exact mm_ne' mA (by omega) (by omega) (by omega)
      | exact C.MS _ (by omega) _ (by omega)
      | exact (C.MS _ (by omega) _ (by omega)).symm
      | exact C.MA _ (by omega) _ (by omega)
      | exact C.MU _ (by omega) _ (by omega)
      | exact fun h => C.AS _ (by omega) _ (by omega) h.symm
      | exact fun h => C.US _ (by omega) _ (by omega) h.symm
      | exact tA_ne G (by omega) (by omega) (by omega) C.hZ

set_option maxHeartbeats 2000000 in
theorem ch_freed (C : CH M2 G Z idx o mA sc) :
    U32At (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (mA + 28#64) ((frV a1 c2).truncate 32) := by
  have ho := C.ho
  unfold mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  · exact Q812CI.u32At_w32 _ fun i hi => by (repeat (first | apply rw_wS | apply rw_w64)); (try simp only [addk, tA_add]); first | exact C.rM _ (by omega) | exact C.rS _ (by omega)
  all_goals
    intro i hi j hj
    try simp only [leBytes64, leBytes32, leBytes16, List.length_cons, List.length_nil, MemWidth.bytes,
      List.length_replicate] at hi hj
    try simp only [addk, tA_add]
    first
      | exact mm_ne' mA (by omega) (by omega) (by omega)
      | exact C.MS _ (by omega) _ (by omega)
      | exact (C.MS _ (by omega) _ (by omega)).symm
      | exact C.MA _ (by omega) _ (by omega)
      | exact C.MU _ (by omega) _ (by omega)
      | exact fun h => C.AS _ (by omega) _ (by omega) h.symm
      | exact fun h => C.US _ (by omega) _ (by omega) h.symm
      | exact tA_ne G (by omega) (by omega) (by omega) C.hZ

set_option maxHeartbeats 2000000 in
theorem ch_hdr (C : CH M2 G Z idx o mA sc) :
    U64At (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (tA G Z idx o) mA := by
  have ho := C.ho
  unfold mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  · exact u64At_w64 fun i hi => by (repeat (first | apply rw_wS | apply rw_w64)); (try simp only [addk, tA_add]); first | exact C.rM _ (by omega) | exact C.rS _ (by omega)
  all_goals
    intro i hi j hj
    try simp only [leBytes64, leBytes32, leBytes16, List.length_cons, List.length_nil, MemWidth.bytes,
      List.length_replicate] at hi hj
    try simp only [addk, tA_add]
    first
      | exact mm_ne' mA (by omega) (by omega) (by omega)
      | exact C.MS _ (by omega) _ (by omega)
      | exact (C.MS _ (by omega) _ (by omega)).symm
      | exact C.MA _ (by omega) _ (by omega)
      | exact C.MU _ (by omega) _ (by omega)
      | exact fun h => C.AS _ (by omega) _ (by omega) h.symm
      | exact fun h => C.US _ (by omega) _ (by omega) h.symm
      | exact tA_ne G (by omega) (by omega) (by omega) C.hZ

set_option maxHeartbeats 2000000 in
theorem ch_hb (C : CH M2 G Z idx o mA sc) :
    BytesAt (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (tA G Z idx o + 8#64) [(hdV hb a1).truncate 8] := by
  have ho := C.ho
  unfold mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  apply bytes_wS
  · exact rd1_wS _ (by (repeat (first | apply rw_wS | apply rw_w64)); (try simp only [addk, tA_add]); first | exact C.rM _ (by omega) | exact C.rS _ (by omega))
  all_goals
    intro i hi j hj
    try simp only [leBytes64, leBytes32, leBytes16, List.length_cons, List.length_nil, MemWidth.bytes,
      List.length_replicate] at hi hj
    try simp only [addk, tA_add]
    first
      | exact mm_ne' mA (by omega) (by omega) (by omega)
      | exact C.MS _ (by omega) _ (by omega)
      | exact (C.MS _ (by omega) _ (by omega)).symm
      | exact C.MA _ (by omega) _ (by omega)
      | exact C.MU _ (by omega) _ (by omega)
      | exact fun h => C.AS _ (by omega) _ (by omega) h.symm
      | exact fun h => C.US _ (by omega) _ (by omega) h.symm
      | exact tA_ne G (by omega) (by omega) (by omega) C.hZ

set_option maxHeartbeats 2000000 in
theorem ch_flags_lo (C : CH M2 G Z idx o mA sc) :
    BytesAt (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (mA + 32#64) (leBytes16 ((w2V sc c2 H).truncate 16)) := by
  have ho := C.ho
  unfold mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  · exact u16At_w16 fun i hi => by (repeat (first | apply rw_wS | apply rw_w64)); (try simp only [addk, tA_add]); first | exact C.rM _ (by omega) | exact C.rS _ (by omega)
  all_goals
    intro i hi j hj
    try simp only [leBytes64, leBytes32, leBytes16, List.length_cons, List.length_nil, MemWidth.bytes,
      List.length_replicate] at hi hj
    try simp only [addk, tA_add]
    first
      | exact mm_ne' mA (by omega) (by omega) (by omega)
      | exact C.MS _ (by omega) _ (by omega)
      | exact (C.MS _ (by omega) _ (by omega)).symm
      | exact C.MA _ (by omega) _ (by omega)
      | exact C.MU _ (by omega) _ (by omega)
      | exact fun h => C.AS _ (by omega) _ (by omega) h.symm
      | exact fun h => C.US _ (by omega) _ (by omega) h.symm
      | exact tA_ne G (by omega) (by omega) (by omega) C.hZ

set_option maxHeartbeats 1000000 in
theorem ch_prev (C : CH M2 G Z idx o mA sc) :
    U64At (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) mA mA := by
  unfold mC
  refine bytes_wS .X64 (aAd sc) mA (bytes_w64 (mA + 8#64) mA (u64At_w64 fun i hi => ?_) ?_) ?_
  · unfold mB mB6
    repeat (first | apply rw_wS | apply rw_w64)
    exact C.rM i (by omega)
  · intro i hi j hj
    simp only [leBytes64, List.length_cons, List.length_nil] at hi
    rw [addk]; exact mm_ne' mA (by omega) (by omega) (by omega)
  · intro i hi j hj
    simp only [leBytes64, List.length_cons, List.length_nil] at hi
    exact C.MA i (by omega) j hj

set_option maxHeartbeats 1000000 in
theorem ch_next (C : CH M2 G Z idx o mA sc) :
    U64At (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (mA + 8#64) mA := by
  unfold mC
  refine bytes_wS .X64 (aAd sc) mA (u64At_w64 fun i hi => ?_) ?_
  · unfold mB mB6
    repeat (first | apply rw_wS | apply rw_w64)
    rw [addk]; exact C.rM _ (by omega)
  · intro i hi j hj
    simp only [leBytes64, List.length_cons, List.length_nil] at hi
    rw [addk]; exact C.MA _ (by omega) j hj

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC31
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's length bounds

Every `(cnt, len)` of `GLen` has `len` a positive multiple of `4096` of at most `1081344` bytes (264
pages): the group size `size · cnt` is at most `0xfffff` for every class and usage (`gA_le`: small
classes by the table, medium ones by the halving loops), the reduced counts are at most `5`, and a
trimmed group is `round_up(req + 20, 4096)` with `req + 4 ≤ stride`. `glen_len`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

namespace Q812AS

theorem hvU_eq (u : Nat) : ∀ n c, ∃ i, i ≤ n ∧ hvU u n c = c / 2 ^ i := by
  intro n
  induction n with
  | zero => intro c; exact ⟨0, Nat.le_refl _, by simp [hvU]⟩
  | succ n ih =>
    intro c
    show ∃ i, i ≤ n + 1 ∧ (if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c) = c / 2 ^ i
    split
    · obtain ⟨i, hi, e⟩ := ih (c / 2)
      refine ⟨i + 1, by omega, ?_⟩
      rw [e, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · exact ⟨0, by omega, by simp⟩

theorem cM_tab : ∀ sc, sc < 48 → ∀ i, i ≤ 6 →
    sizeClassUnits sc * 16 * hvS (sizeClassUnits sc * 16) 6 (mT sc / 2 ^ i) ≤ 0xfffff := by
  decide +kernel

theorem cS_tab : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → sizeClassUnits sc * 16 * sT sc i ≤ 0xfffff := by
  decide +kernel

theorem cntOf_size (sc u : Nat) (hsc : sc < 48) : sizeClassUnits sc * 16 * cntOf sc u ≤ 0xfffff := by
  unfold cntOf
  split
  · rename_i h8
    unfold cS
    split
    · exact cS_tab sc h8 0 (by decide)
    split
    · exact cS_tab sc h8 1 (by decide)
    · exact cS_tab sc h8 2 (by decide)
  · unfold cM
    obtain ⟨i, hi, e⟩ := hvU_eq u 6 (mT sc)
    rw [e]; exact cM_tab sc hsc i hi

theorem gA_le (sc u : Nat) (hsc : sc < 48) : sizeClassUnits sc * 16 * c2 sc u ≤ 0xfffff := by
  unfold c2
  split
  · rename_i h; omega
  · exact cntOf_size sc u hsc

theorem rnd_toNat (a : Nat) (ha : a ≤ 0xfffff) :
    (rnd (BitVec.ofNat 64 a)).toNat = (a + 16 + 4095) / 4096 * 4096 := by
  unfold rnd
  have h1 : (0xfffffffffffffff0#64 - BitVec.ofNat 64 a).toNat = 2 ^ 64 - 16 - a := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp; omega
  have h2 : ((0xfffffffffffffff0#64 - BitVec.ofNat 64 a) &&& 4095#64).toNat = (2 ^ 64 - 16 - a) % 4096 := by
    rw [BitVec.toNat_and, h1, show (4095#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, h2, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (16#64 : BitVec 64).toNat = 16 from rfl]
  omega

theorem rrq_toNat (r : Nat) (hr : r ≤ 0xfffff) :
    (rrq r).toNat = (r + 20 + 4095) / 4096 * 4096 := by
  unfold rrq
  have h1 : (0xffffffffffffffec#64 - BitVec.ofNat 64 r).toNat = 2 ^ 64 - 20 - r := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp; omega
  have h2 : ((0xffffffffffffffec#64 - BitVec.ofNat 64 r) &&& 4095#64).toNat = (2 ^ 64 - 20 - r) % 4096 := by
    rw [BitVec.toNat_and, h1, show (4095#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, h2, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (20#64 : BitVec 64).toNat = 20 from rfl]
  omega

theorem gAv_eq (p : MArgs) (X : MallocngState) (hsc : p.sc < 48) :
    gAv p X = BitVec.ofNat 64 (sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) := by
  unfold gAv
  apply BitVec.eq_of_toNat_eq
  have := gA_le p.sc (X.usageByClass.getD p.sc 0#64).toNat hsc
  have hu := Q812C.units_le p.sc hsc
  have hc := c2_le p.sc (X.usageByClass.getD p.sc 0#64).toNat hsc
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := sizeClassUnits p.sc * 16) (by omega),
    Nat.mod_eq_of_lt (a := c2 p.sc _) (by omega), Nat.mod_eq_of_lt (by omega)]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC32
/-!
# q812 `alloc_slot` (Brief T, integration): the memory residual `GrpMMem3`

`MF3` at `mmap`'s entry on every mapped-group path: the `mmap` frame window and the 0x60-byte frame
are stack bytes below the entry `sp` (read-write at entry, kept by `alloc_group`'s writes and by
alloc_meta as `others`); the length is a positive multiple of 4096 of at most 264 pages
(`glen_len`); the gap from alloc_meta's address-space room (`inner_va`, depth 0) and the physical
budget (`inner_phys`, depth 0); alloc_meta's `meta` is a carved slot of a `meta_area` page of its
output state (`FlightOk`), read-write (`MetaAreaRep`), off the image and off `others` (`MSep`).
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.VM

open Q812L2

theorem pau_id {n : Nat} (h : n % 4096 = 0) : pageAlignUp n = n := by
  unfold pageAlignUp PAGE_SIZE; omega

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem win_stk {p : MArgs} {s : Bool → State} (c : SC env p s) (b : Bool) {a : BitVec 64}
    (h : Win (aB (s false).sp) 0x40 a) : stackBelow p.stackLo (s b).sp a := by
  have h1 := (c.stk false).1; unfold allocSlotStack at h1
  have h2 := c.aBn
  unfold Win at h; unfold stackBelow; rw [c.sp b]; omega

/-- A stack byte below the entry `sp`: read-write at alloc_meta's return, off the image, `others`. -/
theorem frame_rwU {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (b : Bool) {a : BitVec 64}
    (h : stackBelow p.stackLo (s b).sp a) : IsRw (U b).mem a ∧ ¬ InImage a ∧ env.others a := by
  obtain ⟨c, HW, M, T, G, hT, -, P, -⟩ := H
  obtain ⟨hrw, himg⟩ := (c.stk b).2.2 a h
  have hoth : env.others a := (c.sec b).2.2 a h
  obtain ⟨wT, hwT⟩ := hT b
  have hM : IsRw (T b).mem a := by
    rw [hwT.1.mem]; exact Q772.isRw_congr ⟨(G.wr b).perm a, (G.wr b).vm a⟩ hrw
  exact ⟨Q772.isRw_congr ((P.post b).2.2.1.2.2.1 a hoth) hM, himg, hoth⟩

/-- alloc_meta's `meta`: a carved slot of a `meta_area` page of its output state. -/
theorem x0_geom {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) :
    ∃ ma ∈ w.st.metaAreas, ∃ j, j < 101 ∧
      (U false).regs.read 0 = ma.base + BitVec.ofNat 64 (24 + 40 * j) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 := by
  obtain ⟨c, HW, M, T, G, hT, -, P, -⟩ := H
  have A := (P.post false).2.2
  have hfo := A.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
  exact Q812CI.meta_geom A.2.1 ((hfo.2 _ (by simp)).1)

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC33
/-!
# q812 `alloc_slot` (Brief T, integration): the memory after the `seq` wrap

`mSqW U X sc b = mW (bMem (U b).mem X sc)`: the bounce byte, then `unmap_seq` zeroed and `seq = 1`
(the wrap's analogue of `mSq`). Its permissions are `U b`'s (`mSqW_perm`), its VM metadata too when
the context is mapped read-write (`mSqW_vm`), read-write bytes stay read-write (`isRw_mSqW`), and
bytes off the three stores keep their values (`mSqW_keep`). Used by the replayed chain
(`AllocSlot_IC34`…, namespace `Q812AS.VM.VW`).
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.VM.VW

open Q812L2
open Q812CI (zz zz_wrote)

theorem zz_perm (m : Memory) (A a : BitVec 64) : ∀ n, (zz m A n).perm a = m.perm a
  | 0 => rfl
  | n + 1 => by
    show ((zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8).perm a = _
    rw [Q772.perm_write8, zz_perm m A a n]

theorem mSqW_perm (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) (a : BitVec 64) :
    (mSqW U X sc b).perm a = (U b).mem.perm a := by
  unfold mSqW mW
  simp only [Mem.writeSized, Q772.perm_write8]
  rw [zz_perm]
  unfold bMem; split <;> simp only [Mem.writeSized, Q772.perm_write8]

theorem ctxW_rw {m : Memory} {st : MallocngState} (h : CtxRep m st) (X : MallocngState) (sc : Nat)
    {o : Nat} (ho : o < 0x3a0) : IsRw (bMem m X sc) (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have q := bMem_rw m X sc (mallocCtxAddr + BitVec.ofNat 64 o) 1 (fun i hi => by
    have : i = 0 := by omega
    subst this; simpa using ctxB_rw h ho) 0 (by decide)
  simpa using q

theorem uqA_add (j : Nat) : uqA + BitVec.ofNat 64 j = mallocCtxAddr + BitVec.ofNat 64 (0x350 + j) := by
  unfold uqA; rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem mSqW_vm (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) (a : BitVec 64)
    {st : MallocngState} (hsc : sc < 48) (hctx : CtxRep (U b).mem st) :
    (mSqW U X sc b).vmMeta a = (U b).mem.vmMeta a := by
  have hz : ∀ j, j < 32 → IsRw (bMem (U b).mem X sc) (uqA + BitVec.ofNat 64 j) := fun j hj => by
    rw [uqA_add]; exact ctxW_rw hctx X sc (by omega)
  have W := zz_wrote (bMem (U b).mem X sc) uqA hz 32 (Nat.le_refl _)
  have hs : IsRw (zz (bMem (U b).mem X sc) uqA 32) seqAddr :=
    W.isRw (ctxW_rw hctx X sc (o := 0x390) (by omega))
  unfold mSqW mW
  simp only [Mem.writeSized]
  rw [Q772.vmMeta_write8 _ _ _ _ hs, W.vm a]
  unfold bMem
  split
  · next h =>
    have h7 : 7 ≤ sc := by unfold acct at h; simp at h; omega
    rw [Q772.vmMeta_write8 _ _ _ _ (show IsRw (U b).mem (bAddr sc) from ctxB_rw hctx (o := 0x370 + (sc - 7)) (by omega))]
  · rfl

end Q812AS.VM.VW
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC50
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's return reduced to its final memory

`GrpMRet` (both variants, `VX` over `mSq` and `VX.W` over the wrap's `mSqW`) at `alloc_slot`'s return
after the mapped group: the stop, the restored registers (the outer frame survives `mq`, the `mmap`
wrapper's window, `mapZero` and `mGF`'s stores: `frameFin`, then `restore`), the return address and
`sp`, `tpidr_el0`, `v8`–`v15`, `fpsr`, `exclFails`, `x31` (alloc_meta's `LowEq`), the `os` fields
(`execMmapAt` only moves `physMemAvail`) and `AbiReturn` are discharged here (`retCore`). What is
left, **`GrpMFin`**, is about the final memory `mGF ..` only (`FinOut`, as `NestFin` for the nested
path): the claim `w'` (`idx = 0`), `Ext`, `RegNew`, the image and low-equivalence facts of `finalSU`,
and `SPost`'s memory clauses. **`grpMRet_of`**, **`grpMRetW_of`**, and in `Q812AS`
**`allocSlot_dev26 hF`**: the published type from `GrpMFin` alone.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa)

/-- A store of at most 8 bytes at `ea` misses a byte `a` off `[ea, ea + 8)`. -/
theorem rdW (m : Memory) (sz : MemWidth) (ea v : BitVec 64) {a : BitVec 64}
    (h : ea.toNat + 8 < 2 ^ 64 ∧ (a.toNat < ea.toNat ∨ ea.toNat + 8 ≤ a.toNat)) :
    (m.writeSized sz ea v).read8 a = m.read8 a := by
  obtain ⟨he, hd⟩ := h
  have hne : ∀ i, i < 8 → a ≠ ea + BitVec.ofNat 64 i := fun i hi e => by
    have := congrArg BitVec.toNat e; rw [toNat_addc _ _ (by omega)] at this; omega
  have h0 : a ≠ ea := fun e => by subst e; omega
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64, Q772.read8_write8,
    hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
    hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), h0, if_false]

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC51
/-!
# q812 `alloc_slot` (Brief T, integration): `GrpMFin`'s image and permission clauses

- `MQI`, `mqi_sq`, `mqi_sqW`: the memory before `mmap` (`mSq`, the wrap's `mSqW`) has alloc_meta's
  permissions and VM metadata, and its bytes off `ctx`;
- `WG`, **`wrote_mGF`**: `mGF`'s stores write exactly the new `meta` (40 bytes), the group header
  (16 bytes at `x`), and three `ctx` words, all read-write;
- `nimg_reg`: the `mmap`ed range misses the image (each image page has a byte mapped at entry,
  `AllocMetaV3`'s `nimg_page` with the region asked unmapped only on image bytes);
- `mz_perm_congr`, `mz_vm_congr`: `mapZero` is a function of the permissions and VM metadata;
- **`grpImg`**: `FinOut`'s five image/permission clauses for the final memory;
- **`GrpMFin2`** (`FinOut2`: `FinOut` without them), **`grpMFin_of`**, **`allocSlot_dev27`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz)

theorem zz_rd (m : Memory) (A a : BitVec 64) :
    ∀ n, (∀ j, j < n → a ≠ A + BitVec.ofNat 64 j) → (zz m A n).read8 a = m.read8 a
  | 0, _ => rfl
  | n + 1, h => by
    show ((zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8).read8 a = _
    rw [Q772.read8_write8, if_neg (h n (by omega)), zz_rd m A a n (fun j hj => h j (by omega))]

theorem bMem_rd (m : Memory) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (hC : a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat) : (bMem m X sc).read8 a = m.read8 a := by
  unfold bMem
  split
  · next hc =>
    have h38 : sc ≤ 38 := by unfold acct at hc; simp at hc; omega
    have t := tBA sc hsc
    have hne : ¬ (a = bAddr sc) := fun e => by
      have := congrArg BitVec.toNat e
      rw [t] at this
      omega
    rw [Q772.read8_write8, if_neg hne]
  · rfl

theorem mqi_sq (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {st : MallocngState}
    (hctx : ∀ b, CtxRep (U b).mem st) : MQI U (mSq U X sc) := fun b a => by
  refine ⟨mSq_perm U X sc b a, mSq_vm U X sc b a hsc
    (fun _ => show IsRw (U b).mem (bAddr sc) from ctxB_rw (hctx b) (o := 0x370 + (sc - 7)) (by omega))
    (VW.ctxW_rw (hctx b) X sc (o := 0x390) (by omega)), fun hC => ?_⟩
  unfold mSq
  rw [rdW _ _ _ _ ⟨by rw [tSq]; omega, by rw [tSq]; omega⟩, bMem_rd _ X hsc hC]

theorem mqi_sqW (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {st : MallocngState}
    (hctx : ∀ b, CtxRep (U b).mem st) : MQI U (VW.mSqW U X sc) := fun b a => by
  refine ⟨VW.mSqW_perm U X sc b a, VW.mSqW_vm U X sc b a hsc (hctx b), fun hC => ?_⟩
  unfold VW.mSqW mW
  rw [rdW _ _ _ _ ⟨by rw [tSq]; omega, by rw [tSq]; omega⟩,
    zz_rd _ _ _ 32 (fun j hj => ne_tn (by
      rw [VW.uqA_add, toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega)),
    bMem_rd _ X hsc hC]

theorem wrote_mGF {M : Memory} {mA x len : BitVec 64} {cn : BitVec 32} {sc c sz : Nat} {u : BitVec 64}
    {hb : BitVec 8} (hrA : ∀ i, i < 40 → IsRw M (mA + BitVec.ofNat 64 i))
    (hrx : ∀ i, i < 16 → IsRw M (x + BitVec.ofNat 64 i)) (hu : Q772.RwN M (uAd sc) 8)
    (hac : Q772.RwN M (aAd sc) 8) (hcn : Q772.RwN M (mallocCtxAddr + 0x0c#64) 4) :
    Q772.Wrote (WG mA x sc) M (mGF M mA x len cn sc c sz u hb) := by
  have iM : ∀ k n, k + n ≤ 40 → Q772.InSet (WG mA x sc) (mA + BitVec.ofNat 64 k) n :=
    fun k n h i hi => Or.inl ⟨k + i, by omega, addk mA k i⟩
  have rM : ∀ k n, k + n ≤ 40 → Q772.RwN M (mA + BitVec.ofNat 64 k) n :=
    fun k n h i hi => by rw [addk]; exact hrA _ (by omega)
  have iM0 : Q772.InSet (WG mA x sc) mA 8 := fun i hi => Or.inl ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN M mA 8 := fun i hi => hrA i (by omega)
  have iX0 : Q772.InSet (WG mA x sc) x 8 := fun i hi => Or.inr (Or.inl ⟨i, by omega, rfl⟩)
  have rX0 : Q772.RwN M x 8 := fun i hi => hrx i (by omega)
  have iX8 : Q772.InSet (WG mA x sc) (x + 8#64) 1 := fun i hi => Or.inr (Or.inl ⟨8 + i, by omega, addk x 8 i⟩)
  have rX8 : Q772.RwN M (x + 8#64) 1 := fun i hi => by rw [addk]; exact hrx _ (by omega)
  have iU : Q772.InSet (WG mA x sc) (uAd sc) 8 := fun i hi => Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have iA : Q772.InSet (WG mA x sc) (aAd sc) 8 := fun i hi => Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  have iC : Q772.InSet (WG mA x sc) (mallocCtxAddr + 0x0c#64) 4 :=
    fun i hi => Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  unfold mGF mC mB mB6 mA2
  refine wrote_step (sz := .X64) ?_ _ iA hac
  refine wrote_step (sz := .X64) ?_ _ (iM 8 8 (by omega)) (rM 8 8 (by omega))
  refine wrote_step (sz := .X64) ?_ _ iM0 rM0
  refine wrote_step (sz := .H16) ?_ _ (iM 0x20 2 (by omega)) (rM 0x20 2 (by omega))
  refine wrote_step (sz := .W32) ?_ _ (iM 0x18 4 (by omega)) (rM 0x18 4 (by omega))
  refine wrote_step (sz := .B8) ?_ _ iX8 rX8
  refine wrote_step (sz := .X64) ?_ _ iX0 rX0
  refine wrote_step (sz := .W32) ?_ _ (iM 0x1c 4 (by omega)) (rM 0x1c 4 (by omega))
  refine wrote_step (sz := .X64) ?_ _ (iM 0x10 8 (by omega)) (rM 0x10 8 (by omega))
  refine wrote_step (sz := .W32) ?_ _ (iM 0x18 4 (by omega)) (rM 0x18 4 (by omega))
  refine wrote_step (sz := .X64) ?_ _ iU hu
  refine wrote_step (sz := .W32) ?_ _ iC hcn
  refine wrote_step (sz := .X64) ?_ _ (iM 0x20 8 (by omega)) (rM 0x20 8 (by omega))
  exact Q772.Wrote.refl _ _

theorem sub_lt {a x : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) :
    (a - x).toNat < n ↔ x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + n := by
  rw [BitVec.toNat_sub]
  have := a.isLt; have := x.isLt
  by_cases h : x.toNat ≤ a.toNat
  · have e : (2 ^ 64 - x.toNat + a.toNat) % 2 ^ 64 = a.toNat - x.toNat := by omega
    rw [e]; omega
  · have e : (2 ^ 64 - x.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - x.toNat + a.toNat := by omega
    rw [e]; omega

/-- A page-aligned range unmapped on the image misses the image (`Q812AM3.nimg_page`, asking the
range unmapped only on image bytes). -/
theorem nimg_reg {u : State} (ld : ImageLoaded u) (eok : EnvOk u) {x : BitVec 64} {n : Nat}
    (hv : ∀ a, (a - x).toNat < n → InImage a → u.mem.perm a = none) (hal : x.toNat % 4096 = 0)
    (hn : n % 4096 = 0) (hx : x.toNat + n ≤ 2 ^ 48) {a : BitVec 64} (ha : (a - x).toNat < n) :
    ¬ InImage a := by
  intro hi
  have hi' := hi
  unfold InImage InRange at hi'
  have e0 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e0] at hi'
  have hxa := (sub_lt (by omega)).1 ha
  have key : ∀ w : BitVec 64, a.toNat / 4096 * 4096 ≤ w.toNat →
      w.toNat < a.toNat / 4096 * 4096 + 4096 → (u.mem.perm w).isSome → False := by
    intro w h1 h2 h3
    have wi : InImage w := by
      unfold InImage InRange; rw [e0]; omega
    have := hv w ((sub_lt (by omega)).2 ⟨by omega, by omega⟩) wi
    rw [this] at h3; cases h3
  have wr : ∀ w : BitVec 64, InWritableImage w → (u.mem.perm w).isSome := fun w h => by
    rw [(eok.2.1 w h).1]; rfl
  by_cases p0 : a.toNat < 0x1001000
  · obtain ⟨q, hq, -⟩ := (Q812C.roData_of_loaded ld 0 (by omega)).1
    refine key (0x1000000#64 + BitVec.ofNat 64 0) (by simp; omega) (by simp; omega) ?_
    rw [hq]; rfl
  by_cases p1 : a.toNat < 0x100f000
  · have := (Q772.code_of_loaded ld (a.toNat / 4096 * 4096 - 0x1001000) (by omega)).1
    have et : (0x1001000#64 + BitVec.ofNat 64 (a.toNat / 4096 * 4096 - 0x1001000)).toNat =
        a.toNat / 4096 * 4096 := by
      rw [toNat_add_ofNat _ _ (by simp; omega)]; simp; omega
    exact key _ (by rw [et]; omega) (by rw [et]; omega) (by rw [this]; rfl)
  by_cases p2 : a.toNat < 0x1010000
  · exact key 0x100fe10#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inl (by unfold InRange; simp)))
  by_cases p3 : a.toNat < 0x1011000
  · exact key 0x1010e78#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inr (by unfold InRange; simp)))
  · exact key 0x1011000#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inr (by unfold InRange; simp)))

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC52
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's final bytes agree in the two runs

`FinOut2`'s `hML`: outside the outer call's memory secrets (`p.sec`'s bytes, the stack below the
entry `sp`) the final memories of the two runs agree.
- `am_pub`: a byte public for `alloc_slot` is public for alloc_meta's call (`pA`);
- `ml_sq`, `ml_sqW`: `mq`'s stores are the same in both runs; `ml_mz`: so are `mapZero`'s (same
  permissions); the wrapper's window is stack below the entry `sp` (secret);
- `mq_lo`: `mq` keeps `ctx`'s bytes below `unmap_seq`, so `ctx.mmap_counter` and
  `ctx.usage_by_class[sc]` (read before `mGF`'s stores: `cn`, `u`) are the pure state's in both
  runs; the new `meta`'s word at `+0x20` (read by `segA`) is public (`meta_area` bytes are neither
  live nor `others`);
- `ml_mGF`; **`grpML`**; **`GrpMFin3`** (`FinOut2` without `hML`), `grpMFin2_of`, **`allocSlot_dev28`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz ML)

theorem bMem_lo (m : Memory) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (hC : a.toNat < 16847384 + 0x350) : (bMem m X sc).read8 a = m.read8 a := by
  unfold bMem
  split
  · have t := tBA sc hsc
    have hne : ¬ (a = bAddr sc) := fun e => by
      have := congrArg BitVec.toNat e
      rw [t] at this
      omega
    rw [Q772.read8_write8, if_neg hne]
  · rfl

theorem mql_sq (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) : MQL U (mSq U X sc) :=
  fun b a hC => by
    unfold mSq
    rw [rdW _ _ _ _ ⟨by rw [tSq]; omega, by rw [tSq]; omega⟩, bMem_lo _ X hsc hC]

theorem mql_sqW (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) : MQL U (VW.mSqW U X sc) :=
  fun b a hC => by
    unfold VW.mSqW mW
    rw [rdW _ _ _ _ ⟨by rw [tSq]; omega, by rw [tSq]; omega⟩,
      zz_rd _ _ _ 32 (fun j hj => ne_tn (by
        rw [VW.uqA_add, toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega)),
      bMem_lo _ X hsc hC]

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC53
/-!
# q812 `alloc_slot` (Brief T, integration): `MemFrame` and `PermKept` on the mapped-group path

- `amReg`: an allocator region byte of alloc_meta's output was a region at entry or unmapped then;
- `mfp_up`: alloc_meta's footprint (entered at `T0`) lies in `alloc_slot`'s (entered at `s`);
- **`uFrame`**: a byte off `alloc_slot`'s footprint `MFp` has, at alloc_meta's return, the entry's
  permission, VM metadata and value (the prologue's writes and alloc_meta's `MemFrame`);
- **`grpPK`**: `PermKept env.others` for the final memory (`others` bytes are mapped, so `mapZero`
  misses them; `mGF`'s and the window's writes keep permissions);
- **`grpMF`**: `MemFrame` for the final memory: `mGF`'s footprint (the new `meta`: a region byte
  neither live nor in flight, or unmapped at entry; the header: inside the fresh mapping; three `ctx`
  words), the window (stack), the fresh mapping (unmapped at entry, off the image) and `mq`'s `ctx`
  bytes all lie in `MFp`;
- **`GrpMFin4`** (`FinOut4`: `FinOut3` without `MemFrame`, `PermKept`), `grpMFin3_of`,
  **`allocSlot_dev29`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz ML)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- alloc_meta's `RegNew`, carried to `alloc_slot`'s entry. -/
theorem amReg {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (b : Bool) {a : BitVec 64} (ha : InMRegion w.st w.rs a) :
    InMRegion p.st p.rs a ∨ (s b).mem.perm a = none := by
  obtain ⟨c, HW, M0, T0, G, hT0, -, P, -⟩ := H
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.toGS.gm
  rcases (P.post b).2.2.2.2.2.2.2.2.2.2.2 a ha with h | h
  · left; rw [show (pA p (s false) X).st = X from rfl, hX] at h; exact hf.rt.reg h
  · right; rw [← (G.toGS.wr b).perm, ← hv0.mem]; exact h

end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC54
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's pure insertion (`StateInv`)

The mapped path of `alloc_group` (`sc < 48`) appends a new group `gMp` over a fresh mapping `base`
of `mp` pages: `lastIdx + 1` slots, all free, `active_idx = ai`, `avail_mask = (2 << ai) - 1`,
`freed_mask` the slots above `ai` (musl: `(2u << (cnt-1)) - 1 - avail_mask`), its `meta` `mA`
(alloc_meta's result, in flight) linked to itself on the empty ring `sc`: `mpS`.

`MPL`: the hypotheses (as TB's `NL` for the nested insertion, `AllocSlot_NP22`). Here:
- `MPL.noBump`: with ring `sc` empty, no group of class `sc` is partially activated (such a group
  has a `freed_mask` bit, so it is on its ring);
- **`gwf_mpG`**, `gwf_mp`: `GroupWf` of the new and the old groups;
- **`stateInv_mp`**: `StateInv (mpS ..)`; `ring_mp_ne`, `ring_mp_sc`, `groups_mp_len`, `find_mp`,
  `find_mp_new`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.MP

open Q812AS (full_getLsbD full_toNat getElem_set_if)

theorem frM_getLsbD (ai l i : Nat) (hl : l < 32) (ha : ai ≤ l) :
    (frM ai l).getLsbD i = decide (ai < i ∧ i ≤ l ∧ i < 32) := by
  unfold frM
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, full_getLsbD _ _ hl, full_getLsbD _ _ (by omega)]
  by_cases h1 : i < 32 <;> by_cases h2 : ai < i <;> by_cases h3 : i ≤ l <;> simp [h1, h2, h3] <;> omega

theorem frM_lt (ai l : Nat) (hl : l < 32) : (frM ai l).toNat < 2 ^ (l + 1) := by
  unfold frM
  rw [BitVec.toNat_and, full_toNat _ hl]
  have := Nat.two_pow_pos (l + 1)
  exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)

section
variable {st : MallocngState} {mA base : BitVec 64} {sc l ai mp : Nat}

theorem mem_mp {y : GroupDesc} (hy : y ∈ (mpS st mA base sc l ai mp).groups) :
    y ∈ st.groups ∨ y = gMp st.nextGroupId mA base sc l ai mp := by
  unfold mpS at hy; simpa using hy

theorem mp_mem {y : GroupDesc} (hy : y ∈ st.groups) : y ∈ (mpS st mA base sc l ai mp).groups := by
  unfold mpS; simp [hy]

theorem gMp_mem : gMp st.nextGroupId mA base sc l ai mp ∈ (mpS st mA base sc l ai mp).groups := by
  unfold mpS; simp

theorem MPL.lt_next (N : MPL st mA base sc l ai mp) {x : GroupDesc} (hx : x ∈ st.groups) :
    x.groupId < st.nextGroupId := (si_wf N.hsi x hx).1

theorem MPL.ne_next (N : MPL st mA base sc l ai mp) {x : GroupDesc} (hx : x ∈ st.groups) :
    x.groupId ≠ st.nextGroupId := Nat.ne_of_lt (N.lt_next hx)

/-- With ring `sc` empty, no group of class `sc` is partially activated. -/
theorem MPL.noBump (N : MPL st mA base sc l ai mp) {x : GroupDesc} (hx : x ∈ st.groups)
    (h1 : x.sc = sc) (h2 : x.activeIdx < x.lastIdx) : False := by
  have hsi := N.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w22, _⟩ := si_wf N.hsi x hx
  have hb := w22 x.lastIdx h2 (Nat.le_refl _)
  have hoff : x.sc ≥ 48 ∨ ∀ (hs : x.sc < st.activeRings.length), x.groupId ∉ st.activeRings[x.sc]'hs := by
    right; intro hs hm
    have e : st.activeRings[x.sc]'hs = st.activeRings[sc]'(by rw [← h1]; exact hs) := by simp [h1]
    rw [e, N.hring] at hm; cases hm
  obtain ⟨_, _, e3⟩ := c27.2 x hx hoff
  have := (e3 (by rw [h1]; exact N.hsc)).2
  rw [this] at hb; simp at hb

theorem sc_mp {x : GroupDesc} {j : Nat} {b : Bool} {sl : SlotStatus} (h : Q812Rq.SC st x j b sl) :
    Q812Rq.SC (mpS st mA base sc l ai mp) x j b sl := by
  unfold Q812Rq.SC at h ⊢
  split at h
  · exact h
  · exact h
  · obtain ⟨a1, a2, a3, a4, cg, hcg, rest⟩ := h
    exact ⟨a1, a2, a3, a4, cg, mp_mem hcg, rest⟩

theorem gwf_mp (N : MPL st mA base sc l ai mp) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (mpS st mA base sc l ai mp) x := by
  have hwf := si_wf N.hsi x hx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24⟩ := hwf
  refine ⟨by show x.groupId < st.nextGroupId + 1; omega, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, ?_, ?_⟩
  · intro h1 h2 g2 hg2 h3 h4
    rcases mem_mp hg2 with hg2 | rfl
    · exact c23 h1 h2 g2 hg2 h3 h4
    · exact (N.noBump hx h3.symm h2).elim
  · intro j hj
    show Q812Rq.SC _ _ j _ _
    exact sc_mp (Q812Rq.sc_of (si_wf N.hsi x hx) j hj)

theorem gwf_mpG (N : MPL st mA base sc l ai mp) :
    GroupWf (mpS st mA base sc l ai mp) (gMp st.nextGroupId mA base sc l ai mp) := by
  have hl := N.hlast
  have ha := N.hai
  have hb := N.b16; have hb2 := N.bal; have hb3 := N.b48; have hm := N.hmp
  refine ⟨?_, N.hcm0, N.hcmc, ?_, ?_, hl, ha, rfl, Or.inl N.hsc, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simp [gMp], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show st.nextGroupId < st.nextGroupId + 1; omega
  · intro h; have hb' := hb; simp only [gMp] at h; rw [h] at hb'; simp at hb'
  · show base.toNat % 16 = 0; omega
  · intro h; have := N.hsc; simp only [gMp, MMAP_SC] at h; omega
  · constructor
    · intro _; exact hm
    · intro _; rfl
  · intro _
    refine ⟨rfl, ?_, hb2, N.hfit, ?_⟩
    · show PURE_MMAP_MIN_ADDR ≤ base.toNat; unfold PURE_MMAP_MIN_ADDR; omega
    · show base.toNat + mp * 4096 ≤ PURE_USER_VA_LIMIT; unfold PURE_USER_VA_LIMIT; omega
  · intro h; simp only [gMp] at h; omega
  · intro _ _; exact N.hscs
  · exact N.hsmall
  · have := N.hsc
    exact ⟨fun _ => by simp only [gMp]; omega, by simp only [gMp]; omega⟩
  · show BitVec.ofNat 32 (2 ^ (ai + 1) - 1) &&& frM ai l = 0#32
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, full_getLsbD _ _ (by omega), frM_getLsbD _ _ _ hl ha]
    by_cases h1 : j ≤ ai <;> simp [h1] <;> omega
  · show (BitVec.ofNat 32 (2 ^ (ai + 1) - 1)).toNat < 2 ^ (ai + 1)
    rw [full_toNat _ (by omega)]; have := Nat.two_pow_pos (ai + 1); omega
  · show (BitVec.ofNat 32 (2 ^ (ai + 1) - 1)).toNat < 2 ^ (l + 1)
    rw [full_toNat _ (by omega)]
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show ai + 1 ≤ l + 1 by omega)
    have := Nat.two_pow_pos (ai + 1); omega
  · exact frM_lt ai l hl
  · intro i h1 h2
    simp only [gMp] at h1 h2
    show (frM ai l).getLsbD i = true
    rw [frM_getLsbD _ _ _ hl ha]; simp; omega
  · intro _ h g2 hg2 h3 h4
    rcases mem_mp hg2 with hg2 | rfl
    · exact (N.noBump hg2 h3 h4).elim
    · rfl
  · intro j hj
    have hj' : j ≤ l := by simp [gMp] at hj; omega
    show Q812Rq.SC _ _ j _ _
    have e : (gMp st.nextGroupId mA base sc l ai mp).slots[j] = SlotStatus.free none := by simp [gMp]
    rw [e]
    unfold Q812Rq.SC
    show ((BitVec.ofNat 32 (2 ^ (ai + 1) - 1) ||| frM ai l).getLsbD j || decide (ai < j)) = true
    rw [BitVec.getLsbD_or, full_getLsbD _ _ (by omega)]
    by_cases h1 : j ≤ ai
    · simp [h1]; omega
    · simp [h1]; omega

theorem ids_mp :
    (mpS st mA base sc l ai mp).groups.map GroupDesc.groupId =
      st.groups.map GroupDesc.groupId ++ [st.nextGroupId] := by
  simp [mpS, gMp]

theorem metas_mp :
    (mpS st mA base sc l ai mp).groups.map GroupDesc.metaAddr =
      st.groups.map GroupDesc.metaAddr ++ [mA] := by
  simp [mpS, gMp]

/-- `find?` by an old id. -/
theorem find_mp (N : MPL st mA base sc l ai mp) (i : Nat) (hi : i ≠ st.nextGroupId) :
    Q812Rq.fmeta (mpS st mA base sc l ai mp) i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups ++ [gMp st.nextGroupId mA base sc l ai mp]).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_append]
  cases h : st.groups.find? (fun x => x.groupId == i) with
  | none =>
    have hc : [gMp st.nextGroupId mA base sc l ai mp].find? (fun x => x.groupId == i) = none := by
      rw [List.find?_eq_none]; intro y hy; rw [List.mem_singleton] at hy; subst hy
      simp only [gMp, beq_iff_eq]; exact Ne.symm hi
    simp [hc]
  | some x => simp

/-- `find?` by the new id. -/
theorem find_mp_new (N : MPL st mA base sc l ai mp) :
    Q812Rq.fmeta (mpS st mA base sc l ai mp) st.nextGroupId = mA := by
  unfold Q812Rq.fmeta
  show (match (st.groups ++ [gMp st.nextGroupId mA base sc l ai mp]).find?
      (fun x => x.groupId == st.nextGroupId) with
      | some x => x.metaAddr
      | none => 0#64) = _
  have h0 : st.groups.find? (fun x => x.groupId == st.nextGroupId) = none := by
    rw [List.find?_eq_none]
    intro y hy
    simp [N.ne_next hy]
  rw [List.find?_append, h0]
  simp [gMp]

set_option maxHeartbeats 1600000 in
theorem stateInv_mp (N : MPL st mA base sc l ai mp) :
    StateInv (mpS st mA base sc l ai mp) := by
  have hsi := N.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  have hsc48 := N.hsc
  have hidn := ids_mp (st := st) (mA := mA) (base := base) (sc := sc) (l := l) (ai := ai) (mp := mp)
  have hman := metas_mp (st := st) (mA := mA) (base := base) (sc := sc) (l := l) (ai := ai) (mp := mp)
  have hlen : (mpS st mA base sc l ai mp).activeRings.length = 48 := by
    show (st.activeRings.set sc [st.nextGroupId]).length = 48
    rw [List.length_set]; exact c6
  have hR : ∀ k (hk : k < (mpS st mA base sc l ai mp).activeRings.length),
      (mpS st mA base sc l ai mp).activeRings[k]'hk =
        if k = sc then [st.nextGroupId] else st.activeRings[k]'(by rw [hlen] at hk; omega) := by
    intro k hk
    exact getElem_set_if st.activeRings sc _ k hk
  have hold : ∀ k (hk : k < st.activeRings.length), ∀ i ∈ st.activeRings[k]'hk, i ≠ st.nextGroupId := by
    intro k hk i hi
    obtain ⟨_, d2, _, _⟩ := c26 k hk
    obtain ⟨x, hx, h1, _⟩ := d2 i hi
    rw [← h1]; exact N.ne_next hx
  refine ⟨c1, c2, c3, c4, c5, hlen, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have h1 : st.initDone = 0 := h0; rw [N.init] at h1; cases h1
  · rw [hidn, List.nodup_append]
    refine ⟨c21, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact N.ne_next hx
  · rw [hman, List.nodup_append]
    refine ⟨c22, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    intro e; subst e; exact N.hcmg ha
  · intro m hm hmem
    rw [hman, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact c23 m hm h
    · exact N.hcmf (h ▸ hm)
  · intro y hy
    rcases mem_mp hy with hx | rfl
    · exact gwf_mp N hx
    · exact gwf_mpG N
  · intro y hy pid pidx hps
    rcases mem_mp hy with hx | rfl
    · obtain ⟨pg, hpg, hpid, hpi, preq', poff, hpsl⟩ := c25 y hx pid pidx hps
      exact ⟨pg, mp_mem hpg, hpid, hpi, preq', poff, hpsl⟩
    · simp [gMp] at hps
  · intro k hk
    have hk48 : k < 48 := by rw [hlen] at hk; exact hk
    have hk' : k < st.activeRings.length := by omega
    have e := hR k hk
    dsimp only
    by_cases hks : k = sc
    · subst hks
      rw [if_pos rfl] at e
      generalize hr : (mpS st mA base k l ai mp).activeRings[k]'hk = ring at e ⊢
      subst e
      refine ⟨List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun i hi => ?_, fun i hi => ?_, fun i hi y hy hyi => ?_⟩
      · rw [List.mem_singleton] at hi; subst hi
        exact ⟨_, gMp_mem, rfl, rfl⟩
      · simp at hi
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp only [List.getElem_cons_zero] at hyi
        rcases mem_mp hy with hx | rfl
        · exact absurd hyi (N.ne_next hx)
        · show mA = ringPrev ([st.nextGroupId].map (Q812Rq.fmeta (mpS st mA base k l ai mp))) 0 ∧
            mA = ringNext ([st.nextGroupId].map (Q812Rq.fmeta (mpS st mA base k l ai mp))) 0
          simp only [List.map_cons, List.map_nil, find_mp_new N]
          simp [ringPrev, ringNext]
    · rw [if_neg hks] at e
      generalize hr : (mpS st mA base sc l ai mp).activeRings[k]'hk = ring at e ⊢
      subst e
      obtain ⟨d1, d2, d3, d4⟩ := c26 k hk'
      have ho := hold k hk'
      refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
      · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
        exact ⟨_, mp_mem hx, h1, h2⟩
      · rcases mem_mp hy with hx | rfl
        · exact d3 i hi y hx hyi
        · exact absurd hyi.symm (ho i (List.mem_of_mem_drop hi))
      · rcases mem_mp hy with hx | rfl
        · have := d4 i hi y hx hyi
          have hl : ((st.activeRings[k]'hk').map (Q812Rq.fmeta (mpS st mA base sc l ai mp))) =
              ((st.activeRings[k]'hk').map (Q812Rq.fmeta st)) :=
            List.map_congr_left (fun i hi => find_mp N i (ho i hi))
          show y.prevMeta =
              ringPrev ((st.activeRings[k]'hk').map (Q812Rq.fmeta (mpS st mA base sc l ai mp))) i ∧
            y.nextMeta =
              ringNext ((st.activeRings[k]'hk').map (Q812Rq.fmeta (mpS st mA base sc l ai mp))) i
          rw [hl]
          exact this
        · exact (ho _ (List.getElem_mem hi) hyi.symm).elim
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨?_, fun y hy h => ?_⟩
    · show ((st.groups ++ [gMp st.nextGroupId mA base sc l ai mp]).flatMap userAllocIds).Nodup
      rw [List.flatMap_append]
      have : [gMp st.nextGroupId mA base sc l ai mp].flatMap userAllocIds = [] := by
        simp [gMp, userAllocIds]
      rw [this, List.append_nil]; exact d1
    · rcases mem_mp hy with hx | rfl
      · have h' : y.sc ≥ 48 ∨ ∀ (hsc : y.sc < st.activeRings.length), y.groupId ∉ st.activeRings[y.sc]'hsc := by
          rcases h with h | h
          · exact Or.inl h
          · right; intro hs hm
            have hs' : y.sc < (mpS st mA base sc l ai mp).activeRings.length := by rw [hlen]; omega
            have := h hs'
            rw [hR y.sc hs'] at this
            split at this
            · rename_i he
              have hr := N.hring (by omega)
              have : y.groupId ∈ st.activeRings[sc]'(by omega) := by
                have e2 : st.activeRings[y.sc]'hs = st.activeRings[sc]'(by omega) := by simp [he]
                rw [← e2]; exact hm
              rw [hr] at this; cases this
            · exact this hm
        exact d2 y hx h'
      · exfalso
        rcases h with h | h
        · simp [gMp] at h; omega
        · have hs' : sc < (mpS st mA base sc l ai mp).activeRings.length := by rw [hlen]; omega
          have := h hs'
          have e : (mpS st mA base sc l ai mp).activeRings[sc]'hs' = [st.nextGroupId] := by
            rw [hR sc hs', if_pos rfl]
          change ¬ st.nextGroupId ∈ (mpS st mA base sc l ai mp).activeRings[sc]'hs' at this
          rw [e] at this
          exact this (List.mem_singleton_self _)
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> rcases mem_mp hy with hx | rfl
    · exact d2 y hx
    · intro h; exact N.hsc0 h
    · exact d3 y hx
    · intro _ h _; exact N.hone h
    · exact d4 y hx
    · intro _; exact N.hstr

end

end Q812AS.MP
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC56
/-!
# q812 `alloc_slot` for `ml2_allocSlotOk_v3`: the mapped insertion with a trimmed group (`StateInvTrim`)

A copy of `AllocSlot_IC54` (namespace `Q812AS.MPT`) in which `MPL.hscs` is weakened to
"the class stride fits, or the new group is trimmed" (`lastIdx = 0`, own mapping, mapping minus the
16-byte header below the class stride), and the conclusions are `GroupWfTrim` / `StateInvTrim`
(bundle `Def_ChachaPolyCt_StateInvTrim`). It shows the published `ml2_allocSlotOk_v3` post's pure
invariant holds on musl's trimmed single-slot path (e.g. class 34, req 12000: `ex34_hscs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.MPT

open Q812AS (full_getLsbD full_toNat getElem_set_if)

theorem frM_getLsbD (ai l i : Nat) (hl : l < 32) (ha : ai ≤ l) :
    (frM ai l).getLsbD i = decide (ai < i ∧ i ≤ l ∧ i < 32) := by
  unfold frM
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, full_getLsbD _ _ hl, full_getLsbD _ _ (by omega)]
  by_cases h1 : i < 32 <;> by_cases h2 : ai < i <;> by_cases h3 : i ≤ l <;> simp [h1, h2, h3] <;> omega

theorem frM_lt (ai l : Nat) (hl : l < 32) : (frM ai l).toNat < 2 ^ (l + 1) := by
  unfold frM
  rw [BitVec.toNat_and, full_toNat _ hl]
  have := Nat.two_pow_pos (l + 1)
  exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)

section
variable {st : MallocngState} {mA base : BitVec 64} {sc l ai mp : Nat}

theorem mem_mp {y : GroupDesc} (hy : y ∈ (mpS st mA base sc l ai mp).groups) :
    y ∈ st.groups ∨ y = gMp st.nextGroupId mA base sc l ai mp := by
  unfold mpS at hy; simpa using hy

theorem mp_mem {y : GroupDesc} (hy : y ∈ st.groups) : y ∈ (mpS st mA base sc l ai mp).groups := by
  unfold mpS; simp [hy]

theorem gMp_mem : gMp st.nextGroupId mA base sc l ai mp ∈ (mpS st mA base sc l ai mp).groups := by
  unfold mpS; simp

theorem MPL.lt_next (N : MPL st mA base sc l ai mp) {x : GroupDesc} (hx : x ∈ st.groups) :
    x.groupId < st.nextGroupId := (si_wf N.hsi x hx).1

theorem MPL.ne_next (N : MPL st mA base sc l ai mp) {x : GroupDesc} (hx : x ∈ st.groups) :
    x.groupId ≠ st.nextGroupId := Nat.ne_of_lt (N.lt_next hx)

/-- With ring `sc` empty, no group of class `sc` is partially activated. -/
theorem MPL.noBump (N : MPL st mA base sc l ai mp) {x : GroupDesc} (hx : x ∈ st.groups)
    (h1 : x.sc = sc) (h2 : x.activeIdx < x.lastIdx) : False := by
  have hsi := N.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w22, _⟩ := si_wf N.hsi x hx
  have hb := w22 x.lastIdx h2 (Nat.le_refl _)
  have hoff : x.sc ≥ 48 ∨ ∀ (hs : x.sc < st.activeRings.length), x.groupId ∉ st.activeRings[x.sc]'hs := by
    right; intro hs hm
    have e : st.activeRings[x.sc]'hs = st.activeRings[sc]'(by rw [← h1]; exact hs) := by simp [h1]
    rw [e, N.hring] at hm; cases hm
  obtain ⟨_, _, e3⟩ := c27.2 x hx hoff
  have := (e3 (by rw [h1]; exact N.hsc)).2
  rw [this] at hb; simp at hb

theorem sc_mp {x : GroupDesc} {j : Nat} {b : Bool} {sl : SlotStatus} (h : Q812Rq.SC st x j b sl) :
    Q812Rq.SC (mpS st mA base sc l ai mp) x j b sl := by
  unfold Q812Rq.SC at h ⊢
  split at h
  · exact h
  · exact h
  · obtain ⟨a1, a2, a3, a4, cg, hcg, rest⟩ := h
    exact ⟨a1, a2, a3, a4, cg, mp_mem hcg, rest⟩

theorem gwf_mp (N : MPL st mA base sc l ai mp) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWfTrim (mpS st mA base sc l ai mp) x := by
  have hwf := si_wf N.hsi x hx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24⟩ := hwf
  refine ⟨by show x.groupId < st.nextGroupId + 1; omega, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    c13, fun a b => Or.inl (c14 a b), c15, c16, c17, c18, c19, c20, c21, c22, ?_, ?_⟩
  · intro h1 h2 g2 hg2 h3 h4
    rcases mem_mp hg2 with hg2 | rfl
    · exact c23 h1 h2 g2 hg2 h3 h4
    · exact (N.noBump hx h3.symm h2).elim
  · intro j hj
    show Q812Rq.SC _ _ j _ _
    exact sc_mp (Q812Rq.sc_of (si_wf N.hsi x hx) j hj)

theorem gwf_mpG (N : MPL st mA base sc l ai mp) :
    GroupWfTrim (mpS st mA base sc l ai mp) (gMp st.nextGroupId mA base sc l ai mp) := by
  have hl := N.hlast
  have ha := N.hai
  have hb := N.b16; have hb2 := N.bal; have hb3 := N.b48; have hm := N.hmp
  refine ⟨?_, N.hcm0, N.hcmc, ?_, ?_, hl, ha, rfl, Or.inl N.hsc, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simp [gMp], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show st.nextGroupId < st.nextGroupId + 1; omega
  · intro h; have hb' := hb; simp only [gMp] at h; rw [h] at hb'; simp at hb'
  · show base.toNat % 16 = 0; omega
  · intro h; have := N.hsc; simp only [gMp, MMAP_SC] at h; omega
  · constructor
    · intro _; exact hm
    · intro _; rfl
  · intro _
    refine ⟨rfl, ?_, hb2, N.hfit, ?_⟩
    · show PURE_MMAP_MIN_ADDR ≤ base.toNat; unfold PURE_MMAP_MIN_ADDR; omega
    · show base.toNat + mp * 4096 ≤ PURE_USER_VA_LIMIT; unfold PURE_USER_VA_LIMIT; omega
  · intro h; simp only [gMp] at h; omega
  · intro _ _
    rcases N.hscs with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact N.hsmall
  · have := N.hsc
    exact ⟨fun _ => by simp only [gMp]; omega, by simp only [gMp]; omega⟩
  · show BitVec.ofNat 32 (2 ^ (ai + 1) - 1) &&& frM ai l = 0#32
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, full_getLsbD _ _ (by omega), frM_getLsbD _ _ _ hl ha]
    by_cases h1 : j ≤ ai <;> simp [h1] <;> omega
  · show (BitVec.ofNat 32 (2 ^ (ai + 1) - 1)).toNat < 2 ^ (ai + 1)
    rw [full_toNat _ (by omega)]; have := Nat.two_pow_pos (ai + 1); omega
  · show (BitVec.ofNat 32 (2 ^ (ai + 1) - 1)).toNat < 2 ^ (l + 1)
    rw [full_toNat _ (by omega)]
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show ai + 1 ≤ l + 1 by omega)
    have := Nat.two_pow_pos (ai + 1); omega
  · exact frM_lt ai l hl
  · intro i h1 h2
    simp only [gMp] at h1 h2
    show (frM ai l).getLsbD i = true
    rw [frM_getLsbD _ _ _ hl ha]; simp; omega
  · intro _ h g2 hg2 h3 h4
    rcases mem_mp hg2 with hg2 | rfl
    · exact (N.noBump hg2 h3 h4).elim
    · rfl
  · intro j hj
    have hj' : j ≤ l := by simp [gMp] at hj; omega
    show Q812Rq.SC _ _ j _ _
    have e : (gMp st.nextGroupId mA base sc l ai mp).slots[j] = SlotStatus.free none := by simp [gMp]
    rw [e]
    unfold Q812Rq.SC
    show ((BitVec.ofNat 32 (2 ^ (ai + 1) - 1) ||| frM ai l).getLsbD j || decide (ai < j)) = true
    rw [BitVec.getLsbD_or, full_getLsbD _ _ (by omega)]
    by_cases h1 : j ≤ ai
    · simp [h1]; omega
    · simp [h1]; omega

theorem ids_mp :
    (mpS st mA base sc l ai mp).groups.map GroupDesc.groupId =
      st.groups.map GroupDesc.groupId ++ [st.nextGroupId] := by
  simp [mpS, gMp]

theorem metas_mp :
    (mpS st mA base sc l ai mp).groups.map GroupDesc.metaAddr =
      st.groups.map GroupDesc.metaAddr ++ [mA] := by
  simp [mpS, gMp]

/-- `find?` by an old id. -/
theorem find_mp (N : MPL st mA base sc l ai mp) (i : Nat) (hi : i ≠ st.nextGroupId) :
    Q812Rq.fmeta (mpS st mA base sc l ai mp) i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups ++ [gMp st.nextGroupId mA base sc l ai mp]).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_append]
  cases h : st.groups.find? (fun x => x.groupId == i) with
  | none =>
    have hc : [gMp st.nextGroupId mA base sc l ai mp].find? (fun x => x.groupId == i) = none := by
      rw [List.find?_eq_none]; intro y hy; rw [List.mem_singleton] at hy; subst hy
      simp only [gMp, beq_iff_eq]; exact Ne.symm hi
    simp [hc]
  | some x => simp

/-- `find?` by the new id. -/
theorem find_mp_new (N : MPL st mA base sc l ai mp) :
    Q812Rq.fmeta (mpS st mA base sc l ai mp) st.nextGroupId = mA := by
  unfold Q812Rq.fmeta
  show (match (st.groups ++ [gMp st.nextGroupId mA base sc l ai mp]).find?
      (fun x => x.groupId == st.nextGroupId) with
      | some x => x.metaAddr
      | none => 0#64) = _
  have h0 : st.groups.find? (fun x => x.groupId == st.nextGroupId) = none := by
    rw [List.find?_eq_none]
    intro y hy
    simp [N.ne_next hy]
  rw [List.find?_append, h0]
  simp [gMp]

set_option maxHeartbeats 1600000 in
theorem stateInv_mp (N : MPL st mA base sc l ai mp) :
    StateInvTrim (mpS st mA base sc l ai mp) := by
  have hsi := N.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  have hsc48 := N.hsc
  have hidn := ids_mp (st := st) (mA := mA) (base := base) (sc := sc) (l := l) (ai := ai) (mp := mp)
  have hman := metas_mp (st := st) (mA := mA) (base := base) (sc := sc) (l := l) (ai := ai) (mp := mp)
  have hlen : (mpS st mA base sc l ai mp).activeRings.length = 48 := by
    show (st.activeRings.set sc [st.nextGroupId]).length = 48
    rw [List.length_set]; exact c6
  have hR : ∀ k (hk : k < (mpS st mA base sc l ai mp).activeRings.length),
      (mpS st mA base sc l ai mp).activeRings[k]'hk =
        if k = sc then [st.nextGroupId] else st.activeRings[k]'(by rw [hlen] at hk; omega) := by
    intro k hk
    exact getElem_set_if st.activeRings sc _ k hk
  have hold : ∀ k (hk : k < st.activeRings.length), ∀ i ∈ st.activeRings[k]'hk, i ≠ st.nextGroupId := by
    intro k hk i hi
    obtain ⟨_, d2, _, _⟩ := c26 k hk
    obtain ⟨x, hx, h1, _⟩ := d2 i hi
    rw [← h1]; exact N.ne_next hx
  refine ⟨c1, c2, c3, c4, c5, hlen, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have h1 : st.initDone = 0 := h0; rw [N.init] at h1; cases h1
  · rw [hidn, List.nodup_append]
    refine ⟨c21, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact N.ne_next hx
  · rw [hman, List.nodup_append]
    refine ⟨c22, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    intro e; subst e; exact N.hcmg ha
  · intro m hm hmem
    rw [hman, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact c23 m hm h
    · exact N.hcmf (h ▸ hm)
  · intro y hy
    rcases mem_mp hy with hx | rfl
    · exact gwf_mp N hx
    · exact gwf_mpG N
  · intro y hy pid pidx hps
    rcases mem_mp hy with hx | rfl
    · obtain ⟨pg, hpg, hpid, hpi, preq', poff, hpsl⟩ := c25 y hx pid pidx hps
      exact ⟨pg, mp_mem hpg, hpid, hpi, preq', poff, hpsl⟩
    · simp [gMp] at hps
  · intro k hk
    have hk48 : k < 48 := by rw [hlen] at hk; exact hk
    have hk' : k < st.activeRings.length := by omega
    have e := hR k hk
    dsimp only
    by_cases hks : k = sc
    · subst hks
      rw [if_pos rfl] at e
      generalize hr : (mpS st mA base k l ai mp).activeRings[k]'hk = ring at e ⊢
      subst e
      refine ⟨List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun i hi => ?_, fun i hi => ?_, fun i hi y hy hyi => ?_⟩
      · rw [List.mem_singleton] at hi; subst hi
        exact ⟨_, gMp_mem, rfl, rfl⟩
      · simp at hi
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp only [List.getElem_cons_zero] at hyi
        rcases mem_mp hy with hx | rfl
        · exact absurd hyi (N.ne_next hx)
        · show mA = ringPrev ([st.nextGroupId].map (Q812Rq.fmeta (mpS st mA base k l ai mp))) 0 ∧
            mA = ringNext ([st.nextGroupId].map (Q812Rq.fmeta (mpS st mA base k l ai mp))) 0
          simp only [List.map_cons, List.map_nil, find_mp_new N]
          simp [ringPrev, ringNext]
    · rw [if_neg hks] at e
      generalize hr : (mpS st mA base sc l ai mp).activeRings[k]'hk = ring at e ⊢
      subst e
      obtain ⟨d1, d2, d3, d4⟩ := c26 k hk'
      have ho := hold k hk'
      refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
      · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
        exact ⟨_, mp_mem hx, h1, h2⟩
      · rcases mem_mp hy with hx | rfl
        · exact d3 i hi y hx hyi
        · exact absurd hyi.symm (ho i (List.mem_of_mem_drop hi))
      · rcases mem_mp hy with hx | rfl
        · have := d4 i hi y hx hyi
          have hl : ((st.activeRings[k]'hk').map (Q812Rq.fmeta (mpS st mA base sc l ai mp))) =
              ((st.activeRings[k]'hk').map (Q812Rq.fmeta st)) :=
            List.map_congr_left (fun i hi => find_mp N i (ho i hi))
          show y.prevMeta =
              ringPrev ((st.activeRings[k]'hk').map (Q812Rq.fmeta (mpS st mA base sc l ai mp))) i ∧
            y.nextMeta =
              ringNext ((st.activeRings[k]'hk').map (Q812Rq.fmeta (mpS st mA base sc l ai mp))) i
          rw [hl]
          exact this
        · exact (ho _ (List.getElem_mem hi) hyi.symm).elim
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨?_, fun y hy h => ?_⟩
    · show ((st.groups ++ [gMp st.nextGroupId mA base sc l ai mp]).flatMap userAllocIds).Nodup
      rw [List.flatMap_append]
      have : [gMp st.nextGroupId mA base sc l ai mp].flatMap userAllocIds = [] := by
        simp [gMp, userAllocIds]
      rw [this, List.append_nil]; exact d1
    · rcases mem_mp hy with hx | rfl
      · have h' : y.sc ≥ 48 ∨ ∀ (hsc : y.sc < st.activeRings.length), y.groupId ∉ st.activeRings[y.sc]'hsc := by
          rcases h with h | h
          · exact Or.inl h
          · right; intro hs hm
            have hs' : y.sc < (mpS st mA base sc l ai mp).activeRings.length := by rw [hlen]; omega
            have := h hs'
            rw [hR y.sc hs'] at this
            split at this
            · rename_i he
              have hr := N.hring (by omega)
              have : y.groupId ∈ st.activeRings[sc]'(by omega) := by
                have e2 : st.activeRings[y.sc]'hs = st.activeRings[sc]'(by omega) := by simp [he]
                rw [← e2]; exact hm
              rw [hr] at this; cases this
            · exact this hm
        exact d2 y hx h'
      · exfalso
        rcases h with h | h
        · simp [gMp] at h; omega
        · have hs' : sc < (mpS st mA base sc l ai mp).activeRings.length := by rw [hlen]; omega
          have := h hs'
          have e : (mpS st mA base sc l ai mp).activeRings[sc]'hs' = [st.nextGroupId] := by
            rw [hR sc hs', if_pos rfl]
          change ¬ st.nextGroupId ∈ (mpS st mA base sc l ai mp).activeRings[sc]'hs' at this
          rw [e] at this
          exact this (List.mem_singleton_self _)
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> rcases mem_mp hy with hx | rfl
    · exact d2 y hx
    · intro h; exact N.hsc0 h
    · exact d3 y hx
    · intro _ h _; exact N.hone h
    · exact d4 y hx
    · intro _; exact N.hstr

end

end Q812AS.MPT
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF1
/-!
# q851 `alloc_slot` (prover TD): the mapped group's final pure state

The residual `VM.VX.GrpMFin4` (IC53) asks, for the mapped group's final memory `mGF ..`, an output
`w'` with `SIT`, `AvailNotLazy`, `MBody`, `MGrow`, `ClaimOk`, `Ext`, `RegNew`. This file fixes it:
- `mfC`: alloc_meta's output state `w.st` with the counters `alloc_group` updates: the bounce
  byte (`bMem`), `seq` stepped (or reset to 1 with `unmap_seq` zeroed on the wrap), `mmap_counter + 1`,
  `usage_by_class[sc] + cnt`;
- `mfSt`: `mfC` with the new group inserted by `MPT.mpS` (meta `mA`, base `x`, `lastIdx = c - 1`,
  active index `aiN`, `len / 4096` pages); `mfW`: the output (group position `w.st.groups.length`,
  slot `0`);
- `MArith`: the arithmetic of the new group (prover TE's `Q812AS.MA`), a hypothesis here;
- `FinCtx`: `GrpMFin4`'s hypotheses bundled.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.mfc (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) : MFc p s U X len cn u mq := by
  rcases C.hq with ⟨-, rfl, F⟩ | ⟨-, rfl, F⟩
  · exact ⟨F.x0e, F.hW, F.hph, F.hpo, F.hA, F.dMC, F.hrA, F.hcn, F.hu, F.hpv, F.hnx, F.hac⟩
  · exact ⟨F.x0e, F.hW, F.hph, F.hpo, F.hA, F.dMC, F.hrA, F.hcn, F.hu, F.hpv, F.hnx, F.hac⟩

theorem FinCtx.sc (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) : SC env p s := C.H.1

theorem FinCtx.sc48 (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) : p.sc < 48 := C.H.1.sc48

/-- The `__malloc_alloc_meta` call's result, unpacked. -/
theorem FinCtx.am (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    ∃ (HW : BitVec 64 → Prop) (M0 : Bool → Memory) (T0 : Bool → State),
      GSK env p s X HW M0 ∧
      (∀ b, ∃ v, SV (s b) (T0 b) 0x100bb2c#64 (aB (s false).sp) (M0 b) v none (s b).os ∧
        GRM (s b) (aB (s false).sp) p.sc p.req v) ∧
      V4.PM env p s X T0 w U :=
  by obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := C.H; exact ⟨HW, M0, T0, G, hT0, P⟩

/-- alloc_meta's post at `U b`. -/
theorem FinCtx.ap (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) :
    ∃ T0 : Bool → State, Q812AM3.APost env (pA p (s false) X) w (T0 b) (U b) := by
  obtain ⟨-, -, T0, -, -, P⟩ := C.am
  exact ⟨T0, (P.post b).2.2⟩

theorem FinCtx.si (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) : StateInv w.st := by
  obtain ⟨T0, A⟩ := C.ap false; exact A.2.1

theorem FinCtx.ams (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) : AllocMetaSame X w.st := by
  obtain ⟨T0, A⟩ := C.ap false; exact A.2.2.2.2.2.2.1

theorem FinCtx.mbU (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) :
    MBody env p.L w.st w.rs (p.fl ++ [(U false).regs.read 0]) (U b) := by
  obtain ⟨T0, A⟩ := C.ap b
  have h := A.2.2.2.1
  rwa [show (U b).regs.read 0 = (U false).regs.read 0 from C.mfc.x0e b] at h

theorem FinCtx.anlU (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) :
    AvailNotLazy (U b) w.st := by
  obtain ⟨T0, A⟩ := C.ap b; exact A.2.2.1

theorem FinCtx.init (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) : w.st.initDone = 1 := by
  obtain ⟨T0, A⟩ := C.ap false; exact A.2.2.2.2.1.2.2.2.2.2.2.1

theorem FinCtx.flight (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    FlightOk w.st (p.fl ++ [(U false).regs.read 0]) := (C.mbU false).2.2.2.2.2.2.2.2.2.2.1

/-- Ring `sc` is empty in alloc_meta's output. -/
theorem FinCtx.ring (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    w.st.activeRings.getD p.sc [] = [] := by
  obtain ⟨HW, M0, T0, G, -, -⟩ := C.am
  rw [C.ams.2.1]; exact G.emp

/-- The other rings are `p.st`'s. -/
theorem FinCtx.keep (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) {c' : Nat} (h : c' ≠ p.sc) :
    w.st.activeRings.getD c' [] = p.st.activeRings.getD c' [] := by
  obtain ⟨HW, M0, T0, G, -, -⟩ := C.am
  rw [C.ams.2.1]; exact G.keep c' h

theorem FinCtx.gx (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    ∃ f ar, Q812NF.GM f ∧ X = Q812NF.stM p.st f ar := by
  obtain ⟨HW, M0, T0, G, -, -⟩ := C.am
  exact G.toGS.gm

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF2
/-!
# q851 `alloc_slot` (prover TD): the insertion's hypotheses `MPL` and `SIT`

- `stateInv_mfC`: the counters do not touch `StateInv` (only list lengths);
- `FinCtx.meta`: the new `meta` `mA` is a carved, in-flight slot (neither free nor a group's);
- `FinCtx.xgeo`: the placement `x` (page aligned, `[2^16, 2^48)`);
- **`FinCtx.mpl`**: `MPT.MPL (mfC w.st sc c) mA x sc (c-1) ai mp` from `MArith`;
- **`FinCtx.sit`**: `SIT p (mfSt ..)` (`MP.stateInv_mp` when the class stride fits, else
  `MPT.stateInv_mp` and `27 ≤ sc`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

theorem stateInv_mfC {st : MallocngState} (h : StateInv st) (sc c : Nat) : StateInv (mfC st sc c) := by
  obtain ⟨c1, c2, c3, c4, c5, rest⟩ := h
  refine ⟨c1, c2, ?_, ?_, ?_, rest⟩
  · show (st.usageByClass.set sc _).length = 48
    rw [List.length_set]; exact c3
  · show (useqN st).length = 32
    unfold useqN; split
    · simp
    · exact c4
  · show (bncN st sc).length = 32
    unfold bncN; split
    · rw [List.length_set]; exact c5
    · exact c5

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

/-- The new `meta`. -/
theorem FinCtx.meta (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    (U false).regs.read 0 ≠ 0#64 ∧
    (∃ ma ∈ w.st.metaAreas, ∃ k < ma.carvedSlots,
      (U false).regs.read 0 = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
    (U false).regs.read 0 ∉ w.st.freeMetaRing ∧
    (U false).regs.read 0 ∉ w.st.groups.map GroupDesc.metaAddr := by
  obtain ⟨h1, h2, h3⟩ := C.flight.2 ((U false).regs.read 0) (by simp)
  refine ⟨?_, h1, h2, h3⟩
  obtain ⟨ma, hma, j, hj, e0, hb0, hb48⟩ := Q812AS.VM.x0_geom C.H
  intro h
  have := congrArg BitVec.toNat (e0.symm.trans h)
  rw [Q812Fr2.toNat_add_ofNat _ _ (by omega)] at this
  simp at this

/-- The placement. -/
theorem FinCtx.xgeo (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) :
    65536 ≤ x.toNat ∧ x.toNat % 4096 = 0 ∧ x.toNat + len.toNat / 4096 * 4096 ≤ 2 ^ 48 ∧
      pageAlignUp len.toNat = len.toNat := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := (C.hY false).1
  have hp : pageAlignUp len.toNat = len.toNat := Q812AS.VM.pau_id (by rw [A.hlen]; omega)
  unfold PAGE_SIZE at v2 v4
  unfold USER_VA_LIMIT at v5
  unfold MMAP_MIN_ADDR at v3
  rw [hp] at v5
  refine ⟨v3, v4, ?_, hp⟩
  rw [← A.hlen]; exact v5

/-- The insertion's hypotheses. -/
theorem FinCtx.mpl (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) :
    MPT.MPL (mfC w.st p.sc c) ((U false).regs.read 0) x p.sc (c - 1) (aiN p.sc c) (len.toNat / 4096) := by
  obtain ⟨m0, mc, mf, mg⟩ := C.meta
  obtain ⟨x1, x2, x3, -⟩ := C.xgeo A
  have hsc := C.sc48
  refine ⟨stateInv_mfC C.si p.sc c, C.init, hsc, fun h => ?_, m0, mc, mf, mg, by have := A.c32; omega,
    A.hai, A.hmp, x1, x2, x3, A.hfit, A.hscs, A.hsmall, A.hsc0, A.hone, A.hstr⟩
  have := C.ring
  show w.st.activeRings[p.sc]'h = []
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p.sc < w.st.activeRings.length from h)] at this
  exact this

theorem mpS_eq (st : MallocngState) (mA base : BitVec 64) (sc l ai mp : Nat) :
    MP.mpS st mA base sc l ai mp = MPT.mpS st mA base sc l ai mp := rfl

/-- The state conjunct `SIT`. -/
theorem FinCtx.sit (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) :
    SIT p (mfSt w.st ((U false).regs.read 0) x p.sc c len) := by
  have N := C.mpl A
  by_cases hf : sizeClassStride p.sc ≤ groupStride p.sc (c - 1) (len.toNat / 4096)
  · left
    have N' : MP.MPL (mfC w.st p.sc c) ((U false).regs.read 0) x p.sc (c - 1) (aiN p.sc c)
        (len.toNat / 4096) :=
      ⟨N.hsi, N.init, N.hsc, N.hring, N.hcm0, N.hcmc, N.hcmf, N.hcmg, N.hlast, N.hai, N.hmp, N.b16,
        N.bal, N.b48, N.hfit, hf, N.hsmall, N.hsc0, N.hone, N.hstr⟩
    have := MP.stateInv_mp N'
    rw [mpS_eq] at this
    exact this
  · right
    exact ⟨A.h27 hf, MPT.stateInv_mp N⟩

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF3
/-!
# q851 `alloc_slot` (prover TD): the new mapping, `Ext` and `RegNew`

- `FinCtx.mqi`, `FinCtx.mql`: the memory `mq` before `mmap` against alloc_meta's return;
- `FinCtx.unU`: the new mapping `[x, x + len)` is unmapped at alloc_meta's return; `FinCtx.nimg`: off
  the image; **`FinCtx.unS`**: unmapped at `alloc_slot`'s entry, or a region there;
- `FinCtx.reg`: a region byte of the output is alloc_meta's output's, or in the new mapping;
- **`FinCtx.ext`** (`Ext p w'`), **`FinCtx.regNew`** (`RegNew p w' (s b)`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.ctxU (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) :
    CtxRep (U b).mem w.st := (C.mbU b).1.1

theorem FinCtx.mqi (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) : MQI U mq := by
  rcases C.hq with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact mqi_sq U X C.sc48 C.ctxU
  · exact mqi_sqW U X C.sc48 C.ctxU

theorem FinCtx.mql (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) : MQL U mq := by
  rcases C.hq with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact mql_sq U X C.sc48
  · exact mql_sqW U X C.sc48

theorem FinCtx.unY (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    (ha : (a - x).toNat < pageAlignUp len.toNat) : (Y b).mem.perm a = none := by
  have := Q812AM3.canMap_none (C.hY b).1.2.2.2.2.2 ha
  rwa [show x + BitVec.ofNat 64 (a - x).toNat = a by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this

theorem FinCtx.unU (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    (ha : (a - x).toNat < pageAlignUp len.toNat) : (U b).mem.perm a = none := by
  rw [← (C.mqi b a).1, ← (C.W1 b).perm a]; exact C.unY b ha

/-- Image bytes keep their permissions up to alloc_meta's return. -/
theorem FinCtx.imgU (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    (ha : InImage a) : (U b).mem.perm a = (s b).mem.perm a := by
  obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := C.H
  obtain ⟨v0, hv0, -⟩ := hT0 b
  rw [((P.post b).1.2.1 a ha).1, hv0.mem]; exact (G.wr b).perm a

theorem FinCtx.nimg (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) {a : BitVec 64}
    (ha : (a - x).toNat < pageAlignUp len.toNat) : ¬ InImage a := by
  have hc := C.sc
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := (C.hY false).1
  unfold PAGE_SIZE at v2 v4
  unfold USER_VA_LIMIT at v5
  exact nimg_reg (hc.ld false) (hc.eok false) (fun a' h1 h2 => by
    rw [← C.imgU false h2]; exact C.unU false h1) v4 v2 v5 ha

/-- A byte of the new mapping was a region at entry or unmapped then. -/
theorem FinCtx.unS (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    (ha : (a - x).toNat < pageAlignUp len.toNat) :
    InMRegion p.st p.rs a ∨ (s b).mem.perm a = none := by
  have hni := C.nimg ha
  have hu := C.unU b ha
  have hc := C.sc
  obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := C.H
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.toGS.gm
  have hsp : (T0 b).sp.toNat ≤ (s b).sp.toNat := by rw [hv0.sp, hc.aBn, hc.sp b]; omega
  have eT : (T0 b).mem.perm a = (s b).mem.perm a := by rw [hv0.mem]; exact (G.wr b).perm a
  by_cases hm : MFp (pA p (s false) X).L (pA p (s false) X).st (pA p (s false) X).rs (pA p (s false) X).fl
      (pA p (s false) X).stackLo (T0 b) a
  · rcases hm with ⟨hr, -, -⟩ | hs | ⟨hn, -⟩ | hs | he
    · left; rw [show (pA p (s false) X).st = X from rfl, hX] at hr; exact hf.rt.reg hr
    · exact absurd (heapStatic_image hs) hni
    · right; rw [← eT]; exact hn
    · right
      have ho : env.others a := (hc.sec b).2.2 a ⟨hs.1, by have := hs.2; omega⟩
      rw [← eT, ← ((P.post b).2.2.1.2.2.1 a ho).1]; exact hu
    · exact absurd (Q812AS.errno_img he) hni
  · right
    rw [← eT, ← ((P.post b).2.2.1.2.1 a hm).1]; exact hu

theorem mem_mfSt {st : MallocngState} {mA x : BitVec 64} {sc c : Nat} {len : BitVec 64} {y : GroupDesc}
    (hy : y ∈ (mfSt st mA x sc c len).groups) :
    y ∈ st.groups ∨ y = MPT.gMp st.nextGroupId mA x sc (c - 1) (aiN sc c) (len.toNat / 4096) :=
  MPT.mem_mp hy

/-- A region byte of the output: alloc_meta's output's, or in the new group's mapping. -/
theorem reg_mfSt {st : MallocngState} {rs : List (BitVec 64 × Nat)} {mA x : BitVec 64} {sc c : Nat}
    {len : BitVec 64} {a : BitVec 64} (h : InMRegion (mfSt st mA x sc c len) rs a) :
    InMRegion st rs a ∨ InRange x (len.toNat / 4096 * 4096) a := by
  rcases h with ⟨y, hy, h0, hr⟩ | h | h | h
  · rcases mem_mfSt hy with hy | rfl
    · exact Or.inl (Or.inl ⟨y, hy, h0, hr⟩)
    · exact Or.inr hr
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

theorem FinCtx.inN (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len)
    {a : BitVec 64} : InRange x (len.toNat / 4096 * 4096) a ↔ (a - x).toNat < pageAlignUp len.toNat := by
  obtain ⟨x1, x2, x3, hp⟩ := C.xgeo A
  have hl := A.hlen
  rw [hp, sub_lt (by omega)]
  unfold InRange; constructor <;> intro h <;> omega

theorem FinCtx.regNew (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len)
    (b : Bool) : RegNew p (mfW p w ((U false).regs.read 0) x c len) (s b) := by
  intro a ha
  rcases reg_mfSt ha with h | h
  · exact Q812AS.VM.VX.amReg C.H b h
  · exact C.unS b ((C.inN A).1 h)

/-- No `meta_area` page is carved when `slotDepth sc` metas are ready. -/
theorem FinCtx.metaKept (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    metaShort p.st (slotDepth p.sc) = false → w.st.metaAreas.length = p.st.metaAreas.length := by
  intro hms
  obtain ⟨HW, M0, T0, G, hT0, P⟩ := C.am
  obtain ⟨f, ar, hf, hX⟩ := G.toGS.gm
  have hgm : X.metaAreas = p.st.metaAreas ∧ X.freeMetaRing = p.st.freeMetaRing ∧
      X.availMetaCount = p.st.availMetaCount := by
    subst hX; exact ⟨rfl, rfl, rfl⟩
  have A := (P.post false).2.2
  have e1 : 101 * X.metaAreas.length =
      X.groups.length + X.freeMetaRing.length + X.availMetaCount + p.fl.length :=
    (G.body false).2.2.2.2.2.2.2.2.2.1
  have n1 : X.metaAreas.length ≤ w.st.metaAreas.length := A.2.2.2.2.1.2.2.2.1
  have n3 : X.metaAreas.length < w.st.metaAreas.length →
      101 * X.metaAreas.length < w.st.groups.length + (p.fl ++ [(U false).regs.read 0]).length :=
    A.2.2.2.2.1.2.2.2.2.2.1
  have hg : w.st.groups = X.groups := A.2.2.2.2.2.2.1.1
  rw [hg] at n3
  simp only [List.length_append, List.length_singleton] at n3
  have hR : slotDepth p.sc ≤ p.st.freeMetaRing.length + p.st.availMetaCount := by
    have : metaShort p.st (slotDepth p.sc) =
        decide (p.st.freeMetaRing.length + p.st.availMetaCount < slotDepth p.sc) := rfl
    rw [this] at hms
    have := of_decide_eq_false hms
    omega
  have hd1 : 1 ≤ slotDepth p.sc := by unfold slotDepth; omega
  rw [hgm.2.1, hgm.2.2] at e1
  rw [← hgm.1]
  rcases Nat.lt_or_ge X.metaAreas.length w.st.metaAreas.length with h | h
  · have := n3 h; omega
  · exact (Nat.le_antisymm n1 h).symm

theorem FinCtx.ext (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    Ext p (mfW p w ((U false).regs.read 0) x c len) := by
  refine ⟨fun c' hc' => ?_, fun h => C.metaKept h, ?_⟩
  · show (w.st.activeRings.set p.sc [w.st.nextGroupId]).getD c' [] = _
    rw [getD_set_ne _ (by omega)]
    exact C.keep (by omega)
  · show p.st.groups.length ≤ (w.st.groups ++ _).length
    obtain ⟨f, ar, hf, hX⟩ := C.gx
    rw [List.length_append, C.ams.1, hX]
    simp [Q812NF.stM]

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF4
/-!
# q851 `alloc_slot` (prover TD): the final memory against alloc_meta's return

`FM .. b = mGF (M b) ..` is `U b`'s memory with `mq`'s `ctx` stores (`unmap_seq`, `bounces`, `seq`),
the wrapper's stack window, the fresh mapping `[x, x + len)` and `mGF`'s stores (`WG`).
- `FinCtx.winM`: the window is mapped at alloc_meta's return, so off the new mapping;
- `FinCtx.wgF`: `Wrote (WG ..) (M b) (FM b)`;
- **`FinCtx.pvO`**: off the new mapping, permissions and VM metadata are `U b`'s;
- **`FinCtx.rdO`**: a byte off the new mapping, the window, `WG` and `ctx`'s tail `[0x350, 0x398)` is
  `U b`'s;
- **`FinCtx.newF`**: a byte of the new mapping is read-write, anonymous, not lazily freed, and `0`
  unless in `WG`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.winM (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) {a : BitVec 64}
    (h : Win (aB (s false).sp) 0x40 a) : ¬ (a - x).toNat < pageAlignUp len.toNat := by
  intro hn
  have h1 := (C.mfc.hW false a h).1
  rw [(C.mqi false a).1, C.unU false hn] at h1
  cases h1

theorem FinCtx.len4096 (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) :
    4096 ≤ pageAlignUp len.toNat := by
  obtain ⟨-, -, -, hp⟩ := C.xgeo A
  rw [hp, A.hlen]; have := A.hmp; omega

theorem FinCtx.hx16 (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len)
    {i : Nat} (hi : i < pageAlignUp len.toNat) : (x + BitVec.ofNat 64 i - x).toNat < pageAlignUp len.toNat := by
  rw [addsub]; simp; omega

theorem FinCtx.wgF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    Q772.Wrote (WG ((U false).regs.read 0) x p.sc) (M b) (FM p U c len cn u M x b) := by
  have F := C.mfc
  have h4 := C.len4096 A
  have hxr : ∀ i, i < 16 → IsRw (M b) (x + BitVec.ofNat 64 i) := fun i hi => by
    have hd := C.hx16 A (i := i) (by omega)
    exact (C.W2 b).isRw (Q812CI.mz_new hd (C.unY b hd)).2.1
  exact wrote_mGF (fun i hi => trR (C.W1 b) (C.W2 b) (F.hrA b i hi)) hxr
    (fun i hi => trR (C.W1 b) (C.W2 b) ((F.hu b i (by simp [leBytes64]; omega)).1))
    (fun i hi => trR (C.W1 b) (C.W2 b) ((F.hac b i (by simp [leBytes64]; omega)).1))
    (fun i hi => trR (C.W1 b) (C.W2 b) ((F.hcn b i (by simp [leBytes32]; omega)).1))

theorem FinCtx.pvZ (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    (a : BitVec 64) :
    (FM p U c len cn u M x b).perm a = ((Y b).mem.mapZero x (pageAlignUp len.toNat)).perm a ∧
      (FM p U c len cn u M x b).vmMeta a = ((Y b).mem.mapZero x (pageAlignUp len.toNat)).vmMeta a :=
  ⟨((C.wgF A b).perm a).trans ((C.W2 b).perm a), ((C.wgF A b).vm a).trans ((C.W2 b).vm a)⟩

/-- Off the new mapping: `U b`'s permissions and VM metadata. -/
theorem FinCtx.pvO (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (hn : ¬ (a - x).toNat < pageAlignUp len.toNat) :
    (FM p U c len cn u M x b).perm a = (U b).mem.perm a ∧
      (FM p U c len cn u M x b).vmMeta a = (U b).mem.vmMeta a := by
  have z := Q812AM3.mapZ_out (m := (Y b).mem) hn
  obtain ⟨q1, q2⟩ := C.pvZ A b a
  refine ⟨?_, ?_⟩
  · rw [q1, z.1, (C.W1 b).perm a, (C.mqi b a).1]
  · rw [q2, z.2.1, (C.W1 b).vm a, (C.mqi b a).2.1]

/-- Off the new mapping, the window, `WG` and `ctx`'s tail: `U b`'s byte. -/
theorem FinCtx.rdO (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (hn : ¬ (a - x).toNat < pageAlignUp len.toNat) (hw : ¬ Win (aB (s false).sp) 0x40 a)
    (hg : ¬ WG ((U false).regs.read 0) x p.sc a)
    (hc : a.toNat < 16847384 + 0x350 ∨ 16847384 + 0x398 ≤ a.toNat) :
    (FM p U c len cn u M x b).read8 a = (U b).mem.read8 a := by
  have z := Q812AM3.mapZ_out (m := (Y b).mem) hn
  rw [(C.wgF A b).rd a hg, (C.W2 b).rd a hw, z.2.2, (C.W1 b).rd a hw]
  by_cases h1 : a.toNat < 16847384 + 0x350
  · exact C.mql b a h1
  · exact (C.mqi b a).2.2 (by omega)

/-- A byte of the new mapping. -/
theorem FinCtx.newF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (h : (a - x).toNat < pageAlignUp len.toNat) :
    IsRw (FM p U c len cn u M x b) a ∧ (FM p U c len cn u M x b).isAnon a = true ∧
      (FM p U c len cn u M x b).isLazyFree a = false ∧
      (¬ WG ((U false).regs.read 0) x p.sc a → (FM p U c len cn u M x b).read8 a = 0#8) := by
  obtain ⟨z1, z2, z3, z4⟩ := Q812CI.mz_new h (C.unY b h)
  obtain ⟨q1, q2⟩ := C.pvZ A b a
  have hw : ¬ Win (aB (s false).sp) 0x40 a := fun hw => C.winM hw h
  refine ⟨?_, ?_, ?_, fun hg => ?_⟩
  · unfold IsRw at *; rw [q1, Q812Fr2.metaReadable_eq q2]; exact z2
  · rw [Q812X3.isAnon_congr q2]; exact z3
  · rw [Q812X4.isLazyFree_congr q2]; exact z4
  · rw [(C.wgF A b).rd a hg, (C.W2 b).rd a hw]; exact z1

/-- A byte mapped at the end was mapped at alloc_meta's return or is in the new mapping. -/
theorem FinCtx.mapped (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (h : ((FM p U c len cn u M x b).perm a).isSome) :
    ((U b).mem.perm a).isSome ∨ (a - x).toNat < pageAlignUp len.toNat := by
  by_cases hn : (a - x).toNat < pageAlignUp len.toNat
  · exact Or.inr hn
  · left; rw [← (C.pvO A b hn).1]; exact h

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF5
/-!
# q851 `alloc_slot` (prover TD): `AvailNotLazy` and `MGrow` of the mapped group's output

- `reg_up`: alloc_meta's output's regions are the output's; `reg_new`: so is the new mapping;
- `mPhys_mfSt`: the output holds `len` more physical bytes;
- **`FinCtx.anl`**: `AvailNotLazy` (the uncarved `meta_area` pages are mapped at alloc_meta's
  return, so off the new mapping);
- **`FinCtx.mgrow`**: `MGrow p.st w'.st p.rs w.rs p.fl (s b) (T' b)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

theorem reg_up {st : MallocngState} {rs : List (BitVec 64 × Nat)} {mA x : BitVec 64} {sc c : Nat}
    {len : BitVec 64} {a : BitVec 64} (h : InMRegion st rs a) : InMRegion (mfSt st mA x sc c len) rs a := by
  rcases h with ⟨y, hy, h0, hr⟩ | h | h | h
  · exact Or.inl ⟨y, MPT.mp_mem hy, h0, hr⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem reg_new {st : MallocngState} {rs : List (BitVec 64 × Nat)} {mA x : BitVec 64} {sc c : Nat}
    {len : BitVec 64} {a : BitVec 64} (hm : 0 < len.toNat / 4096) (h : InRange x (len.toNat / 4096 * 4096) a) :
    InMRegion (mfSt st mA x sc c len) rs a :=
  Or.inl ⟨_, MPT.gMp_mem, hm, h⟩

theorem mPhys_mfSt (st : MallocngState) (mA x : BitVec 64) (sc c : Nat) (len : BitVec 64) :
    mPhys (mfSt st mA x sc c len) = mPhys st + len.toNat / 4096 * 4096 := by
  unfold mPhys mfSt MPT.mpS
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  show 4096 * st.metaAreas.length + ((st.groups.map GroupDesc.physBytes).sum + (len.toNat / 4096 * 4096 + 0)) = _
  omega

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.anl (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hm : T'.mem = FM p U c len cn u M x b) :
    AvailNotLazy T' (mfSt w.st ((U false).regs.read 0) x p.sc c len) := by
  intro i hi
  have hi' : i < 4096 * w.st.availMetaAreas := hi
  have hp := (C.mbU b).1.2.2.2.2.1 i hi'
  have hn : ¬ ((w.st.availMetaAreaBrk + BitVec.ofNat 64 i) - x).toNat < pageAlignUp len.toNat := by
    intro h; rw [C.unU b h] at hp; cases hp
  show T'.mem.isLazyFree (w.st.availMetaAreaBrk + BitVec.ofNat 64 i) = false
  rw [hm, Q812X4.isLazyFree_congr (C.pvO A b hn).2]
  exact C.anlU b i hi'

/-- The `MGrow` clause. -/
theorem FinCtx.mgrow (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hm : T'.mem = FM p U c len cn u M x b) (hos : T'.os = (k (Y b)).os) :
    MGrow p.st (mfSt w.st ((U false).regs.read 0) x p.sc c len) p.rs w.rs p.fl (s b) T' := by
  obtain ⟨HW, M0, T0, G, hT0, P⟩ := C.am
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.toGS.gm
  have Ag := (P.post b).2.2.2.2.2.2.1
  have hg : w.st.groups = X.groups := (P.post b).2.2.2.2.2.2.2.2.1.1
  have hXst : X.metaAreas = p.st.metaAreas ∧ X.nextAllocId = p.st.nextAllocId ∧
      X.groups.length = p.st.groups.length := by
    subst hX; exact ⟨rfl, rfl, by simp [Q812NF.stM]⟩
  have hphX : mPhys X = mPhys p.st := by rw [hX]; exact hf.phys
  have hmp := A.hmp
  obtain ⟨-, -, -, hpa⟩ := C.xgeo A
  have hph := C.mfc.hph b
  have hos' : T'.os.physMemAvail = (U b).os.physMemAvail - pageAlignUp len.toNat := by
    rw [hos, (C.hY b).2, (Q812CI.mmapRW (Y b) x _ (by
      show pageAlignUp len.toNat ≤ (Y b).os.physMemAvail
      rw [C.hYos b]; exact hph)).2]
    show (Y b).os.physMemAvail - _ = _
    rw [C.hYos b]
  have e0 : (T0 b).os = (s b).os := hv0.os
  have g1 : (U b).os.physMemAvail + mPhys w.st = (T0 b).os.physMemAvail + mPhys X := Ag.1
  have n3 : X.metaAreas.length < w.st.metaAreas.length →
      101 * X.metaAreas.length < w.st.groups.length + (p.fl ++ [(U b).regs.read 0]).length := Ag.2.2.2.2.2.1
  simp only [List.length_append, List.length_singleton] at n3
  have hl := A.hlen
  refine ⟨?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_, fun h => ?_, ?_, ?_⟩
  · show T'.os.physMemAvail + _ = (s b).os.physMemAvail + _
    rw [hos', mPhys_mfSt, ← e0, ← hphX, hpa]
    rw [hpa] at hph
    omega
  · rw [hm] at ha
    rcases C.mapped A b ha with h | h
    · rcases Ag.2.1 a h with h' | h'
      · left; rw [hv0.mem, (G.wr b).perm a] at h'; exact h'
      · exact Or.inr (reg_up h')
    · exact Or.inr (reg_new hmp ((C.inN A).2 h))
  · have h1 : InMRegion X p.rs a := by rw [hX]; exact (hf.rt' (ar := ar)).reg ha
    exact reg_up (Ag.2.2.1 a h1)
  · show p.st.metaAreas.length ≤ w.st.metaAreas.length
    rw [← hXst.1]; exact Ag.2.2.2.1
  · show w.st.metaAreas.length ≤ p.st.metaAreas.length + 1
    rw [← hXst.1]; exact Ag.2.2.2.2.1
  · show 101 * p.st.metaAreas.length < (w.st.groups ++ _).length + p.fl.length
    rw [← hXst.1] at h ⊢
    have := n3 h
    rw [List.length_append]; simp; omega
  · exact Ag.2.2.2.2.2.2.1
  · show w.st.nextAllocId = p.st.nextAllocId
    rw [← hXst.2.1]; exact Ag.2.2.2.2.2.2.2

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF6
/-!
# q851 `alloc_slot` (prover TD): `ClaimOk` of the mapped group's output

- `FinCtx.wgNew`: a `WG` byte inside the new mapping is one of the header's 16 bytes;
- `FinCtx.zeroF`: the new mapping's bytes from offset 16 on are `0` in the final memory;
- `getG_mfSt`, `ring_mfSt_sc`: the new group sits at `w.st.groups.length`, alone on ring `sc`;
- **`FinCtx.claimOk`**: `ClaimOk p.sc p.req w'.st w.st.groups.length 0 (T' b)` (`MExtraExcept` from
  `GS`'s `MExtraInv`/`NoEmptyTrimmed` of `X`, whose groups alloc_meta keeps).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

theorem getG_mfSt (st : MallocngState) (mA x : BitVec 64) (sc c : Nat) (len : BitVec 64) :
    (mfSt st mA x sc c len).groups[st.groups.length]? =
      some (MPT.gMp st.nextGroupId mA x sc (c - 1) (aiN sc c) (len.toNat / 4096)) := by
  show (st.groups ++ [_])[st.groups.length]? = _
  simp; rfl

theorem ring_mfSt_sc {st : MallocngState} (hl : st.activeRings.length = 48) {mA x : BitVec 64} {sc c : Nat}
    (hsc : sc < 48) (len : BitVec 64) :
    (mfSt st mA x sc c len).activeRings.getD sc [] = [st.nextGroupId] := by
  show (st.activeRings.set sc [st.nextGroupId]).getD sc [] = _
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, hl, hsc]

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.wgNew (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) {a : BitVec 64}
    (hn : (a - x).toNat < pageAlignUp len.toNat) (hg : WG ((U false).regs.read 0) x p.sc a) :
    ∃ j, j < 16 ∧ a = x + BitVec.ofNat 64 j := by
  have hsc := C.sc48
  have hni := C.nimg hn
  rcases hg with ⟨j, hj, rfl⟩ | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have h1 := (C.mfc.hrA false j hj).1
    rw [(C.mqi false _).1, C.unU false hn] at h1
    cases h1
  · exact h
  · exact absurd (heapStatic_image (hs_uAd p.sc j hsc hj)) hni
  · exact absurd (heapStatic_image (hs_aAd p.sc j hsc hj)) hni
  · refine absurd (heapStatic_image (Or.inl ?_)) hni
    unfold InRange
    rw [toNat_addc _ _ (by rw [tC0c]; omega), tC0c, tCtx]; omega

/-- The new mapping past its first 16 bytes is zero at the end. -/
theorem FinCtx.zeroF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {i : Nat} (h1 : 16 ≤ i) (h2 : i < len.toNat / 4096 * 4096) :
    (FM p U c len cn u M x b).read8 (x + BitVec.ofNat 64 i) = 0#8 := by
  obtain ⟨x1, x2, x3, hp⟩ := C.xgeo A
  have hl := A.hlen
  have hn : (x + BitVec.ofNat 64 i - x).toNat < pageAlignUp len.toNat := by
    rw [addsub, hp]; simp; omega
  refine (C.newF A b hn).2.2.2 fun hg => ?_
  obtain ⟨j, hj, e⟩ := C.wgNew hn hg
  have := congrArg BitVec.toNat e
  rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)] at this
  omega

theorem FinCtx.claimOk (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hm : T'.mem = FM p U c len cn u M x b) :
    ClaimOk p.sc p.req (mfSt w.st ((U false).regs.read 0) x p.sc c len) w.st.groups.length 0 T' := by
  have hsc := C.sc48
  have hsi := C.si
  obtain ⟨HW, M0, T0, G, -, -⟩ := C.am
  have hg : w.st.groups = X.groups := C.ams.1
  have mx := G.toGS.mx
  have net := G.toGS.net
  have hlt : ∀ y ∈ w.st.groups, y.groupId < w.st.nextGroupId := fun y hy => (si_wf hsi y hy).1
  refine ⟨_, getG_mfSt _ _ _ _ _ _, rfl, ?_, ⟨none, ?_⟩, ?_, A.hreq, ⟨?_, ?_, ?_, ?_⟩, fun _ i h1 h2 => ?_⟩
  · rw [ring_mfSt_sc hsi.2.2.2.2.2.1 hsc]; rfl
  · show (List.replicate (c - 1 + 1) (SlotStatus.free none))[0]? = _
    simp
  · show (BitVec.ofNat 32 (2 ^ (aiN p.sc c + 1) - 1)).getLsbD 0 = true
    rw [full_getLsbD _ _ (by have := A.hai; have := A.c32; omega)]
    simp
  · intro y hy hne he
    rcases mem_mfSt hy with hy | rfl
    · rw [hg] at hy; exact mx.1 y hy he
    · exact absurd rfl hne
  · intro y1 hy1 y2 hy2 hn1 hn2 he1 he2 hs
    rcases mem_mfSt hy1 with hy1 | rfl
    · rcases mem_mfSt hy2 with hy2 | rfl
      · rw [hg] at hy1 hy2; exact mx.2.1 y1 hy1 y2 hy2 he1 he2 hs
      · exact absurd rfl hn2
    · exact absurd rfl hn1
  · intro y hy hs
    rcases mem_mfSt hy with hy | rfl
    · rw [hg] at hy; exact mx.2.2 y hy hs
    · exact A.mp264
  · intro y hy hne ht
    rcases mem_mfSt hy with hy | rfl
    · rw [hg] at hy; exact net y hy ht
    · exact absurd rfl hne
  · rw [hm]; exact C.zeroF A b h1 h2

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF7
/-!
# q851 `alloc_slot` (prover TD): what the final memory keeps of alloc_meta's return

- **`FinCtx.agF`**: a byte off the new mapping, the wrapper's window, `ctx` (`HeapStatic`) and the new
  `meta`'s 40 bytes agrees (`Ag`) between `U b` and the final memory;
- `FinCtx.slotA`: the new `meta` is a `meta` slot of `w.st`; `FinCtx.mA40`: its range does not wrap;
- **`FinCtx.oldGroups`**: `GroupRep` of every group of `w.st`; `FinCtx.live` (`HeapLive`),
  `FinCtx.anonOld`, `FinCtx.others` (`OthersMapped`), `FinCtx.libc3`, `FinCtx.libc48`;
- `FinCtx.metaRep`, `FinCtx.freeRep`, `FinCtx.availP`: `MetaAreaRep`, `FreeMetaRep`, the uncarved
  pages.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CF4 (Ag bytesAt_ag groupRep_ag)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

/-- Window bytes are `others`, off the image. -/
theorem FinCtx.winO (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    (h : Win (aB (s false).sp) 0x40 a) : env.others a ∧ ¬ InImage a := by
  have := Q812AS.VM.frame_rwU C.H b (win_stk C.sc b h)
  exact ⟨this.2.2, this.2.1⟩

theorem FinCtx.slotA (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    Q812AM3.SlotAt w.st ((U false).regs.read 0) :=
  Q812AM3.SlotOf.at C.si C.meta.2.1

theorem FinCtx.mA40 (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) :
    ((U false).regs.read 0).toNat + 40 ≤ 2 ^ 48 :=
  (Q812AM3.slot_ne0 C.si C.slotA).2

/-- The agreement lemma. -/
theorem FinCtx.agF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (hn : ¬ (a - x).toNat < pageAlignUp len.toNat) (hw : ¬ Win (aB (s false).sp) 0x40 a)
    (hs : ¬ HeapStatic a) (hm : ¬ InRange ((U false).regs.read 0) 40 a) :
    Ag (U b).mem (FM p U c len cn u M x b) a := by
  have hsc := C.sc48
  have h40 := C.mA40
  have h4 := C.len4096 A
  have hg : ¬ WG ((U false).regs.read 0) x p.sc a := by
    rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · apply hm; unfold InRange; rw [toNat_addc _ _ (by omega)]; omega
    · exact hn (C.hx16 A (by omega))
    · exact hs (hs_uAd p.sc j hsc hj)
    · exact hs (hs_aAd p.sc j hsc hj)
    · apply hs; left; unfold InRange
      rw [toNat_addc _ _ (by rw [tC0c]; omega), tC0c, tCtx]; omega
  have hc : a.toNat < 16847384 + 0x350 ∨ 16847384 + 0x398 ≤ a.toNat := by
    by_cases h1 : a.toNat < 16847384
    · omega
    by_cases h2 : 16847384 + 0x3a0 ≤ a.toNat
    · omega
    exact absurd (Or.inl (by unfold InRange; rw [tCtx]; omega)) hs
  obtain ⟨q1, q2⟩ := C.pvO A b hn
  exact ⟨q1, q2, C.rdO A b hn hw hg hc⟩

/-- A byte mapped at alloc_meta's return, off `others`, the image and the new `meta`. -/
theorem FinCtx.agR (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (h1 : ((U b).mem.perm a).isSome) (h2 : ¬ env.others a) (h3 : ¬ InImage a)
    (hm : ¬ InRange ((U false).regs.read 0) 40 a) :
    Ag (U b).mem (FM p U c len cn u M x b) a := by
  refine C.agF A b (fun hn => ?_) (fun hw => h2 (C.winO b hw).1) (fun hs => h3 (heapStatic_image hs)) hm
  rw [C.unU b hn] at h1; cases h1

/-- A region byte of alloc_meta's output, off the new `meta`. -/
theorem FinCtx.agReg (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (h1 : ((U b).mem.perm a).isSome) (hr : InMRegion w.st w.rs a)
    (hm : ¬ InRange ((U false).regs.read 0) 40 a) :
    Ag (U b).mem (FM p U c len cn u M x b) a := by
  have := ((C.mbU b).2.1.1 a hr)
  exact C.agR A b h1 this.2.2.1 this.2.2.2 hm

theorem rwSome {m : Memory} {a : BitVec 64} (h : IsRw m a) : (m.perm a).isSome := by
  unfold IsRw at h
  cases hp : m.perm a with
  | none => rw [hp] at h; simp at h
  | some _ => rfl

/-- A top-group byte is off the new `meta`. -/
theorem FinCtx.top_nm (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    (ht : InTopGroup w.st a) : ¬ InRange ((U false).regs.read 0) 40 a := by
  intro hm
  have hma := Q812AM3.slot_meta C.si C.slotA hm
  have hsep := (C.mbU b).2.1
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a hma with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem FinCtx.oldGroups (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len)
    (b : Bool) : ∀ g ∈ w.st.groups, GroupRep (FM p U c len cn u M x b) g := by
  intro g hg
  have hsi := C.si
  have hB := C.mbU b
  have F := gfacts (si_wf hsi g hg)
  refine groupRep_ag F (fun y hy => ?_) (fun y hy => ?_) (hB.1.2.2.2.1 g hg)
  · have ht := Q812AM3.group_fp hsi hg hy
    exact C.agReg A b (rwSome (Q812AM3.top_rw hB.1.2.2.2.1 ht)) (Or.inl ht) (C.top_nm b ht)
  · have hga := Q812AM3.group_slot hsi hg
    have hin : InRange g.metaAddr 40 (g.metaAddr + BitVec.ofNat 64 y) := by
      have := Q812AM3.slot_ne0 hsi hga
      unfold InRange; rw [toNat_addc _ _ (by omega)]; omega
    have hma := Q812AM3.slot_meta hsi hga hin
    have hrw : IsRw (U b).mem (g.metaAddr + BitVec.ofNat 64 y) := by
      obtain ⟨ma, hma', hr⟩ := hma
      obtain ⟨e, hlt⟩ := Q812AM3.inRange_off hr
      have := (hB.1.2.1 ma hma').1 _ hlt
      rwa [← e] at this
    refine C.agReg A b (rwSome hrw) (Or.inr (Or.inl hma)) ?_
    have hne : g.metaAddr ≠ (U false).regs.read 0 := fun e =>
      C.meta.2.2.2 (e ▸ List.mem_map_of_mem hg)
    exact Q812AM3.slot_sep hsi hga C.slotA hne hin

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF8
/-!
# q851 `alloc_slot` (prover TD): live blocks, `others`, `libc`, `meta_area` pages, free `meta`s

From `FinCtx.agF` / `agReg`:
- `FinCtx.bytesK`: `BytesAt` of region bytes off the new `meta` carries over;
- **`FinCtx.live`** (`HeapLive`), **`FinCtx.anonOld`**, **`FinCtx.others`** (`OthersMapped`),
  **`FinCtx.libc3`**, **`FinCtx.libc48`**;
- **`FinCtx.metaRep`**, **`FinCtx.freeRep`**, **`FinCtx.availP`**, **`FinCtx.brkF`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CF4 (Ag bytesAt_ag groupRep_ag)

theorem libc_ns {a : BitVec 64} (h : InRange libcAddr 0x68 a) : ¬ HeapStatic a := by
  simp only [HeapStatic, InRange, libcAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.bytesK (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt (U b).mem a bs)
    (hr : ∀ i, i < bs.length → InMRegion w.st w.rs (a + BitVec.ofNat 64 i))
    (hm : ∀ i, i < bs.length → ¬ InRange ((U false).regs.read 0) 40 (a + BitVec.ofNat 64 i)) :
    BytesAt (FM p U c len cn u M x b) a bs :=
  bytesAt_ag (P := fun y => Ag (U b).mem (FM p U c len cn u M x b) y) (fun _ h => h)
    (fun i hi => C.agReg A b (rwSome (h i hi).1) (hr i hi) (hm i hi)) h

theorem FinCtx.rwK (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (h : IsRw (U b).mem a) : IsRw (FM p U c len cn u M x b) a := by
  have hn : ¬ (a - x).toNat < pageAlignUp len.toNat := fun hn => by
    have := h.1; rw [C.unU b hn] at this; cases this
  obtain ⟨q1, q2⟩ := C.pvO A b hn
  unfold IsRw at *; rw [q1, Q812Fr2.metaReadable_eq q2]; exact h

theorem FinCtx.meta_nl (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    (hm : InRange ((U false).regs.read 0) 40 a) : ¬ InLive p.L a :=
  Q812Fr2.meta_noLive C.si (C.mbU b).2.1 (C.mbU b).2.2.1 (Q812AM3.slot_meta C.si C.slotA hm)

theorem FinCtx.live (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) : HeapLive env p.L T' := by
  have hl : HeapLive env p.L (U b) := (C.mbU b).2.2.2.1
  refine ⟨hl.1, fun f hf => ⟨(hl.2 f hf).1, fun a ha => ?_⟩⟩
  obtain ⟨y1, y2, y3⟩ := (hl.2 f hf).2 a ha
  have hg := C.agR A b (rwSome y1) y2 y3 (fun hm => C.meta_nl b hm ⟨f, hf, ha⟩)
  rw [hT]
  exact ⟨hg.isRw y1, y2, y3⟩

theorem FinCtx.anonOld (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) :
    ∀ g ∈ w.st.groups, 0 < g.mapPages → ∀ i, i < g.mapPages * 4096 →
      T'.mem.isAnon (g.groupAddr + BitVec.ofNat 64 i) = true := by
  intro g hg hm i hi
  have hB := C.mbU b
  have hfl : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [hm]
  have ht := Q812AM3.group_fp C.si hg (y := i) (by omega)
  have ag := C.agReg A b (rwSome (Q812AM3.top_rw hB.1.2.2.2.1 ht)) (Or.inl ht) (C.top_nm b ht)
  rw [hT, Q812X3.isAnon_congr ag.2.1]
  exact hB.2.2.2.2.2.1 g hg hm i hi

theorem FinCtx.others (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) : OthersMapped env T' := by
  intro a ha
  have h := (C.mbU b).2.2.2.2.2.2.1 a ha
  have hn : ¬ (a - x).toNat < pageAlignUp len.toNat := fun hn => by rw [C.unU b hn] at h; cases h
  rw [hT, (C.pvO A b hn).1]; exact h

theorem FinCtx.agLibc (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (hl : InRange libcAddr 0x68 a) : Ag (U b).mem (FM p U c len cn u M x b) a := by
  have hi := Q812Fr2.libc_image hl
  refine C.agF A b (fun hn => C.nimg hn hi) (fun hw => (C.winO b hw).2 hi) (libc_ns hl) (fun hm => ?_)
  have hma := Q812AM3.slot_meta C.si C.slotA hm
  exact ((C.mbU b).2.1.1 a (Or.inr (Or.inl hma))).2.2.2 hi

theorem FinCtx.libc3 (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) : T'.mem.read8 (libcAddr + 3#64) = 0#8 := by
  have hl : InRange libcAddr 0x68 (libcAddr + 3#64) := by simp only [InRange, libcAddr]; decide
  rw [hT, (C.agLibc A b hl).2.2]; exact (C.mbU b).2.2.2.2.2.2.2.2.2.2.2.1

theorem FinCtx.libc48 (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) : readLe T'.mem (libcAddr + 48#64) 8 = 4096 := by
  rw [hT, readLe_congr 8 _ (fun j hj => (C.agLibc A b (Q812Fr2.libc_in j 48 (by omega))).2.2)]
  exact (C.mbU b).2.2.2.2.2.2.2.2.2.2.2.2

theorem FinCtx.metaRep (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) :
    ∀ ma ∈ w.st.metaAreas, MetaAreaRep T'.mem w.st.secret ma := by
  intro ma hma
  have hsi := C.si
  obtain ⟨h1, h2, h3, h4⟩ := (C.mbU b).1.2.1 ma hma
  obtain ⟨n1, n2, n3, n4⟩ := Q812AM3.ma_nat hsi hma
  have hr : ∀ i, i < 24 → InMRegion w.st w.rs (ma.base + BitVec.ofNat 64 i) := fun i hi =>
    Or.inr (Or.inl ⟨ma, hma, by unfold InRange; rw [toNat_addc _ _ (by omega)]; omega⟩)
  have hm : ∀ i, i < 24 → ¬ InRange ((U false).regs.read 0) 40 (ma.base + BitVec.ofNat 64 i) :=
    fun i hi => Q812AM3.slot_hdr hsi C.slotA hma hi
  have addk' : ∀ o i : Nat, ma.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i =
      ma.base + BitVec.ofNat 64 (o + i) := fun o i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hT]
  refine ⟨fun i hi => ?_, C.bytesK A b h2 (fun i hi => hr i (by simp [leBytes64] at hi; omega))
      (fun i hi => hm i (by simp [leBytes64] at hi; omega)), fun hn => ?_, ?_⟩
  · exact C.rwK A b (h1 i hi)
  · refine C.bytesK A b (h3 hn) (fun i hi => ?_) (fun i hi => ?_)
    · rw [show ma.base + 8#64 = ma.base + BitVec.ofNat 64 8 from rfl, addk']
      exact hr _ (by simp [leBytes64] at hi; omega)
    · rw [show ma.base + 8#64 = ma.base + BitVec.ofNat 64 8 from rfl, addk']
      exact hm _ (by simp [leBytes64] at hi; omega)
  · refine C.bytesK A b h4 (fun i hi => ?_) (fun i hi => ?_)
    · rw [show ma.base + 16#64 = ma.base + BitVec.ofNat 64 16 from rfl, addk']
      exact hr _ (by simp [leBytes32] at hi; omega)
    · rw [show ma.base + 16#64 = ma.base + BitVec.ofNat 64 16 from rfl, addk']
      exact hm _ (by simp [leBytes32] at hi; omega)

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF9
/-!
# q851 `alloc_slot` (prover TD): free `meta`s, uncarved pages, `brk`

- **`FinCtx.freeRep`**: every free `meta`'s two words (a free `meta` is not the new one);
- **`FinCtx.availP`**: the uncarved `meta_area` pages stay `PROT_NONE`;
- **`FinCtx.osF`**, **`FinCtx.brkF`**: the final `brk`/`brkStart` are alloc_meta's return's.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CF4 (Ag bytesAt_ag groupRep_ag)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.freeRep (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) :
    ∀ i (h : i < w.st.freeMetaRing.length),
      FreeMetaRep T'.mem w.st.freeMetaRing i (w.st.freeMetaRing[i]'h) := by
  intro i h
  have hsi := C.si
  have hx := List.getElem_mem h
  obtain ⟨h1, h2⟩ := (C.mbU b).1.2.2.1 i h
  have hsl := Q812AM3.ring_slot hsi hx
  have hne : w.st.freeMetaRing[i] ≠ (U false).regs.read 0 := fun e => C.meta.2.2.1 (e ▸ hx)
  have hb := Q812AM3.slot_ne0 hsi hsl
  have hin : ∀ j, j < 16 → InRange (w.st.freeMetaRing[i]) 40 (w.st.freeMetaRing[i] + BitVec.ofNat 64 j) :=
    fun j hj => by unfold InRange; rw [toNat_addc _ _ (by omega)]; omega
  have hr : ∀ j, j < 16 → InMRegion w.st w.rs (w.st.freeMetaRing[i] + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (Or.inl (Q812AM3.slot_meta hsi hsl (hin j hj)))
  have hm : ∀ j, j < 16 → ¬ InRange ((U false).regs.read 0) 40 (w.st.freeMetaRing[i] + BitVec.ofNat 64 j) :=
    fun j hj => Q812AM3.slot_sep hsi hsl C.slotA hne (hin j hj)
  have addk' : ∀ o j : Nat, w.st.freeMetaRing[i] + BitVec.ofNat 64 o + BitVec.ofNat 64 j =
      w.st.freeMetaRing[i] + BitVec.ofNat 64 (o + j) := fun o j => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hT]
  refine ⟨C.bytesK A b h1 (fun j hj => hr j (by simp [leBytes64] at hj; omega))
    (fun j hj => hm j (by simp [leBytes64] at hj; omega)), C.bytesK A b h2 (fun j hj => ?_) (fun j hj => ?_)⟩
  · rw [show w.st.freeMetaRing[i] + 8#64 = w.st.freeMetaRing[i] + BitVec.ofNat 64 8 from rfl, addk']
    exact hr _ (by simp [leBytes64] at hj; omega)
  · rw [show w.st.freeMetaRing[i] + 8#64 = w.st.freeMetaRing[i] + BitVec.ofNat 64 8 from rfl, addk']
    exact hm _ (by simp [leBytes64] at hj; omega)

theorem FinCtx.availP (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) :
    ∀ i, i < 4096 * w.st.availMetaAreas →
      T'.mem.perm (w.st.availMetaAreaBrk + BitVec.ofNat 64 i) = some Perm.protNone := by
  intro i hi
  have hp := (C.mbU b).1.2.2.2.2.1 i hi
  have hn : ¬ ((w.st.availMetaAreaBrk + BitVec.ofNat 64 i) - x).toNat < pageAlignUp len.toNat := by
    intro h; rw [C.unU b h] at hp; cases hp
  rw [hT, (C.pvO A b hn).1]; exact hp

theorem FinCtx.osF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) :
    (k (Y b)).os = { (U b).os with physMemAvail := (U b).os.physMemAvail - pageAlignUp len.toNat } := by
  rw [(C.hY b).2, (Q812CI.mmapRW (Y b) x _ (by
      show pageAlignUp len.toNat ≤ (Y b).os.physMemAvail
      rw [C.hYos b]; exact C.mfc.hph b)).2]
  have e1 : CpuState.physMemAvail (Y b) = (U b).os.physMemAvail := by
    show (Y b).os.physMemAvail = _; rw [C.hYos b]
  rw [e1, C.hYos b]

theorem FinCtx.brkF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool)
    {T' : State} (hos : T'.os = (k (Y b)).os) :
    T'.os.brk = w.st.brkCur ∧ T'.os.brkStart = w.st.brkStart := by
  rw [hos, C.osF b]
  exact ⟨(C.mbU b).1.2.2.2.2.2.1, (C.mbU b).1.2.2.2.2.2.2⟩

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF10
/-!
# q851 `alloc_slot` (prover TD): the `ctx` words `mGF` stores

- `u32_uniq`, `u64_uniq`: a word's value is determined by its bytes;
- `SepF`: numeric separation of the new `meta`, the new mapping and `ctx`;
- **`f_aA`** (`active[sc] = mA`), **`f_u`** (`usage[sc] = u + c`), **`f_cn`** (`mmap_counter + 1`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
theorem u32_uniq {m : Memory} {a : BitVec 64} {v v' : BitVec 32} (h : U32At m a v) (h' : U32At m a v') :
    v = v' := by
  have e : ∀ i (hi : i < 4), (leBytes32 v)[i]'(by simp [leBytes32]; omega) =
      (leBytes32 v')[i]'(by simp [leBytes32]; omega) := fun i hi =>
    (h i (by simp [leBytes32]; omega)).2.symm.trans (h' i (by simp [leBytes32]; omega)).2
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have q := congrArg (fun z : BitVec 8 => z.getLsbD (j % 8)) (e (j / 8) (by omega))
  have hj8 : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have hjd : j = 8 * (j / 8) + j % 8 := by omega
  have hd : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 := by omega
  rcases hd with hd | hd | hd | hd <;>
  · simp only [hd, leBytes32, List.getElem_cons_zero, List.getElem_cons_succ, BitVec.getLsbD_extractLsb', hj8, decide_true, Bool.true_and] at q
    rw [hjd, hd]; simpa using q

theorem u64_uniq {m : Memory} {a : BitVec 64} {v v' : BitVec 64} (h : U64At m a v) (h' : U64At m a v') :
    v = v' := by
  have e : ∀ i (hi : i < 8), (leBytes64 v)[i]'(by simp [leBytes64]; omega) =
      (leBytes64 v')[i]'(by simp [leBytes64]; omega) := fun i hi =>
    (h i (by simp [leBytes64]; omega)).2.symm.trans (h' i (by simp [leBytes64]; omega)).2
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have q := congrArg (fun z : BitVec 8 => z.getLsbD (j % 8)) (e (j / 8) (by omega))
  have hj8 : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have hjd : j = 8 * (j / 8) + j % 8 := by omega
  have hd : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨ j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd <;>
  · simp only [hd, leBytes64, List.getElem_cons_zero, List.getElem_cons_succ, BitVec.getLsbD_extractLsb', hj8, decide_true, Bool.true_and] at q
    rw [hjd, hd]; simpa using q

section
variable {m : Memory} {mA x len : BitVec 64} {cn : BitVec 32} {sc c sz : Nat} {u : BitVec 64} {hb : BitVec 8}

set_option maxHeartbeats 4000000 in
theorem f_aA (S : SepF mA x sc) (hr : ∀ j, j < 8 → IsRw m (aAd sc + BitVec.ofNat 64 j)) :
    U64At (mGF m mA x len cn sc c sz u hb) (aAd sc) mA := by
  unfold mGF mC
  exact u64At_w64 fun j hj => by
    (repeat (first | apply Q812CI.rw_wS | apply rw_w64)); (try unfold mA2); (repeat apply Q812CI.rw_wS); exact hr j hj

set_option maxHeartbeats 4000000 in
theorem f_u (S : SepF mA x sc) (hr : ∀ j, j < 8 → IsRw m (uAd sc + BitVec.ofNat 64 j)) :
    U64At (mGF m mA x len cn sc c sz u hb) (uAd sc) (u + sxtwV (BitVec.ofNat 64 c)) := by
  have h1 := S.sc48; have h2 := S.m48; have h3 := S.dMC; have h4 := S.x48; have h5 := S.xc; have h6 := S.mx
  unfold mGF mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  · exact u64At_w64 fun j hj => by unfold mA2; (repeat apply Q812CI.rw_wS); exact hr j hj
  all_goals
    intro i hi j hj
    simp only [leBytes64, leBytes32, leBytes16, List.length_cons, List.length_nil, MemWidth.bytes,
      List.length_replicate] at hi hj
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, uAd, aAd, mallocCtxAddr] at this
    omega

set_option maxHeartbeats 4000000 in
theorem f_cn (S : SepF mA x sc) (hr : ∀ j, j < 4 → IsRw m (mallocCtxAddr + 0x0c#64 + BitVec.ofNat 64 j)) :
    U32At (mGF m mA x len cn sc c sz u hb) (mallocCtxAddr + 0x0c#64)
      ((add1V (BitVec.setWidth 64 cn)).truncate 32) := by
  have h1 := S.sc48; have h2 := S.m48; have h3 := S.dMC; have h4 := S.x48; have h5 := S.xc; have h6 := S.mx
  unfold mGF mC mB mB6 mA2
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  · exact Q812CI.u32At_w32 _ fun j hj => by (repeat apply Q812CI.rw_wS); exact hr j hj
  all_goals
    intro i hi j hj
    simp only [leBytes64, leBytes32, leBytes16, List.length_cons, List.length_nil, MemWidth.bytes,
      List.length_replicate] at hi hj
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, uAd, aAd, mallocCtxAddr] at this
    omega

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF11
/-!
# q851 `alloc_slot` (prover TD): the new `ctx` words of the final memory

- **`FinCtx.sepF`**: `SepF` for the new `meta`, the new mapping and `ctx`;
- `FinCtx.bq`: bytes below `ctx + 0x350` carry from alloc_meta's return to `mq`;
- `FinCtx.cnV`, `FinCtx.uV`: the loaded `mmap_counter` and `usage[sc]` are `w.st`'s;
- **`FinCtx.haF`**, **`FinCtx.huF`**, **`FinCtx.hcF`**: `active[sc]`, `usage[sc]`, `mmap_counter` in
  the final memory are `mfC`'s.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

theorem add1_n (n : Nat) :
    (add1V (BitVec.setWidth 64 (BitVec.ofNat 32 n))).truncate 32 = BitVec.ofNat 32 (n + 1) := by
  unfold add1V AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem getD_set_eq (l : List (BitVec 64)) {i : Nat} (h : i < l.length) (v : BitVec 64) :
    (l.set i v).getD i 0#64 = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.sepF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) :
    SepF ((U false).regs.read 0) x p.sc := by
  obtain ⟨x1, x2, x3, hp⟩ := C.xgeo A
  have hmp := A.hmp
  have hl := A.hlen
  have hA40 := C.mA40
  have dm := C.mfc.dMC
  rw [tCtx] at dm
  refine ⟨C.sc48, hA40, dm, by omega, ?_, ?_⟩
  · refine Classical.byContradiction fun hc => ?_
    have hle : x.toNat ≤ 16847384 := by omega
    have hn : (mallocCtxAddr - x).toNat < pageAlignUp len.toNat := by
      rw [hp, sub_lt (by omega), tCtx]; omega
    apply C.nimg hn
    apply heapStatic_image
    left; unfold InRange; rw [tCtx]; omega
  · refine Classical.byContradiction fun hc => ?_
    obtain ⟨j, hj, h1, h2⟩ : ∃ j, j < 40 ∧ x.toNat ≤ ((U false).regs.read 0).toNat + j ∧
        ((U false).regs.read 0).toNat + j < x.toNat + 4096 := by
      by_cases h : x.toNat ≤ ((U false).regs.read 0).toNat
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact ⟨x.toNat - ((U false).regs.read 0).toNat, by omega, by omega, by omega⟩
    have hn : ((U false).regs.read 0 + BitVec.ofNat 64 j - x).toNat < pageAlignUp len.toNat := by
      rw [hp, sub_lt (by omega), toNat_addc _ _ (by omega)]; omega
    have h1 := (C.mfc.hrA false j hj).1
    rw [(C.mqi false _).1, C.unU false hn] at h1
    cases h1

theorem FinCtx.bq (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    {bs : List (BitVec 8)} (h : BytesAt (U b).mem a bs)
    (hl : ∀ i, i < bs.length → (a + BitVec.ofNat 64 i).toNat < 16847384 + 0x350) : BytesAt (mq b) a bs :=
  fun i hi => ⟨by
    unfold IsRw; rw [(C.mqi b _).1, Q812Fr2.metaReadable_eq (C.mqi b _).2.1]; exact (h i hi).1,
    by rw [C.mql b _ (hl i hi)]; exact (h i hi).2⟩

theorem FinCtx.cnV (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) :
    cn b = BitVec.ofNat 32 w.st.mmapCounter := by
  have h := (C.ctxU b).2.2.1
  refine u32_uniq (C.mfc.hcn b) (C.bq b h fun i hi => ?_)
  simp only [leBytes32, List.length_cons, List.length_nil] at hi
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mallocCtxAddr]; omega

theorem FinCtx.uV (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) :
    u b = w.st.usageByClass.getD p.sc 0#64 := by
  have hsc := C.sc48
  have h := (C.ctxU b).2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc
  refine u64_uniq (C.mfc.hu b) (C.bq b h fun i hi => ?_)
  simp only [leBytes64, List.length_cons, List.length_nil] at hi
  rw [toNat_addc _ _ (by rw [tUAd _ hsc]; omega), tUAd _ hsc]; omega

theorem FinCtx.haF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U64At (FM p U c len cn u M x b) (aAd p.sc) ((U false).regs.read 0) :=
  f_aA (C.sepF A) fun j hj => trR (C.W1 b) (C.W2 b) ((C.mfc.hac b j (by simp [leBytes64]; omega)).1)

theorem FinCtx.huF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U64At (FM p U c len cn u M x b) (uAd p.sc) ((mfC w.st p.sc c).usageByClass.getD p.sc 0#64) := by
  have h := f_u (len := len) (cn := cn b) (sz := sizeClassUnits p.sc * 16) (u := u b) (hb := 0#8) (c := c)
    (C.sepF A) fun j hj => trR (C.W1 b) (C.W2 b) ((C.mfc.hu b j (by simp [leBytes64]; omega)).1)
  have hc := A.c32
  rw [show u b + sxtwV (BitVec.ofNat 64 c) = w.st.usageByClass.getD p.sc 0#64 + BitVec.ofNat 64 c by
    rw [C.uV b, sxtw_sc c (by omega)]] at h
  show U64At _ _ ((w.st.usageByClass.set p.sc _).getD p.sc 0#64)
  rw [getD_set_eq _ (by rw [C.si.2.2.1]; exact C.sc48)]
  exact h

theorem FinCtx.hcF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U32At (FM p U c len cn u M x b) (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 (mfC w.st p.sc c).mmapCounter) := by
  have h := f_cn (len := len) (cn := cn b) (sz := sizeClassUnits p.sc * 16) (u := u b) (hb := 0#8) (c := c)
    (C.sepF A) fun j hj => trR (C.W1 b) (C.W2 b) ((C.mfc.hcn b j (by simp [leBytes32]; omega)).1)
  rw [show (add1V (BitVec.setWidth 64 (cn b))).truncate 32 = BitVec.ofNat 32 (w.st.mmapCounter + 1) by
    rw [C.cnV b, add1_n]] at h
  exact h

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF12
/-!
# q851 `alloc_slot` (prover TD): `ctx`'s tail (`unmap_seq`, `bounces`, `seq`) before `mmap`

`mq b` (`mSq` or, on the wrap, `VW.mSqW`) holds `mfC`'s tail:
- `zz_at`: the bytes `zz` zeroes read `0`;
- `acct_eq`, `bOf_eq`: the bounce decision is the same on `X` and alloc_meta's output;
- **`FinCtx.qUs`** (`unmap_seq`), **`FinCtx.qBn`** (`bounces`), **`FinCtx.qSq`** (`seq`),
  **`FinCtx.qPad`** (the 7 zero bytes).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (zz)

theorem zz_at (m : Memory) (A : BitVec 64) : ∀ n j, n ≤ 32 → j < n → (zz m A n).read8 (A + BitVec.ofNat 64 j) = 0#8
  | 0, j, _, hj => absurd hj (by omega)
  | n + 1, j, hn, hj => by
    show ((zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8).read8 _ = _
    rw [Q772.read8_write8]
    by_cases e : j = n
    · subst e; rw [if_pos rfl]
    · rw [if_neg (fun h => e (by
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        have := A.isLt
        omega))]
      exact zz_at m A n j (by omega) (by omega)

theorem rdB8_ne (m : Memory) (ea v a : BitVec 64) (h : a ≠ ea) : (m.writeSized .B8 ea v).read8 a = m.read8 a := by
  simp only [Mem.writeSized, Q772.read8_write8, if_neg h]

theorem rdB8_eq (m : Memory) (ea v : BitVec 64) : (m.writeSized .B8 ea v).read8 ea = v.truncate 8 := by
  simp only [Mem.writeSized, Q772.read8_write8, if_pos rfl, if_true]

theorem acct_eq {X st : MallocngState} (h : AllocMetaSame X st) (sc : Nat) : acct st sc = acct X sc := by
  unfold acct uOf; rw [h.2.2.2.1, h.2.2.2.2.2.1]

theorem bOf_eq {X st : MallocngState} (h : AllocMetaSame X st) (sc : Nat) : bOf st sc = bOf X sc := by
  unfold bOf; rw [h.2.2.2.2.1]

theorem tadr (o : Nat) (h : o < 0x3a0) : (mallocCtxAddr + BitVec.ofNat 64 o).toNat = 16847384 + o := by
  rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]

/-- A tail byte other than `seq`'s and the `bounces` byte reads as in `U`'s memory, off the zeroed
`unmap_seq` on the wrap. -/
theorem bMem_ne (m : Memory) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (h : acct X sc = true → a ≠ bAddr sc) : (bMem m X sc).read8 a = m.read8 a := by
  unfold bMem; split
  · next hc => rw [Q772.read8_write8, if_neg (h hc)]
  · rfl

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

/-- `mq` off `seq`, the `bounces` byte and (on the wrap) `unmap_seq`. -/
theorem FinCtx.qOff (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {o : Nat}
    (ho : 32 ≤ o ∧ o < 0x48) (h1 : o ≠ 0x40) (h2 : acct X p.sc = true → o ≠ 0x20 + (p.sc - 7)) :
    (mq b).read8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + o)) =
      (U b).mem.read8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + o)) := by
  have hsc := C.sc48
  have t := tadr (0x350 + o) (by omega)
  have hs : mallocCtxAddr + BitVec.ofNat 64 (0x350 + o) ≠ seqAddr := ne_tn (by rw [t, tSq]; omega)
  have hb : acct X p.sc = true → mallocCtxAddr + BitVec.ofNat 64 (0x350 + o) ≠ bAddr p.sc := fun hc =>
    ne_tn (by
      have h38 : p.sc ≤ 38 := by unfold acct at hc; simp at hc; omega
      have := h2 hc
      rw [t, tBA _ hsc]; omega)
  rcases C.hq with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · unfold mSq; rw [rdB8_ne _ _ _ _ hs, bMem_ne _ X hsc hb]
  · unfold VW.mSqW mW
    rw [rdB8_ne _ _ _ _ hs, zz_rd _ _ _ 32 (fun j hj => ne_tn (by rw [VW.uqA_add, t, tadr _ (by omega)]; omega)),
      bMem_ne _ X hsc hb]

theorem FinCtx.qUs (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {i : Nat} (hi : i < 32) :
    (mq b).read8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) = (useqN w.st).getD i 0#8 := by
  have hsc := C.sc48
  have t := tadr (0x350 + i) (by omega)
  have hs : mallocCtxAddr + BitVec.ofNat 64 (0x350 + i) ≠ seqAddr := ne_tn (by rw [t, tSq]; omega)
  have hb : acct X p.sc = true → mallocCtxAddr + BitVec.ofNat 64 (0x350 + i) ≠ bAddr p.sc := fun hc =>
    ne_tn (by rw [t, tBA _ hsc]; omega)
  have hu := ((C.ctxU b).2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi 0 (by simp)).2
  rw [← add0] at hu
  have hseq : w.st.seq = X.seq := C.ams.2.2.2.2.2.1
  rcases C.hq with ⟨hX, rfl, -⟩ | ⟨hX, rfl, -⟩
  · unfold mSq; rw [rdB8_ne _ _ _ _ hs, bMem_ne _ X hsc hb]
    unfold useqN; rw [if_neg (by rw [hseq]; exact hX)]
    exact hu
  · unfold VW.mSqW mW
    rw [rdB8_ne _ _ _ _ hs, ← VW.uqA_add, zz_at _ _ 32 i (by omega) hi]
    unfold useqN; rw [if_pos (by rw [hseq]; exact hX)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi]; rfl

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF13
/-!
# q851 `alloc_slot` (prover TD): `bounces`, `seq` and the padding before `mmap`

- **`FinCtx.qBn`**: `mq`'s `bounces` are `bncN w.st sc`;
- **`FinCtx.qSq`**: `mq`'s `seq` is `seqN w.st`;
- **`FinCtx.qPad`**: the 7 bytes after `seq` stay `0`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (zz)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.qBn (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {i : Nat} (hi : i < 32) :
    (mq b).read8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) = (bncN w.st p.sc).getD i 0#8 := by
  have hsc := C.sc48
  have hbl : w.st.bounces.length = 32 := C.si.2.2.2.2.1
  have hU := ((C.ctxU b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi 0 (by simp)).2
  rw [← add0] at hU
  have ha := acct_eq C.ams p.sc
  have hbo := bOf_eq C.ams p.sc
  by_cases hc : acct X p.sc = true ∧ i = p.sc - 7
  · obtain ⟨hc, rfl⟩ := hc
    have h38 : p.sc ≤ 38 := by unfold acct at hc; simp at hc; omega
    have e : mallocCtxAddr + BitVec.ofNat 64 (0x370 + (p.sc - 7)) = bAddr p.sc := rfl
    have hs : bAddr p.sc ≠ seqAddr := ne_tn (by rw [tBA _ hsc, tSq]; omega)
    have hv : (bMem (U b).mem X p.sc).read8 (bAddr p.sc) = bNew (bOf X p.sc) := by
      unfold bMem; rw [if_pos hc, Q772.read8_write8, if_pos rfl]
    have hr : (bncN w.st p.sc).getD (p.sc - 7) 0#8 = bNew (bOf X p.sc) := by
      unfold bncN; rw [if_pos (by rw [ha]; exact hc), hbo]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, hbl, show p.sc - 7 < 32 by omega]
    rw [e, hr]
    rcases C.hq with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · unfold mSq; rw [rdB8_ne _ _ _ _ hs, hv]
    · unfold VW.mSqW mW
      rw [rdB8_ne _ _ _ _ hs, zz_rd _ _ _ 32 (fun j hj => ne_tn (by
        rw [VW.uqA_add, tBA _ hsc, tadr _ (by omega)]; omega)), hv]
  · have e : 0x370 + i = 0x350 + (0x20 + i) := by omega
    rw [e, C.qOff b (o := 0x20 + i) (by omega) (by omega) (fun h1 h2 => hc ⟨h1, by omega⟩), ← e, hU]
    unfold bncN
    split
    · next h1 =>
      rw [ha] at h1
      have hne : p.sc - 7 ≠ i := fun h2 => hc ⟨h1, h2.symm⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, hne]
    · rfl

theorem FinCtx.qSq (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) :
    (mq b).read8 (mallocCtxAddr + 0x390#64) = seqN w.st := by
  have hseq : w.st.seq = X.seq := C.ams.2.2.2.2.2.1
  have e : mallocCtxAddr + 0x390#64 = seqAddr := rfl
  rw [e]
  rcases C.hq with ⟨hX, rfl, -⟩ | ⟨hX, rfl, -⟩
  · unfold mSq; rw [rdB8_eq]
    unfold seqN; rw [if_neg (by rw [hseq]; exact hX), hseq]
    apply BitVec.eq_of_toNat_eq
    simp
  · unfold VW.mSqW mW; rw [rdB8_eq]
    unfold seqN; rw [if_pos (by rw [hseq]; exact hX)]
    rfl

theorem FinCtx.qPad (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {i : Nat} (hi : i < 7) :
    (mq b).read8 (mallocCtxAddr + 0x391#64 + BitVec.ofNat 64 i) = 0#8 := by
  have hsc := C.sc48
  have hU := ((C.ctxU b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (by simp; omega)).2
  have e : mallocCtxAddr + 0x391#64 + BitVec.ofNat 64 i = mallocCtxAddr + BitVec.ofNat 64 (0x350 + (0x41 + i)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e, C.qOff b (o := 0x41 + i) (by omega) (by omega) (fun h1 h2 => by
    have h38 : p.sc ≤ 38 := by unfold acct at h1; simp at h1; omega
    omega), ← e, hU, List.getElem_replicate]

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF14
/-!
# q851 `alloc_slot` (prover TD): active heads of the final state; `CtxRep` after the final stores

- `fmeta_mf`, `fmeta_mf_new`; **`ahm_mf_sc`** (class `sc`'s head is the new `meta`), **`ahm_mf_ne`**
  (other classes keep alloc_meta's output's heads), both through `clS`;
- **`ctx_fin`**: `CtxRep` after stores into `active[sc]`, `usage[sc]`, `mmap_counter` and the tail
  `[0x350, 0x398)`, given the new values.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (clS clG)

section
variable {st : MallocngState} {mA x : BitVec 64} {sc c : Nat} {len : BitVec 64}

theorem fmeta_mf (i : Nat) (hi : i ≠ st.nextGroupId) :
    Q812Rq.fmeta (mfSt st mA x sc c len) i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups ++ [MPT.gMp st.nextGroupId mA x sc (c - 1) (aiN sc c) (len.toNat / 4096)]).find?
      (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_append]
  cases h : st.groups.find? (fun x => x.groupId == i) with
  | none =>
    have hc : [MPT.gMp st.nextGroupId mA x sc (c - 1) (aiN sc c) (len.toNat / 4096)].find?
        (fun x => x.groupId == i) = none := by
      rw [List.find?_eq_none]; intro y hy; rw [List.mem_singleton] at hy; subst hy
      simp only [MPT.gMp, beq_iff_eq]; exact Ne.symm hi
    simp [hc]
  | some x => simp only [Option.some_or]

theorem fmeta_mf_new (hlt : ∀ y ∈ st.groups, y.groupId < st.nextGroupId) :
    Q812Rq.fmeta (mfSt st mA x sc c len) st.nextGroupId = mA := by
  unfold Q812Rq.fmeta
  show (match (st.groups ++ [MPT.gMp st.nextGroupId mA x sc (c - 1) (aiN sc c) (len.toNat / 4096)]).find?
      (fun x => x.groupId == st.nextGroupId) with
      | some x => x.metaAddr
      | none => 0#64) = _
  have h0 : st.groups.find? (fun x => x.groupId == st.nextGroupId) = none := by
    rw [List.find?_eq_none]
    intro y hy
    have := hlt y hy
    simp; omega
  rw [List.find?_append, h0]
  simp [MPT.gMp]

theorem ahm_mf_sc (hl : st.activeRings.length = 48) (hsc : sc < 48)
    (hlt : ∀ y ∈ st.groups, y.groupId < st.nextGroupId) (gid idx : Nat) :
    activeHeadMeta (clS (mfSt st mA x sc c len) gid idx) sc = mA := by
  have hr : (clS (mfSt st mA x sc c len) gid idx).activeRings.getD sc [] = [st.nextGroupId] :=
    ring_mfSt_sc (mA := mA) (x := x) (c := c) hl hsc len
  rw [ahm_head (show _ = some st.nextGroupId by rw [hr]; rfl)]
  show Q812Rq.fmeta { (mfSt st mA x sc c len) with groups := _ } _ = _
  rw [Q812CI.fmeta_cl, fmeta_mf_new hlt]

theorem ahm_mf_ne (hsi : StateInv st) {sc' : Nat} (hne : sc' ≠ sc) (hsc' : sc' < 48) (gid idx : Nat) :
    activeHeadMeta (clS (mfSt st mA x sc c len) gid idx) sc' = activeHeadMeta st sc' := by
  have hr : (clS (mfSt st mA x sc c len) gid idx).activeRings.getD sc' [] = st.activeRings.getD sc' [] := by
    show (st.activeRings.set sc [st.nextGroupId]).getD sc' [] = _
    simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hne]
  cases hh : (st.activeRings.getD sc' []).head? with
  | none => rw [ahm_none (hr ▸ hh), ahm_none hh]
  | some h =>
    rw [ahm_head (hr ▸ hh), ahm_head hh]
    have hlen : sc' < st.activeRings.length := by rw [hsi.2.2.2.2.2.1]; exact hsc'
    have hmem : h ∈ st.activeRings[sc']'hlen := by
      have : (st.activeRings.getD sc' []) = st.activeRings[sc']'hlen := by
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [← this]
      exact List.mem_of_mem_head? hh
    obtain ⟨y, hy, hyid, -⟩ := Q812CI.si_rings hsi sc' hlen h hmem
    have hnx : h ≠ st.nextGroupId := by rw [← hyid]; exact Nat.ne_of_lt (si_wf hsi y hy).1
    show Q812Rq.fmeta { (mfSt st mA x sc c len) with groups := _ } _ = _
    rw [Q812CI.fmeta_cl, fmeta_mf h hnx]

end

/-- Bytes carried over a store-free part of `ctx`. -/
theorem btr {m m' : Memory} {P : BitVec 64 → Prop} (hrw : ∀ a, P a → IsRw m a → IsRw m' a)
    (hrd : ∀ a, P a → m'.read8 a = m.read8 a) {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  exact ⟨hrw _ (h i hi) h1, by rw [hrd _ (h i hi)]; exact h2⟩

set_option maxHeartbeats 4000000 in
/-- `CtxRep` after the final stores. -/
theorem ctx_fin {m m' : Memory} {st st' : MallocngState} {sc : Nat} (hsc : sc < 48)
    (hrw : ∀ a, HeapStatic a → IsRw m a → IsRw m' a)
    (hrd : ∀ a, CK sc a → m'.read8 a = m.read8 a)
    (h : CtxRep m st)
    (f1 : st'.secret = st.secret) (f2 : st'.initDone = st.initDone)
    (f4 : st'.freeMetaRing = st.freeMetaRing) (f5 : st'.availMeta = st.availMeta)
    (f6 : st'.availMetaCount = st.availMetaCount) (f7 : st'.availMetaAreas = st.availMetaAreas)
    (f8 : st'.metaAllocShift = st.metaAllocShift) (f9 : st'.metaAreaHead = st.metaAreaHead)
    (f10 : st'.metaAreaTail = st.metaAreaTail) (f11 : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (f18 : st'.ctxBrk = st.ctxBrk)
    (hA : ∀ sc', sc' < 48 → sc' ≠ sc → activeHeadMeta st' sc' = activeHeadMeta st sc')
    (hU : ∀ sc', sc' < 48 → sc' ≠ sc → st'.usageByClass.getD sc' 0#64 = st.usageByClass.getD sc' 0#64)
    (hA0 : U64At m' (aAd sc) (activeHeadMeta st' sc))
    (hU0 : U64At m' (uAd sc) (st'.usageByClass.getD sc 0#64))
    (hC0 : U32At m' (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 st'.mmapCounter))
    (hT1 : ∀ i, i < 32 → m'.read8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) = st'.unmapSeq.getD i 0#8)
    (hT2 : ∀ i, i < 32 → m'.read8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) = st'.bounces.getD i 0#8)
    (hT3 : m'.read8 (mallocCtxAddr + 0x390#64) = st'.seq)
    (hT4 : ∀ i, i < 7 → m'.read8 (mallocCtxAddr + 0x391#64 + BitVec.ofNat 64 i) = 0#8) :
    CtxRep m' st' := by
  have rwC : ∀ o, o < 0x3a0 → IsRw m' (mallocCtxAddr + BitVec.ofNat 64 o) := fun o ho =>
    hrw _ (Or.inl (by simp only [InRange, mallocCtxAddr]; bv_omega)) (ctxB_rw h ho)
  have hrw' : ∀ a, CK sc a → IsRw m a → IsRw m' a := fun a ha => hrw a ha.1
  dsimp only [CtxRep] at h ⊢
  rw [f1, f2, f4, f5, f6, f7, f8, f9, f10, f11, f18]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨btr hrw' hrd ?_ c1, btr hrw' hrd ?_ c2, hC0,
    btr hrw' hrd ?_ c4, btr hrw' hrd ?_ c5, btr hrw' hrd ?_ c6, btr hrw' hrd ?_ c7,
    btr hrw' hrd ?_ c8, btr hrw' hrd ?_ c9, btr hrw' hrd ?_ c10,
    btr hrw' hrd ?_ c11, fun sc' hsc' => ?_, fun sc' hsc' => ?_,
    fun i hi j hj => ?_, fun i hi j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    btr hrw' hrd ?_ c18, btr hrw' hrd ?_ c19, btr hrw' hrd ?_ c20⟩
  rotate_left 10
  · by_cases he : sc' = sc
    · subst he; exact hA0
    · rw [hA sc' hsc' he]
      refine btr hrw' hrd ?_ (c12 sc' hsc')
      intro i hi
      simp only [len_leBytes64] at hi
      simp only [CK, HeapStatic, InRange, uAd, aAd, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
      refine ⟨by bv_omega, by bv_omega, ?_, by bv_omega, by bv_omega⟩
      intro hc
      have : 8 * sc' + i < 8 * sc ∨ 8 * sc + 8 ≤ 8 * sc' + i := by omega
      bv_omega
  · by_cases he : sc' = sc
    · subst he; exact hU0
    · rw [hU sc' hsc' he]
      refine btr hrw' hrd ?_ (c13 sc' hsc')
      intro i hi
      simp only [len_leBytes64] at hi
      simp only [CK, HeapStatic, InRange, uAd, aAd, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
      refine ⟨by bv_omega, ?_, by bv_omega, by bv_omega, by bv_omega⟩
      intro hc
      have : 8 * sc' + i < 8 * sc ∨ 8 * sc + 8 ≤ 8 * sc' + i := by omega
      bv_omega
  · simp only [List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    rw [← add0]
    exact ⟨rwC _ (by omega), hT1 i hi⟩
  · simp only [List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    rw [← add0]
    exact ⟨rwC _ (by omega), hT2 i hi⟩
  · simp only [List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    rw [← add0]
    exact ⟨rwC 0x390 (by omega), hT3⟩
  · simp only [List.length_replicate] at hj
    have e : mallocCtxAddr + 0x391#64 + BitVec.ofNat 64 j = mallocCtxAddr + BitVec.ofNat 64 (0x391 + j) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp
    refine ⟨by rw [e]; exact rwC _ (by omega), ?_⟩
    rw [hT4 j hj, List.getElem_replicate]
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [CK, HeapStatic, InRange, uAd, aAd, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF15
/-!
# q851 `alloc_slot` (prover TD): `CtxRep` of the final memory

- `FinCtx.wgS`: a `ctx` byte `mGF` stores to is in `usage[sc]`, `active[sc]` or `mmap_counter`;
- `FinCtx.rdQ`: other `HeapStatic` bytes read as in `mq`; `FinCtx.rdK`: off the tail, as in `U`;
- **`FinCtx.ctxF`**: `CtxRep T'.mem (clS w'.st gid idx)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (clS clG)

theorem tailOK {sc : Nat} (hsc : sc < 48) {o : Nat} (h1 : 0x350 ≤ o) (h2 : o < 0x398) :
    HeapStatic (mallocCtxAddr + BitVec.ofNat 64 o) ∧ ¬ InRange (uAd sc) 8 (mallocCtxAddr + BitVec.ofNat 64 o) ∧
      ¬ InRange (aAd sc) 8 (mallocCtxAddr + BitVec.ofNat 64 o) ∧
      ¬ InRange (mallocCtxAddr + 0x0c#64) 4 (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have t := tadr o (by omega)
  refine ⟨Or.inl ?_, ?_, ?_, ?_⟩ <;> unfold InRange
  · rw [t, tCtx]; omega
  · rw [t, tUAd _ hsc]; omega
  · rw [t, tAAd _ hsc]; omega
  · rw [t, tC0c]; omega

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.wgS (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) {a : BitVec 64}
    (hs : HeapStatic a) (hg : WG ((U false).regs.read 0) x p.sc a) :
    InRange (uAd p.sc) 8 a ∨ InRange (aAd p.sc) 8 a ∨ InRange (mallocCtxAddr + 0x0c#64) 4 a := by
  have hsc := C.sc48
  have h40 := C.mA40
  have h4 := C.len4096 A
  rcases hg with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exfalso
    have hm : InRange ((U false).regs.read 0) 40 ((U false).regs.read 0 + BitVec.ofNat 64 j) := by
      unfold InRange; rw [toNat_addc _ _ (by omega)]; omega
    have hma := Q812AM3.slot_meta C.si C.slotA hm
    exact ((C.mbU false).2.1.1 _ (Or.inr (Or.inl hma))).2.2.2 (heapStatic_image hs)
  · exact absurd (heapStatic_image hs) (C.nimg (C.hx16 A (by omega)))
  · left; unfold InRange; rw [toNat_addc _ _ (by rw [tUAd _ hsc]; omega), tUAd _ hsc]; omega
  · right; left; unfold InRange; rw [toNat_addc _ _ (by rw [tAAd _ hsc]; omega), tAAd _ hsc]; omega
  · right; right; simp only [InRange, BitVec.toNat_add, BitVec.toNat_ofNat, mallocCtxAddr]; omega

theorem FinCtx.rdQ (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (hs : HeapStatic a) (h1 : ¬ InRange (uAd p.sc) 8 a) (h2 : ¬ InRange (aAd p.sc) 8 a)
    (h3 : ¬ InRange (mallocCtxAddr + 0x0c#64) 4 a) :
    (FM p U c len cn u M x b).read8 a = (mq b).read8 a := by
  have hi := heapStatic_image hs
  have hn : ¬ (a - x).toNat < pageAlignUp len.toNat := fun hn => C.nimg hn hi
  have hw : ¬ Win (aB (s false).sp) 0x40 a := fun hw => (C.winO b hw).2 hi
  have hg : ¬ WG ((U false).regs.read 0) x p.sc a := fun hg => by
    rcases C.wgS A hs hg with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  have z := Q812AM3.mapZ_out (m := (Y b).mem) hn
  rw [(C.wgF A b).rd a hg, (C.W2 b).rd a hw, z.2.2, (C.W1 b).rd a hw]

theorem FinCtx.rdK (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (h : CK p.sc a) : (FM p U c len cn u M x b).read8 a = (U b).mem.read8 a := by
  obtain ⟨hs, h1, h2, h3, h4⟩ := h
  rw [C.rdQ A b hs h1 h2 h3]
  have hc : a.toNat < 16847384 + 0x350 ∨ 16847384 + 0x398 ≤ a.toNat := by
    have hs' := hs
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at hs' h4
    bv_omega
  rcases hc with hc | hc
  · exact C.mql b a hc
  · exact (C.mqi b a).2.2 (Or.inr hc)

theorem FinCtx.ctxF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) (gid idx : Nat) :
    CtxRep T'.mem (clS (mfSt w.st ((U false).regs.read 0) x p.sc c len) gid idx) := by
  have hsc := C.sc48
  have hsi := C.si
  have hlt : ∀ y ∈ w.st.groups, y.groupId < w.st.nextGroupId := fun y hy => (si_wf hsi y hy).1
  have tl : ∀ o, 0x350 ≤ o → o < 0x398 → (FM p U c len cn u M x b).read8 (mallocCtxAddr + BitVec.ofNat 64 o) =
      (mq b).read8 (mallocCtxAddr + BitVec.ofNat 64 o) := fun o h1 h2 => by
    obtain ⟨q1, q2, q3, q4⟩ := tailOK hsc h1 h2
    exact C.rdQ A b q1 q2 q3 q4
  rw [hT]
  refine ctx_fin hsc (fun a _ h => C.rwK A b h) (fun a h => C.rdK A b h) (C.ctxU b) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun sc' h1 h2 => ahm_mf_ne hsi h2 h1 gid idx) (fun sc' h1 h2 => ?_) ?_ (C.huF A b) (C.hcF A b)
    (fun i hi => by rw [tl _ (by omega) (by omega), C.qUs b hi]; rfl)
    (fun i hi => by rw [tl _ (by omega) (by omega), C.qBn b hi]; rfl)
    (by rw [show mallocCtxAddr + 0x390#64 = mallocCtxAddr + BitVec.ofNat 64 0x390 from rfl,
      tl _ (by omega) (by omega)]; exact C.qSq b)
    (fun i hi => by
      have e : mallocCtxAddr + 0x391#64 + BitVec.ofNat 64 i = mallocCtxAddr + BitVec.ofNat 64 (0x391 + i) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp
      rw [e, tl _ (by omega) (by omega), ← e]; exact C.qPad b hi)
  · show (w.st.usageByClass.set p.sc _).getD sc' 0#64 = _
    simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h2]
  · rw [ahm_mf_sc hsi.2.2.2.2.2.1 hsc hlt]; exact C.haF A b

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF16
/-!
# q851 `alloc_slot` (prover TD): the values of the new group's `meta` fields

- `v_c2`, `v_avM`, `v_frM`: `cnt - 1`, the claimed `avail_mask`, `freed_mask` (`decide` over the bounded
  ranges);
- **`vhi`**, **`vlo`**: bit by bit, the flags word `packMetaFlags l true sc mp` is the `bfi`'d word's top
  48 bits and the `strh`'d low half;
- **`u64_split`**: a 64-bit word from its low 2 bytes and its top 6 bytes.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

theorem v_c2 : ∀ c, c < 33 → 1 ≤ c → sub1V (BitVec.ofNat 64 c) = BitVec.ofNat 64 (c - 1) := by decide

theorem v_avM : ∀ ai, ai < 32 →
    (sub1V (avV (BitVec.ofNat 64 ai))).truncate 32 = BitVec.ofNat 32 (2 ^ (ai + 1) - 1) &&& ~~~(1#32 <<< 0) := by
  decide

theorem v_frM : ∀ l, l < 32 → ∀ ai, ai ≤ l →
    (frV (BitVec.ofNat 64 ai) (BitVec.ofNat 64 l)).truncate 32 = MPT.frM ai l := by
  decide

theorem tb_lt {n j : Nat} (h : n < 2 ^ j) : n.testBit j = false := Nat.testBit_lt_two_pow h

theorem ge_ofNat {w : Nat} (n i : Nat) (h : i < w) : (BitVec.ofNat w n)[i] = n.testBit i := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; simp [h]
theorem vhi {y len : BitVec 64} {l sc mp : Nat} (hl : len.toNat = mp * 4096) (hl32 : l < 32) (hsc : sc < 48)
    {j : Nat} (h1 : 16 ≤ j) (h2 : j < 64) :
    (packMetaFlags l true sc mp).getLsbD j = (x3aV y len).getLsbD j := by
  have hlen : len = BitVec.ofNat 64 (mp * 4096) := by
    apply BitVec.eq_of_toNat_eq; rw [hl]; simp; omega
  subst hlen
  simp only [packMetaFlags, x3aV, pgV, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, if_true]
  simp [h2]
  have p5 : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have p6 : 2 ^ 6 ≤ 2 ^ (j - 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have p12 : 2 ^ 12 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have a1 : (l % 32).testBit j = false := tb_lt (by have := Nat.mod_lt l (show 32 > 0 by decide); omega)
  have a2 : Nat.testBit 32 j = false := tb_lt (by omega)
  have a3 : (sc % 64).testBit (j - 6) = false := tb_lt (by have := Nat.mod_lt sc (show 64 > 0 by decide); omega)
  have a4 : Nat.testBit 4095 j = false := tb_lt (by omega)
  have a5 : Nat.testBit 4503599627370495 (j - 12) = true := by
    rw [show (4503599627370495 : Nat) = 2 ^ 52 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp; omega
  have a6 : (mp * 4096).testBit (12 + (j - 12)) = mp.testBit (j - 12) := by
    rw [show (4096 : Nat) = 2 ^ 12 by rfl, Nat.testBit_mul_two_pow]; simp
  rw [a1, a2, a3, a4, a5, a6]
  have b1 : decide (j < 12) = false := by simp; omega
  have b2 : decide (j - 12 < 64) = true := by simp; omega
  have b3 : decide (12 + (j - 12) < 64) = true := by simp; omega
  simp only [b1, b2, b3, Bool.not_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.and_false, Bool.or_false]
theorem vlo {y len : BitVec 64} {l sc mp : Nat} (hl : len.toNat = mp * 4096) (hl32 : l < 32) (hsc : sc < 48)
    {j : Nat} (h2 : j < 16) :
    (packMetaFlags l true sc mp).getLsbD j =
      ((w2V sc (BitVec.ofNat 64 l) (BitVec.setWidth 16 (x3aV y len))).truncate 16).getLsbD j := by
  have hlen : len = BitVec.ofNat 64 (mp * 4096) := by
    apply BitVec.eq_of_toNat_eq; rw [hl]; simp; omega
  subst hlen
  unfold packMetaFlags; rw [Nat.mod_eq_of_lt hl32, Nat.mod_eq_of_lt (show sc < 64 by omega)]
  have l5 : ∀ i, 5 ≤ i → l.testBit i = false := fun i hi =>
    tb_lt (by have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi; omega)
  have s6 : ∀ i, 6 ≤ i → sc.testBit i = false := fun i hi =>
    tb_lt (by have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi; omega)
  have a6 : ∀ i, (mp * 4096).testBit i = (decide (12 ≤ i) && mp.testBit (i - 12)) := fun i => by
    rw [show (4096 : Nat) = 2 ^ 12 by rfl, Nat.testBit_mul_two_pow]
  have hd : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
      j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (config := { decide := true }) [packMetaFlags, w2V, orr0, orrL6, orr32, and32, x3aV, pgV, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth, a6,
    l5, s6, ge_ofNat] <;> simp [Nat.testBit_eq_decide_div_mod_eq]

theorem byte_eq {w w' : Nat} {V : BitVec w} {W : BitVec w'} {o : Nat}
    (h : ∀ k, k < 8 → V.getLsbD (o + k) = W.getLsbD (o + k)) : V.extractLsb' o 8 = W.extractLsb' o 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact h i hi

theorem u64_split {m : Memory} {a V hv : BitVec 64} {lo : BitVec 16}
    (hlo : BytesAt m a (leBytes16 lo))
    (hhi : BytesAt m (a + 2#64) ((leBytes64 hv).drop 2))
    (h1 : ∀ j, j < 16 → V.getLsbD j = lo.getLsbD j)
    (h2 : ∀ j, 16 ≤ j → j < 64 → V.getLsbD j = hv.getLsbD j) : U64At m a V := by
  intro i hi
  simp only [leBytes64, List.length_cons, List.length_nil] at hi
  have e : ∀ j, 2 ≤ j → a + BitVec.ofNat 64 j = a + 2#64 + BitVec.ofNat 64 (j - 2) := fun j hj => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  by_cases hl2 : i < 2
  · have hd : i = 0 ∨ i = 1 := by omega
    rcases hd with rfl | rfl
    · obtain ⟨r1, r2⟩ := hlo 0 (by simp [leBytes16])
      exact ⟨r1, by rw [r2]; exact (byte_eq fun k hk => (h1 _ (by omega)).symm)⟩
    · obtain ⟨r1, r2⟩ := hlo 1 (by simp [leBytes16])
      exact ⟨r1, by rw [r2]; exact (byte_eq fun k hk => (h1 _ (by omega)).symm)⟩
  · rw [e i (by omega)]
    obtain ⟨r1, r2⟩ := hhi (i - 2) (by simp [leBytes64]; omega)
    refine ⟨r1, ?_⟩
    rw [r2]
    have hd : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [leBytes64, List.drop_succ_cons, List.drop_zero]
      exact (byte_eq fun k hk => (h2 _ (by omega) (by omega)).symm)

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF17
/-!
# q851 `alloc_slot` (prover TD): the separation facts of the new group's stores

- `tAx`: TB's slot address `tA (x - 12) 16 0 e` is `x + e` (the new group's header at `x`);
- **`FinCtx.chI`**: `CH (mA2 (M b) ..) (x - 12) 16 0 0 mA sc`, so TB's `ch_*` lemmas apply;
- `ch_flags_hi'`: `ch_flags_hi` for arbitrary top bytes; `FinCtx.hiM2`: alloc_group's `bfi`'d flags
  word's top 6 bytes in `mA2 (M b) ..`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (GF tA tA_add enM rw_wS rd_wS_ne)

theorem tAx (x : BitVec 64) (e : Nat) : tA (x - 12#64) 16 0 e = x + BitVec.ofNat 64 e := by
  unfold tA
  rw [show 12 + 0 * 16 + e = 12 + e by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  exact BitVec.sub_add_cancel x 12#64

section
variable {M2 : Memory} {G : BitVec 64} {Z idx o : Nat} {mA : BitVec 64} {sc : Nat}
  {u x28 a1 c2 : BitVec 64} {hb : BitVec 8} {H : BitVec 16}

set_option maxHeartbeats 2000000 in
theorem ch_flags_hi' (C : CH M2 G Z idx o mA sc) {bs : List (BitVec 8)} (hl : bs.length = 6)
    (h : BytesAt M2 (mA + 34#64) bs) :
    BytesAt (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (mA + 34#64) bs := by
  have ho := C.ho
  unfold mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  · exact h
  all_goals
    intro i hi j hj
    rw [hl] at hi
    try simp only [MemWidth.bytes] at hj
    try simp only [addk, tA_add]
    first
      | exact mm_ne' mA (by omega) (by omega) (by omega)
      | exact C.MS _ (by omega) _ (by omega)
      | exact (C.MS _ (by omega) _ (by omega)).symm
      | exact C.MA _ (by omega) _ (by omega)
      | exact C.MU _ (by omega) _ (by omega)
      | exact fun h => C.AS _ (by omega) _ (by omega) h.symm
      | exact fun h => C.US _ (by omega) _ (by omega) h.symm
      | exact tA_ne G (by omega) (by omega) (by omega) C.hZ
end

theorem bytes_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs) (k : Nat) :
    BytesAt m (a + BitVec.ofNat 64 k) (bs.drop k) := fun i hi => by
  simp only [List.length_drop] at hi
  have := h (k + i) (by omega)
  rw [addk, List.getElem_drop]; exact this

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.chI (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    CH (mA2 (M b) ((U false).regs.read 0) len (cn b)) (x - 12#64) 16 0 0 ((U false).regs.read 0) p.sc := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := C.sepF A
  have h4 := C.len4096 A
  refine ⟨by decide, by omega, fun e he => ?_, fun i hi => ?_, fun e he j hj => ?_, fun e he j hj => ?_,
    fun e he j hj => ?_, fun j hj i hi => ?_, fun j hj i hi => ?_⟩
  · rw [tAx]
    have hd := C.hx16 A (i := e) (by omega)
    unfold mA2
    exact rw_wS _ _ _ (rw_wS _ _ _ ((C.W2 b).isRw (Q812CI.mz_new hd (C.unY b hd)).2.1))
  · unfold mA2
    exact rw_wS _ _ _ (rw_wS _ _ _ (trR (C.W1 b) (C.W2 b) (C.mfc.hrA b i hi)))
  · rw [tAx]; refine ne_tn ?_
    rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)]; omega
  · rw [tAx]; refine ne_tn ?_
    rw [toNat_addc (uAd p.sc) _ (by rw [tUAd _ s1]; omega), tUAd _ s1, toNat_addc _ _ (by omega)]; omega
  · rw [tAx]; refine ne_tn ?_
    rw [toNat_addc (aAd p.sc) _ (by rw [tAAd _ s1]; omega), tAAd _ s1, toNat_addc _ _ (by omega)]; omega
  · refine ne_tn ?_
    rw [toNat_addc (uAd p.sc) _ (by rw [tUAd _ s1]; omega), tUAd _ s1, toNat_addc _ _ (by omega)]; omega
  · refine ne_tn ?_
    rw [toNat_addc (aAd p.sc) _ (by rw [tAAd _ s1]; omega), tAAd _ s1, toNat_addc _ _ (by omega)]; omega

/-- The top 6 bytes of the `bfi`'d flags word in `mA2 (M b) ..`. -/
theorem FinCtx.hiM2 (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    BytesAt (mA2 (M b) ((U false).regs.read 0) len (cn b)) ((U false).regs.read 0 + 34#64)
      ((leBytes64 (x3aV ((M b).read64 ((U false).regs.read 0 + 0x20#64)) len)).drop 2) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := C.sepF A
  have hr : Q772.RwN (M b) ((U false).regs.read 0 + 0x20#64) 8 := fun i hi => by
    have := trR (C.W1 b) (C.W2 b) (C.mfc.hrA b (0x20 + i) (by omega))
    rwa [← addk] at this
  have w := u64At_w64 (v := x3aV ((M b).read64 ((U false).regs.read 0 + 0x20#64)) len) hr
  have w2 := bytes_drop w 2
  rw [show (U false).regs.read 0 + 0x20#64 + BitVec.ofNat 64 2 = (U false).regs.read 0 + 34#64 by
    rw [addk]] at w2
  unfold mA2
  refine kp (n := 6) (k := 4) .W32 _ _ w2 (by simp [leBytes64]) rfl ?_ (by rw [tC0c]; omega) ?_
  · rw [toNat_addc _ _ (by omega)]; omega
  · rw [toNat_addc _ _ (by omega), tC0c]; omega

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF18
/-!
# q851 `alloc_slot` (prover TD): the new group's `meta` and header in the final memory

From TB's `ch_*` lemmas through `FinCtx.chI`, with the values of `MF16`:
**`fPrev`**, **`fNext`**, **`fMem`**, **`fHdr`**, **`fAv`** (claimed `avail_mask`), **`fFr`**
(`freed_mask`), **`fHb`** (`active_idx` in the header byte), **`fFl`** (the flags word), **`f12`**
(the byte before slot 0 stays `0`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (GF tA tA_add enM rw_wS rd_wS_ne)

section
variable {M2 : Memory} {G : BitVec 64} {Z idx o : Nat} {mA : BitVec 64} {sc : Nat}
  {u x28 a1 c2 : BitVec 64} {hb : BitVec 8} {H : BitVec 16}

set_option maxHeartbeats 2000000 in
/-- Header bytes past the stored ones are kept. -/
theorem ch_k (C : CH M2 G Z idx o mA sc) {e : Nat} {bs : List (BitVec 8)} (he : o + 9 ≤ e)
    (hz : e + bs.length ≤ Z) (h : BytesAt M2 (tA G Z idx e) bs) :
    BytesAt (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (tA G Z idx e) bs := by
  have ho := C.ho
  unfold mC mB mB6
  apply bytes_wS
  apply bytes_w64
  apply bytes_w64
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  apply bytes_wS
  · exact h
  all_goals
    intro i hi j hj
    try simp only [MemWidth.bytes] at hj
    try simp only [addk, tA_add]
    first
      | exact mm_ne' mA (by omega) (by omega) (by omega)
      | exact C.MS _ (by omega) _ (by omega)
      | exact (C.MS _ (by omega) _ (by omega)).symm
      | exact C.MA _ (by omega) _ (by omega)
      | exact C.MU _ (by omega) _ (by omega)
      | exact fun h => C.AS _ (by omega) _ (by omega) h.symm
      | exact fun h => C.US _ (by omega) _ (by omega) h.symm
      | exact tA_ne G (by omega) (by omega) (by omega) C.hZ
end

theorem ai_of (sc c : Nat) : aiV (sizeClassUnits sc * 16) c = BitVec.ofNat 64 (aiN sc c) := by
  unfold aiN; simp

theorem fm_eq {p : MArgs} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
    {u : Bool → BitVec 64} {M : Bool → Memory} {x : BitVec 64} (b : Bool) :
    FM p U c len cn u M x b = mC (mB (mA2 (M b) ((U false).regs.read 0) len (cn b)) ((U false).regs.read 0) x p.sc
      (u b) (sxtwV (BitVec.ofNat 64 c)) (aiV (sizeClassUnits p.sc * 16) c) (sub1V (BitVec.ofNat 64 c)) 0#8
      (hHV (M b) ((U false).regs.read 0) len)) ((U false).regs.read 0) p.sc := rfl

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

set_option maxHeartbeats 2000000 in
theorem FinCtx.fPrev (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U64At (FM p U c len cn u M x b) ((U false).regs.read 0) ((U false).regs.read 0) := by
  rw [fm_eq]
  have h0 := C.chI A b
  have h := ch_prev h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c)) (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
  rw [tAx, ← add0] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem FinCtx.fNext (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U64At (FM p U c len cn u M x b) ((U false).regs.read 0 + 8#64) ((U false).regs.read 0) := by
  rw [fm_eq]
  have h0 := C.chI A b
  have h := ch_next h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c)) (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
  rw [tAx, ← add0] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem FinCtx.fMem (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U64At (FM p U c len cn u M x b) ((U false).regs.read 0 + 16#64) x := by
  rw [fm_eq]
  have h0 := C.chI A b
  have h := ch_mem h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c)) (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
  rw [tAx, ← add0] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem FinCtx.fHdr (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U64At (FM p U c len cn u M x b) x ((U false).regs.read 0) := by
  rw [fm_eq]
  have h0 := C.chI A b
  have h := ch_hdr h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c)) (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
  rw [tAx, ← add0] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem FinCtx.fAv (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U32At (FM p U c len cn u M x b) ((U false).regs.read 0 + 24#64)
      (BitVec.ofNat 32 (2 ^ (aiN p.sc c + 1) - 1) &&& ~~~(1#32 <<< 0)) := by
  rw [fm_eq]
  have h0 := C.chI A b
  have h := ch_avail h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c)) (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
  have := A.hai; have := A.c32
  rw [tAx, ← add0] at h
  rw [show BitVec.ofNat 32 (2 ^ (aiN p.sc c + 1) - 1) &&& ~~~(1#32 <<< 0) =
    (sub1V (avV (aiV (sizeClassUnits p.sc * 16) c))).truncate 32 by rw [ai_of, v_avM _ (by omega)]]
  exact h

set_option maxHeartbeats 2000000 in
theorem FinCtx.fFr (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U32At (FM p U c len cn u M x b) ((U false).regs.read 0 + 28#64) (MPT.frM (aiN p.sc c) (c - 1)) := by
  rw [fm_eq]
  have h0 := C.chI A b
  have h := ch_freed h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c)) (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
  have := A.hai; have := A.c32; have := A.c1
  rw [tAx, ← add0] at h
  rw [show MPT.frM (aiN p.sc c) (c - 1) = (frV (aiV (sizeClassUnits p.sc * 16) c) (sub1V (BitVec.ofNat 64 c))).truncate 32 by
    rw [ai_of, v_c2 c (by omega) (by omega), v_frM _ (by omega) _ (by omega)]]
  exact h

set_option maxHeartbeats 2000000 in
theorem FinCtx.fHb (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    (FM p U c len cn u M x b).read8 (x + 8#64) &&& 0x1f#8 = BitVec.ofNat 8 (aiN p.sc c % 32) := by
  rw [fm_eq]
  have h0 := C.chI A b
  have h := ch_hb h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c)) (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
  have := A.hai; have := A.c32
  rw [tAx, ← add0] at h
  have h0 := (h 0 (by simp)).2
  rw [← add0] at h0
  rw [h0]
  show (hdV 0#8 (aiV (sizeClassUnits p.sc * 16) c)).truncate 8 &&& 0x1f#8 = _
  unfold hdV
  rw [v_hd, ai_of, v_hd5 _ (by omega)]

set_option maxHeartbeats 2000000 in
theorem FinCtx.fFl (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    U64At (FM p U c len cn u M x b) ((U false).regs.read 0 + 32#64)
      (packMetaFlags (c - 1) true p.sc (len.toNat / 4096)) := by
  rw [fm_eq]
  have h0 := C.chI A b
  have hlo := ch_flags_lo h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c))
    (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
  have hhi := ch_flags_hi' h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c))
    (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
    (by simp [leBytes64]) (C.hiM2 A b)
  have := A.c32; have := A.c1
  have hl := A.hlen
  have hsc := C.sc48
  rw [tAx, ← add0] at hlo hhi
  have e2 : sub1V (BitVec.ofNat 64 c) = BitVec.ofNat 64 (c - 1) := v_c2 c (by omega) (by omega)
  refine u64_split hlo (by rw [show (U false).regs.read 0 + 32#64 + 2#64 = (U false).regs.read 0 + 34#64 by
      rw [BitVec.add_assoc]; rfl]; exact hhi)
    (fun j hj => by rw [e2]; exact vlo (by omega) (by omega) hsc hj) (fun j h1 h2 => vhi (by omega) (by omega) hsc h1 h2)

set_option maxHeartbeats 2000000 in
theorem FinCtx.f12 (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    BytesAt (FM p U c len cn u M x b) (x + 12#64) [0#8] := by
  rw [fm_eq]
  have h0 := C.chI A b
  have h4 := C.len4096 A
  have hd := C.hx16 A (i := 12) (by omega)
  have hM : BytesAt (mA2 (M b) ((U false).regs.read 0) len (cn b)) (tA (x - 12#64) 16 0 12) [0#8] := by
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    rw [tAx, ← add0]
    obtain ⟨z1, z2, z3, z4⟩ := Q812CI.mz_new hd (C.unY b hd)
    have hw : ¬ Win (aB (s false).sp) 0x40 (x + BitVec.ofNat 64 12) := fun hw => C.winM hw hd
    refine ⟨?_, ?_⟩
    · unfold mA2; exact rw_wS _ _ _ (rw_wS _ _ _ ((C.W2 b).isRw z2))
    · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := C.sepF A
      unfold mA2
      rw [rd_wS_ne _ _ _ _ (fun j hj => ne_tn (by
            simp only [MemWidth.bytes] at hj
            rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by rw [tC0c]; omega), tC0c]; omega)),
        rd_wS_ne _ _ _ _ (fun j hj => ne_tn (by
            simp only [MemWidth.bytes] at hj
            rw [toNat_addc _ _ (by omega), addk, toNat_addc _ _ (by omega)]; omega)),
        (C.W2 b).rd _ hw, z1]
      rfl
  have h := ch_k h0 (u := u b) (x28 := sxtwV (BitVec.ofNat 64 c)) (a1 := aiV (sizeClassUnits p.sc * 16) c)
    (c2 := sub1V (BitVec.ofNat 64 c)) (hb := 0#8) (H := hHV (M b) ((U false).regs.read 0) len)
    (by omega) (by simp) hM
  rw [tAx, tAx, ← add0] at h
  exact h

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF19
/-!
# q851 `alloc_slot` (prover TD): `GroupRep` of the claimed new group

- `gC`: the new group with slot 0 claimed (`clG nid 0 gN`, `clG_new`);
- `FinCtx.rwN`: the new mapping is read-write at the end;
- **`FinCtx.groupNew`**: `GroupRep (FM ..) (gC ..)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (clS clG)

theorem clG_new (p : MArgs) (w : MOut) (mA x : BitVec 64) (c : Nat) (len : BitVec 64) :
    clG w.st.nextGroupId 0 (gN p w mA x c len) = gC p w mA x c len := by
  unfold clG; rw [if_pos (show (gN p w mA x c len).groupId = w.st.nextGroupId from rfl)]; rfl

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.rwN (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {i : Nat} (hi : i < len.toNat / 4096 * 4096) : IsRw (FM p U c len cn u M x b) (x + BitVec.ofNat 64 i) := by
  obtain ⟨x1, x2, x3, hp⟩ := C.xgeo A
  have hl := A.hlen
  exact (C.newF A b (C.hx16 A (by rw [hp]; omega))).1

theorem FinCtx.zB (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {i : Nat} (h1 : 16 ≤ i) (h2 : i < len.toNat / 4096 * 4096) :
    BytesAt (FM p U c len cn u M x b) (x + BitVec.ofNat 64 i) [0#8] := fun j hj => by
  simp only [List.length_cons, List.length_nil] at hj
  obtain rfl : j = 0 := by omega
  rw [← add0]
  exact ⟨C.rwN A b h2, C.zeroF A b h1 h2⟩

theorem sub4 (x : BitVec 64) (k : Nat) : x + BitVec.ofNat 64 (16 + k) - 4#64 = x + BitVec.ofNat 64 (12 + k) := by
  rw [show 16 + k = (12 + k) + 4 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

theorem FinCtx.groupNew (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool) :
    GroupRep (FM p U c len cn u M x b) (gC p w ((U false).regs.read 0) x c len) := by
  have hl := A.hlen
  have hmp := A.hmp
  have hfit := A.hfit
  have hreq := A.hreq
  have c1 := A.c1
  refine ⟨C.fPrev A b, C.fNext A b, C.fMem A b, C.fAv A b, C.fFr A b, C.fFl A b, C.fHdr A b,
    ?_, C.fHb A b, fun i hi => ?_, fun idx hidx => ?_, fun _ => ⟨?_, fun i hi => C.rwN A b hi⟩,
    fun h => absurd h (by show ¬ len.toNat / 4096 = 0; omega)⟩
  · exact C.rwN A b (i := 8) (by omega)
  · rw [addk]; exact C.rwN A b (by omega)
  · have hs : (gC p w ((U false).regs.read 0) x c len).slots = List.replicate (c - 1 + 1) (SlotStatus.free none) := rfl
    have hidx' : idx < c - 1 + 1 := by rw [hs] at hidx; simpa using hidx
    simp only [hs, List.getElem_replicate]
    show BytesAt _ (x + BitVec.ofNat 64 (16 + idx * groupStride p.sc (c - 1) (len.toNat / 4096)) - 4#64) [0#8]
    rw [sub4]
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · rw [show 12 + 0 * groupStride p.sc (c - 1) (len.toNat / 4096) = 12 by omega]; exact C.f12 A b
    · have : groupStride p.sc (c - 1) (len.toNat / 4096) ≤ idx * groupStride p.sc (c - 1) (len.toNat / 4096) :=
        Nat.le_mul_of_pos_left _ hpos
      have : idx * groupStride p.sc (c - 1) (len.toNat / 4096) + groupStride p.sc (c - 1) (len.toNat / 4096) ≤
          (c - 1 + 1) * groupStride p.sc (c - 1) (len.toNat / 4096) := by
        rw [Nat.add_mul]; simp; exact Nat.mul_le_mul_right _ (by omega)
      exact C.zB A b (by omega) (by omega)
  · show BytesAt _ (x + BitVec.ofNat 64 (12 + (c - 1 + 1) * groupStride p.sc (c - 1) (len.toNat / 4096))) [0#8]
    have : groupStride p.sc (c - 1) (len.toNat / 4096) ≤ (c - 1 + 1) * groupStride p.sc (c - 1) (len.toNat / 4096) :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact C.zB A b (by omega) (by omega)

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF20
/-!
# q851 `alloc_slot` (prover TD): `MRep` and `MSep` of the final state

- `FinCtx.regU`: alloc_meta's output's regions are mapped at its return; `FinCtx.newU`: the new
  mapping is not;
- **`FinCtx.mrepF`**: `MRep T' (clS w'.st nid 0)`;
- **`FinCtx.msepF`**: `MSep env w'.st w.rs`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (clS clG)

theorem clG_old {gid : Nat} {g : GroupDesc} (h : g.groupId ≠ gid) : clG gid 0 g = g := by
  unfold clG; rw [if_neg h]

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.regU (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (b : Bool) {a : BitVec 64}
    (h : InMRegion w.st w.rs a) : ((U b).mem.perm a).isSome := by
  have hB := C.mbU b
  rcases h with ht | ⟨ma, hma, hr⟩ | h | h
  · exact rwSome (Q812AM3.top_rw hB.1.2.2.2.1 ht)
  · obtain ⟨e, hlt⟩ := Q812AM3.inRange_off hr
    have := (hB.1.2.1 ma hma).1 _ hlt
    rw [← e] at this; exact rwSome this
  · exact hB.2.2.2.2.2.2.2.2.1 a (Or.inl h)
  · exact hB.2.2.2.2.2.2.2.2.1 a (Or.inr h)

theorem FinCtx.newU (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {a : BitVec 64} (h : InRange x (len.toNat / 4096 * 4096) a) : (U b).mem.perm a = none :=
  C.unU b ((C.inN A).1 h)

theorem FinCtx.newReg (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len)
    {a : BitVec 64} (h : InRange x (len.toNat / 4096 * 4096) a) : ¬ InMRegion w.st w.rs a := fun hr => by
  have := C.regU false hr
  rw [C.newU A false h] at this; cases this

theorem FinCtx.mrepF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) (hos : T'.os = (k (Y b)).os) :
    MRep T' (clS (mfSt w.st ((U false).regs.read 0) x p.sc c len) w.st.nextGroupId 0) := by
  have hsi := C.si
  refine ⟨C.ctxF A b hT _ _, C.metaRep A b hT, C.freeRep A b hT, fun g hg => ?_, C.availP A b hT,
    C.brkF b hos⟩
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  rw [hT]
  rcases mem_mfSt hg' with hg' | rfl
  · rw [clG_old (Nat.ne_of_lt (si_wf hsi g' hg').1)]
    exact C.oldGroups A b g' hg'
  · rw [clG_new]; exact C.groupNew A b

theorem FinCtx.msepF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) :
    MSep env (mfSt w.st ((U false).regs.read 0) x p.sc c len) w.rs := by
  have S := (C.mbU false).2.1
  have hsi := C.si
  obtain ⟨x1, x2, x3, hp⟩ := C.xgeo A
  have hl := A.hlen
  have oth : ∀ a, InRange x (len.toNat / 4096 * 4096) a → ¬ env.others a := fun a h ho => by
    have := (C.mbU false).2.2.2.2.2.2.1 a ho
    rw [C.newU A false h] at this; cases this
  refine ⟨fun a ha => ?_, fun g1 h1 g2 h2 p1 p2 hne a r1 r2 => ?_, fun a ha => ?_, S.2.2.2.1, S.2.2.2.2.1,
    S.2.2.2.2.2.1, S.2.2.2.2.2.2.1, S.2.2.2.2.2.2.2⟩
  · rcases reg_mfSt ha with h | h
    · exact S.1 a h
    · unfold InRange at h
      refine ⟨by omega, by omega, oth a h, C.nimg ((C.inN A).1 h)⟩
  · rcases mem_mfSt h1 with h1 | rfl <;> rcases mem_mfSt h2 with h2 | rfl
    · exact S.2.1 g1 h1 g2 h2 p1 p2 hne a r1 r2
    · exact C.newReg A r2 (Or.inl ⟨g1, h1, p1, r1⟩)
    · exact C.newReg A r1 (Or.inl ⟨g2, h2, p2, r2⟩)
    · exact hne rfl
  · obtain ⟨g, hg, h0, hr⟩ := ha
    rcases mem_mfSt hg with hg | rfl
    · exact S.2.2.1 a ⟨g, hg, h0, hr⟩
    · exact ⟨fun h => C.newReg A hr (Or.inr (Or.inr (Or.inl h))),
        fun h => C.newReg A hr (Or.inr (Or.inr (Or.inr h)))⟩

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF21
/-!
# q851 `alloc_slot` (prover TD): `MBody` of the final state

- `ub_new`, `ub_mfSt`: the new group holds no user block;
- `ids_mfSt`, `claim_mf`: `claimSlot w'.st gPos 0 = clS w'.st nid 0`;
- **`FinCtx.mbodyF`**: `MBody env p.L (claimSlot w'.st gPos 0) w.rs p.fl T'`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (clS clG)

theorem fm_nil (F : SlotStatus × Nat → Option (BitVec 64 × Nat)) (hF : ∀ i, F (.free none, i) = none) :
    ∀ n k, ((List.replicate n (SlotStatus.free none)).zipIdx k).filterMap F = []
  | 0, _ => rfl
  | n + 1, k => by
    rw [List.replicate_succ, List.zipIdx_cons, List.filterMap_cons, hF]
    exact fm_nil F hF n (k + 1)

theorem ub_mfSt (st : MallocngState) (mA x : BitVec 64) (sc c : Nat) (len : BitVec 64) :
    userBlocks (mfSt st mA x sc c len) = userBlocks st := by
  unfold userBlocks
  show (st.groups ++ [MPT.gMp st.nextGroupId mA x sc (c - 1) (aiN sc c) (len.toNat / 4096)]).flatMap _ = _
  rw [List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (MPT.gMp st.nextGroupId mA x sc (c - 1) (aiN sc c) (len.toNat / 4096)).slots =
    List.replicate (c - 1 + 1) (SlotStatus.free none) from rfl, fm_nil _ (fun i => rfl), List.append_nil]

theorem ids_mfSt {st : MallocngState} (hsi : StateInv st) (mA x : BitVec 64) (sc c : Nat) (len : BitVec 64) :
    ((mfSt st mA x sc c len).groups.map GroupDesc.groupId).Nodup := by
  show ((st.groups ++ [MPT.gMp st.nextGroupId mA x sc (c - 1) (aiN sc c) (len.toNat / 4096)]).map
    GroupDesc.groupId).Nodup
  rw [List.map_append, List.nodup_append]
  refine ⟨si_ids hsi, by simp, ?_⟩
  intro a ha b hb
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
  subst hb
  exact Nat.ne_of_lt (si_wf hsi g hg).1

theorem claim_mf {st : MallocngState} (hsi : StateInv st) (mA x : BitVec 64) (sc c : Nat) (len : BitVec 64) :
    claimSlot (mfSt st mA x sc c len) st.groups.length 0 = clS (mfSt st mA x sc c len) st.nextGroupId 0 :=
  Q812CI.claim_eq (getG_mfSt st mA x sc c len) (ids_mfSt hsi mA x sc c len)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} {p : MArgs} {s : Bool → State}
  {X : MallocngState} {w : MOut} {U : Bool → State} {c : Nat} {len : BitVec 64} {cn : Bool → BitVec 32}
  {u : Bool → BitVec 64} {mq : Bool → Memory} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}

theorem FinCtx.mbodyF (C : FinCtx k env NI Q p s X w U c len cn u mq Y M x) (A : MArith p X c len) (b : Bool)
    {T' : State} (hT : T'.mem = FM p U c len cn u M x b) (hos : T'.os = (k (Y b)).os) :
    MBody env p.L (claimSlot (mfSt w.st ((U false).regs.read 0) x p.sc c len) w.st.groups.length 0)
      w.rs p.fl T' := by
  have hsi := C.si
  have hB := C.mbU b
  have hl := A.hlen
  have hmp := A.hmp
  rw [claim_mf hsi]
  refine Q812CI.mbody_cl.2 ⟨C.mrepF A b hT hos, C.msepF A, ?_, C.live A b hT, ?_, ?_, C.others A b hT,
    hB.2.2.2.2.2.2.2.1, ?_, ?_, ?_, C.libc3 A b hT, C.libc48 A b hT⟩
  · show p.L.Perm (userBlocks _); rw [ub_mfSt]; exact hB.2.2.1
  · intro h
    have : w.st.initDone = 0 := h
    rw [C.init] at this; cases this
  · intro g hg h0 i hi
    rcases mem_mfSt hg with hg | rfl
    · exact C.anonOld A b hT g hg h0 i hi
    · rw [hT]
      obtain ⟨x1, x2, x3, hp⟩ := C.xgeo A
      exact (C.newF A b (C.hx16 A (by rw [hp]; exact Nat.lt_of_lt_of_le hi (by
        show len.toNat / 4096 * 4096 ≤ len.toNat; omega)))).2.1
  · intro a ha
    have h1 := hB.2.2.2.2.2.2.2.2.1 a ha
    have hn : ¬ (a - x).toNat < pageAlignUp len.toNat := fun hn => by rw [C.unU b hn] at h1; cases h1
    rw [hT, (C.pvO A b hn).1]; exact h1
  · have h := hB.2.2.2.2.2.2.2.2.2.1
    show 101 * w.st.metaAreas.length = (w.st.groups ++ [_]).length + w.st.freeMetaRing.length +
      w.st.availMetaCount + p.fl.length
    simp only [List.length_append, List.length_singleton] at h ⊢
    omega
  · obtain ⟨hnd, hm⟩ := C.flight
    refine ⟨(List.nodup_append.1 hnd).1, fun m hm' => ?_⟩
    obtain ⟨q1, q2, q3⟩ := hm m (List.mem_append_left _ hm')
    refine ⟨q1, q2, fun hin => ?_⟩
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
    rcases mem_mfSt hg with hg | rfl
    · exact q3 (List.mem_map.2 ⟨g, hg, he⟩)
    · exact (List.nodup_append.1 hnd).2.2 m hm' _ (List.mem_singleton_self _) he.symm

end

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF22
/-!
# q851 `alloc_slot` (prover TD): the residual `GrpMFin4` from the new group's arithmetic

- **`MArithR`**: the residual left to prover TE: `MArith p X c len` from `GrpMH` and `GLen`;
- **`grpMFin4_of`**: `MArithR k env NI Q → GrpMFin4 k env NI Q`, witness `mfW`;
- **`allocSlot_v3_of_arith`**: `ml2_allocSlotOk_v3` from `MArithR` (via `allocSlot_v3_of`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812AS.VM.VX.MFin

theorem grpMFin4_of {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT} (hA : MArithR k env NI Q) :
    GrpMFin4 k env NI Q := by
  intro p s X w U H c len hL cn u mq hq Y M x W1 hYos hY W2
  have C : FinCtx k env NI Q p s X w U c len cn u mq Y M x := ⟨H, hL, hq, W1, hYos, hY, W2⟩
  have A := hA p s X w U H c len hL
  refine ⟨mfW p w ((U false).regs.read 0) x c len, rfl, C.ext, fun b => C.regNew A b,
    fun T' hm h0 hos habi b => ?_⟩
  exact ⟨C.sit A, C.anl A b (hm b), C.mbodyF A b (hm b) (hos b), C.mgrow A b (hm b) (hos b),
    C.claimOk A b (hm b)⟩

end Q812AS.VM.VX.MFin

namespace Q812AS

theorem allocSlot_v3_of_arith
    (hA : ∀ k, Arm64Ct.KernelOk k → ∀ env, VM.VX.MFin.MArithR k env V4.K.NIvK (QSX env)) :
    ASGoal :=
  allocSlot_dev29_q851l fun k hk env => VM.VX.MFin.grpMFin4_of (hA k hk env)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MA1
/-!
# q851 `alloc_slot` (prover TE): bounded-range facts for the mapped group's shape

- `ai_ok`, `ai0`: the active index `aiN sc c` is at most `c - 1`, and equals it for class `0`;
- `cnt_ok`: the count `cntOf sc u` is positive, and it is `1` with `size > 2032` only for `sc ≥ 27`
  (`cntOf_big` reduces every usage to `min u 128`);
- `units28`: a class with `size > 4080` has `sc ≥ 28`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812AS.MA

open Q812AS.VM.VX.MFin

theorem ai_ok : ∀ sc, sc < 48 → ∀ c, c ≤ 32 → 1 ≤ c → aiN sc c ≤ c - 1 := by
  decide +kernel

theorem ai0 : ∀ c, c ≤ 32 → 1 ≤ c → aiN 0 c = c - 1 := by
  decide +kernel

theorem cnt_ok : ∀ sc, sc < 48 → ∀ u, u ≤ 128 →
    1 ≤ cntOf sc u ∧ (cntOf sc u = 1 → 2032 < sizeClassUnits sc * 16 → 27 ≤ sc) := by
  decide +kernel

theorem sT_le : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → sT sc i ≤ 31 := by
  decide +kernel

theorem mT_le : ∀ sc, sc < 48 → mT sc ≤ 32 := by
  decide +kernel

theorem units28 : ∀ sc, sc < 48 → 4080 < sizeClassUnits sc * 16 → 28 ≤ sc := by
  decide

theorem units27 : sizeClassUnits 27 = 255 := by decide

theorem hvU_big (u n c : Nat) (h : 4 * c ≤ u) : hvU u n c = c := by
  cases n with
  | zero => rfl
  | succ n => simp only [hvU]; rw [if_neg (by omega)]

theorem cntOf_big (sc u : Nat) (hsc : sc < 48) (hu : 128 ≤ u) : cntOf sc u = cntOf sc 128 := by
  unfold cntOf
  split
  · rename_i h8
    have h0 := sT_le sc h8 0 (by decide)
    have h1 := sT_le sc h8 1 (by decide)
    unfold cS
    rw [if_pos (by omega), if_pos (by omega)]
  · have := mT_le sc hsc
    unfold cM
    rw [hvU_big u 6 _ (by omega), hvU_big 128 6 _ (by omega)]

theorem cntOf_ok (sc u : Nat) (hsc : sc < 48) :
    1 ≤ cntOf sc u ∧ (cntOf sc u = 1 → 2032 < sizeClassUnits sc * 16 → 27 ≤ sc) := by
  rcases Nat.lt_or_ge u 128 with h | h
  · exact cnt_ok sc hsc u (by omega)
  · rw [cntOf_big sc u hsc h]; exact cnt_ok sc hsc 128 (by omega)

/-- The count `c2` before reduction/trimming. -/
theorem c2_ok (sc u : Nat) (hsc : sc < 48) :
    1 ≤ c2 sc u ∧ (c2 sc u = 1 → 2032 < sizeClassUnits sc * 16 → 27 ≤ sc) := by
  obtain ⟨h1, h2⟩ := cntOf_ok sc u hsc
  unfold c2
  split
  · omega
  · exact ⟨h1, h2⟩

end Q812AS.MA
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MA2
/-!
# q851 `alloc_slot` (prover TE): `MArith` from the two length shapes

A new mapped group has either
- (`ShA`) `c` slots of the class stride with `len = round_up(size · c + 16, 4096)`, or
- (`ShB`) one slot with `len = round_up(req + 20, 4096)` and `len < size + 16` or `16384 ≤ len`.
`marith_of_sh`: either shape gives `MArith`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812AS.MA

open Q812AS.VM.VX.MFin

theorem gs_one (sc mp : Nat) (hsc : sc < 48) (hmp : 0 < mp) : groupStride sc 0 mp = mp * 4096 - 16 := by
  unfold groupStride; simp [hsc, hmp]

theorem gs_many (sc l mp : Nat) (hsc : sc < 48) (hl : l ≠ 0) : groupStride sc l mp = sizeClassUnits sc * 16 := by
  unfold groupStride; simp [hsc, hl, sizeClassStride, UNIT]

theorem scs_eq (sc : Nat) : sizeClassStride sc = sizeClassUnits sc * 16 := by
  simp [sizeClassStride, UNIT]

/-- One-slot groups (`c = 1`) with `len = mp · 4096`, `req + 20 ≤ len`, `sc ≥ 28` or `sc = 27 ∧ mp = 1`. -/
theorem marith_one {p : MArgs} {X : MallocngState} {len : BitVec 64} (mp : Nat) (hsc : p.sc < 48)
    (hm : len.toNat = mp * 4096) (hmp1 : 1 ≤ mp) (hmp2 : mp ≤ 264) (hrq : p.req + 20 ≤ mp * 4096)
    (hone : 28 ≤ p.sc ∨ (p.sc = 27 ∧ mp = 1)) : MArith p X 1 len := by
  have hd : len.toNat / 4096 = mp := by omega
  have hg : groupStride p.sc (1 - 1) mp = mp * 4096 - 16 := gs_one p.sc mp hsc (by omega)
  have h27 : 27 ≤ p.sc := by omega
  have e11 : (1 - 1 + 1 : Nat) = 1 := rfl
  refine ⟨Nat.le_refl _, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ai_ok p.sc hsc 1 (by decide) (Nat.le_refl _)
  · rw [hd]; omega
  · rw [hd]; omega
  · rw [hd]; omega
  · rw [hd, hg, e11, Nat.one_mul]; omega
  · rw [hd, hg, scs_eq]
    by_cases h : sizeClassUnits p.sc * 16 ≤ mp * 4096 - 16
    · exact Or.inl h
    · exact Or.inr ⟨hsc, rfl, by omega, by omega⟩
  · exact Or.inr rfl
  · intro h; omega
  · intro _; rw [hd]; omega
  · rw [hd, hg]; omega
  · rw [hd, hg]; omega
  · intro _; exact h27

theorem marith_A {p : MArgs} {X : MallocngState} {c : Nat} {len : BitVec 64} (hsc : p.sc < 48)
    (hreq : p.req + 4 ≤ sizeClassStride p.sc) (h : ShA p.sc c len.toNat) : MArith p X c len := by
  obtain ⟨c1, c32, hP, h1, hL⟩ := h
  have hu := Q812C.units_le p.sc hsc
  rw [scs_eq] at hreq
  have hS16 : sizeClassUnits p.sc * 16 ≤ 131056 := by omega
  generalize hS : sizeClassUnits p.sc * 16 = S at *
  rcases Nat.lt_or_ge 1 c with hc | hc
  · -- several slots
    have hl : c - 1 ≠ 0 := by omega
    have hg := gs_many p.sc (c - 1) (len.toNat / 4096) hsc hl
    rw [hS] at hg
    have hcS : (c - 1 + 1) * S = S * c := by rw [Nat.sub_add_cancel (by omega), Nat.mul_comm]
    generalize hQ : S * c = P at *
    have hSP : S ≤ P := by rw [← hQ]; exact Nat.le_mul_of_pos_right S (by omega)
    refine ⟨c1, c32, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ai_ok p.sc hsc c c32 c1
    · omega
    · omega
    · omega
    · rw [hg, hcS]; omega
    · rw [hg, scs_eq, hS]; exact Or.inl (Nat.le_refl _)
    · rw [hg, hcS]; exact Or.inl hP
    · intro h0; rw [h0, ai0 c c32 c1]
    · intro h; omega
    · rw [hg]; omega
    · rw [hg]; exact hreq
    · rw [hg, scs_eq, hS]; intro h; exact absurd (Nat.le_refl _) h
  · have hc1 : c = 1 := by omega
    subst hc1
    rw [Nat.mul_one] at hP hL
    have hL' : len.toNat = len.toNat / 4096 * 4096 := by omega
    apply marith_one (len.toNat / 4096) hsc hL' (by omega) (by omega) (by omega)
    have h27 := h1 rfl
    rcases Nat.lt_or_ge 27 p.sc with h | h
    · left; omega
    · right
      have e : p.sc = 27 := by omega
      refine ⟨e, ?_⟩
      rw [e, units27] at hS
      omega

theorem marith_B {p : MArgs} {X : MallocngState} {c : Nat} {len : BitVec 64} (hsc : p.sc < 48)
    (hreq : p.req + 4 ≤ sizeClassStride p.sc) (h : ShB p.sc p.req c len.toNat) : MArith p X c len := by
  obtain ⟨rfl, hL, hB⟩ := h
  have hu := Q812C.units_le p.sc hsc
  rw [scs_eq] at hreq
  have h28 : 28 ≤ p.sc := units28 p.sc hsc (by omega)
  have hL' : len.toNat = len.toNat / 4096 * 4096 := by omega
  exact marith_one (len.toNat / 4096) hsc hL' (by omega) (by omega) (by omega) (Or.inl h28)

end Q812AS.MA
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MA3
/-!
# q851 `alloc_slot` (prover TE): every `GLen` pair has shape A or B; `marithR`

- `cc_shA`: the untrimmed count `cc` with `len = rnd (gAv ..)` is shape A (the "not nested" bound
  `2048 < size · cc + 16` rules out a one-slot group below class 27);
- `n_shA`: a reduced count `n ∈ {2, 3, 5}` with `len = rnd (size · n)` is shape A;
- `trim_sh`: trimming keeps shape A or produces shape B;
- **`marithR`**: TD's residual `MArithR`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812AS.MA

open Q812AS.VM.VX.MFin

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

theorem newCnt_ge (sc A n : Nat) (h : newCnt sc A = some n) : 2 ≤ n := by
  unfold newCnt at h
  split at h
  · split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · cases h
  · split at h
    · split at h
      · cases h; decide
      · cases h
    · split at h
      · split at h
        · cases h; decide
        · cases h
      · cases h

theorem cc_shA (p : MArgs) (X : MallocngState) (hsc : p.sc < 48)
    (hnest : 2048 < sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16) :
    ShA p.sc (cc p X) (rnd (gAv p X)).toNat := by
  have hA := gA_le p.sc (X.usageByClass.getD p.sc 0#64).toNat hsc
  have hc := c2_le p.sc (X.usageByClass.getD p.sc 0#64).toNat hsc
  obtain ⟨h1, h2⟩ := c2_ok p.sc (X.usageByClass.getD p.sc 0#64).toNat hsc
  refine ⟨h1, hc, hA, fun e => h2 e (by
    have e' : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = 1 := e
    rw [e', Nat.mul_one] at hnest; omega), ?_⟩
  rw [gAv_eq p X hsc, rnd_toNat _ hA]

theorem n_shA (sc A n : Nat) (hsc : sc < 48) (hn : newCnt sc A = some n) :
    ShA sc n (rnd (BitVec.ofNat 64 (sizeClassUnits sc * 16) * BitVec.ofNat 64 n)).toNat := by
  have hu := Q812C.units_le sc hsc
  have h5 := newCnt_le sc A n hn
  have h2 := newCnt_ge sc A n hn
  have hP : sizeClassUnits sc * 16 * n ≤ 0xfffff := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_right 16 hu.2) h5; omega
  have e : BitVec.ofNat 64 (sizeClassUnits sc * 16) * BitVec.ofNat 64 n =
      BitVec.ofNat 64 (sizeClassUnits sc * 16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := sizeClassUnits sc * 16) (by omega), Nat.mod_eq_of_lt (a := n) (by omega)]
  refine ⟨by omega, by omega, hP, fun h => by omega, ?_⟩
  rw [e, rnd_toNat _ hP]

theorem trim_sh {sc req c cnt : Nat} {y26 x2 len : BitVec 64} (hsc : sc < 48)
    (hreq : req + 4 ≤ sizeClassStride sc) (hA : ShA sc cnt y26.toNat) (hc : c = 1 ∨ c = cnt)
    (hT : TrimRes (rrq req) y26 x2 (sizeClassUnits sc * 16) cnt len (BitVec.ofNat 64 c)) :
    ShA sc c len.toNat ∨ ShB sc req c len.toNat := by
  have hu := Q812C.units_le sc hsc
  rw [scs_eq] at hreq
  have hr := rrq_toNat req (by omega)
  have hc32 : c ≤ 32 := by have := hA.2.1; omega
  have hcnt : cnt ≤ 32 := hA.2.1
  rcases hT with ⟨h1, rfl, e⟩ | ⟨-, -, rfl, e⟩ | ⟨-, -, -, rfl, e⟩ | ⟨-, h4, -, rfl, e⟩
  · have : c = 1 := ofNat_inj (by omega) (by omega) e
    exact Or.inr ⟨this, hr, Or.inl (by omega)⟩
  · have : c = cnt := ofNat_inj (by omega) (by omega) e
    subst this; exact Or.inl hA
  · have : c = cnt := ofNat_inj (by omega) (by omega) e
    subst this; exact Or.inl hA
  · have : c = 1 := ofNat_inj (by omega) (by omega) e
    exact Or.inr ⟨this, hr, Or.inr (by omega)⟩

theorem marith_sh {p : MArgs} {X : MallocngState} {c : Nat} {len : BitVec 64} (hsc : p.sc < 48)
    (hreq : p.req + 4 ≤ sizeClassStride p.sc) (h : ShA p.sc c len.toNat ∨ ShB p.sc p.req c len.toNat) :
    MArith p X c len := by
  rcases h with h | h
  · exact marith_A hsc hreq h
  · exact marith_B hsc hreq h

/-- **The new group's arithmetic** from `GLen`, the class bound, `req + 4 ≤ stride` and the
"not nested" bound. -/
theorem marith_glen {p : MArgs} {X : MallocngState} {c : Nat} {len : BitVec 64} (hsc : p.sc < 48)
    (hreq : p.req + 4 ≤ sizeClassStride p.sc)
    (hnest : 2048 < sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16)
    (hL : GLen p X c len) : MArith p X c len := by
  have hcA := cc_shA p X hsc hnest
  apply marith_sh hsc hreq
  rcases hL with ⟨-, -, rfl, rfl⟩ | ⟨-, -, hc, ht⟩ | ⟨-, -, hc, ht⟩ | ⟨n, hn, hc, ⟨-, ht⟩ | ⟨-, ht⟩⟩
  · exact Or.inl hcA
  · exact trim_sh hsc hreq hcA hc ht
  · exact trim_sh hsc hreq hcA hc ht
  · exact trim_sh hsc hreq (n_shA p.sc _ n hsc hn) hc ht
  · exact trim_sh hsc hreq (n_shA p.sc _ n hsc hn) hc ht

/-- **Prover TE's target**: TD's residual `MArithR`. -/
theorem marithR : ∀ k, Arm64Ct.KernelOk k → ∀ env,
    Q812AS.VM.VX.MFin.MArithR k env V4.K.NIvK (QSX env) := by
  intro k hk env p s X w U H c len hL
  have hc := H.1
  have hsc := hc.sc48
  have hreq : p.req + 4 ≤ sizeClassStride p.sc := (hc.pre false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hnest⟩ := H
  exact marith_glen hsc hreq hnest hL

end Q812AS.MA
end

section
-- module Solutions.Q851L.Q851.AllocSlot_Root
/-! # q851 carve root: `ml2_allocSlotOk_v3` (type `ASGoal`, `AllocSlot_NP9`) without importing it. -/

theorem ChachaPolyCt.ml2_allocSlotOk_v3_dev : Q812AS.ASGoal :=
  Q812AS.allocSlot_v3_of_arith Q812AS.MA.marithR
end

theorem solution : type_of% @ChachaPolyCt.ml2_allocSlotOk_v3_dev := @ChachaPolyCt.ml2_allocSlotOk_v3_dev
