-- Prove2me | solution 1 for Q812AS.nestFin18_of_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:13:41.313958+00:00
-- url     : https://prove2.me/submissions/f4086d7e-0628-49b7-8fec-8761ab339bee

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

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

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

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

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


/-! ## Memory transfer -/

/-! ## Groups in memory -/

theorem sa_sub4 (g : GroupDesc) (idx : Nat) :
    g.slotAddr idx - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride) := by
  unfold GroupDesc.slotAddr; bv_omega


/-! ## The context and `meta` areas -/

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

end Q812Fr2
end

section
-- module Solutions.Q851L.Q812.Calloc3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

theorem or8 (a x : Nat) : a * 2 ^ 8 ||| x % 2 ^ 8 = a * 2 ^ 8 + x % 2 ^ 8 := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

/-- The low 16 bits and the low byte of a word at `a`. -/
theorem u64_low {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read16 a = v.extractLsb' 8 8 ++ v.extractLsb' 0 8 ∧ m.canRead a 2 = true ∧
    m.read8 a = v.extractLsb' 0 8 ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (by simp [leBytes64])), ?_,
    Q772.canRead_rw (rwN_of h 1 (by simp [leBytes64]))⟩
  · unfold Mem.read16
    rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]; rfl
  · have := (h 0 (by simp [leBytes64, leBytes32, leBytes16])).2
    rw [show a + BitVec.ofNat 64 0 = a by simp] at this
    exact this

/-! ## The flags word of a `meta` -/

theorem toNat_pack (li : Nat) (sc : Nat) (mp : Nat) (hmp : mp < 2 ^ 52) :
    (packMetaFlags li true sc mp).toNat = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
  unfold packMetaFlags
  simp only [if_true, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have h1 : li % 32 % 2 ^ 64 = li % 32 := Nat.mod_eq_of_lt (by omega)
  have h2 : (32 : Nat) % 2 ^ 64 = 32 := rfl
  have h3 : sc % 64 % 2 ^ 64 * 2 ^ 6 % 2 ^ 64 = sc % 64 * 64 := by
    rw [Nat.mod_eq_of_lt (a := sc % 64) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  have h4 : mp % 2 ^ 64 * 2 ^ 12 % 2 ^ 64 = mp * 4096 := by
    rw [Nat.mod_eq_of_lt (a := mp) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]
  have e1 : li % 32 ||| 32 = li % 32 + 32 := by
    rw [show (32 : Nat) = 2 ^ 5 by rfl, Nat.or_two_pow_eq_add_of_lt (by omega)]
  have e2 : li % 32 + 32 ||| sc % 64 * 64 = li % 32 + 32 + sc % 64 * 64 := by
    rw [Nat.or_comm, show sc % 64 * 64 = 2 ^ 6 * (sc % 64) by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have e3 : li % 32 + 32 + sc % 64 * 64 ||| mp * 4096 = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
    rw [Nat.or_comm, show mp * 4096 = 2 ^ 12 * mp by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  rw [e1, e2, e3]

/-! ## Read-only data: the size-class table -/

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

theorem roData_of_loaded {s : State} (h : ImageLoaded s) : RoData s.mem := by
  intro i hi
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, Q772.len_fileBytes]; exact hi)
  rw [hb, Q772.getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact ⟨⟨_, this.1, rfl⟩, this.2.1, this.2.2⟩

theorem sc_table : ∀ sc, sc < 48 →
    scriptElfAt (0x4d9 + 2 * sc) ++ scriptElfAt (0x4d8 + 2 * sc) =
      BitVec.ofNat 16 (sizeClassUnits sc) := by
  decide +kernel

theorem table_read {m : Memory} (h : RoData m) {sc : Nat} (hsc : sc < 48) :
    m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) = BitVec.ofNat 16 (sizeClassUnits sc) ∧
    m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) 2 = true := by
  have e0 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 0#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have e1 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 1#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d9 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  refine ⟨?_, canRead_of 2 _ (fun i hi => ?_)⟩
  · unfold Mem.read16
    rw [e0, e1, (h _ (by omega)).2.2, (h _ (by omega)).2.2]
    exact sc_table sc hsc
  · have e : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + BitVec.ofNat 64 i =
        0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [e]
    exact ⟨(h _ (by omega)).1, (h _ (by omega)).2.1⟩

theorem units_le : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc ∧ sizeClassUnits sc ≤ 8191 := by
  decide

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

theorem f16_toNat (F : BitVec 64) : (F.extractLsb' 8 8 ++ F.extractLsb' 0 8).toNat = F.toNat % 65536 := by
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  omega

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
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

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

theorem ub_eq (st : MallocngState) : userBlocks st = st.groups.flatMap UB := rfl

end Q812Rq
end

section
-- module Solutions.Q851L.Q812.ReallocQb
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem rw_top {s : State} (hrep : MRep s st) {a : BitVec 64} (h : InTopGroup st a) :
    IsRw s.mem a := by
  obtain ⟨g0, hg0, hp, hr⟩ := h
  have hrw := ((hrep.2.2.2.1 g0 hg0).2.2.2.2.2.2.2.2.2.2.2.1 hp).2
  have e : g0.groupAddr + BitVec.ofNat 64 (a.toNat - g0.groupAddr.toNat) = a := by
    unfold InRange at hr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← e]
  unfold InRange at hr
  exact hrw _ (by omega)

end

/-! ## `set_size`'s memory -/

/-! ## The new slot in memory -/

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}


theorem metaIn {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < 40) : InMetaArea st (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  rw [hmeq, add_ofNat_add]
  exact inMeta_of hsi hma (by omega)

end

end Q812Rq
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

theorem wS_bytes (sz : MemWidth) : sz.bytes ≤ 8 := by cases sz <;> decide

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

/-- Distinct bytes of the region are distinct addresses. -/
theorem tA_ne {G : BitVec 64} {S idx c c' : Nat} (hb : G.toNat + 12 + idx * S + S < 2 ^ 64)
    (hc : c < S) (hc' : c' < S) (h : c ≠ c') : tA G S idx c ≠ tA G S idx c' := by
  intro e
  have := congrArg BitVec.toNat e
  unfold tA at this
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

/-- A write of `sz` bytes at region byte `c` does not touch region byte `c'` outside it. -/
theorem rd_wS_tA {m : Memory} {G : BitVec 64} {S idx c c' : Nat}
    (hb : G.toNat + 12 + idx * S + S < 2 ^ 64) (sz : MemWidth) (x : BitVec 64)
    (hc : c + sz.bytes ≤ S) (hc' : c' < S) (h : c' < c ∨ c + sz.bytes ≤ c') :
    (m.writeSized sz (tA G S idx c) x).read8 (tA G S idx c') = m.read8 (tA G S idx c') := by
  refine rd_wS_ne sz _ x _ (fun j hj => ?_)
  rw [tA_add]
  exact tA_ne hb hc' (by omega) (by omega)

theorem rwN_tA {m : Memory} {G : BitVec 64} {S idx c n : Nat}
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) (hc : c + n ≤ S) : Q772.RwN m (tA G S idx c) n :=
  fun i hi => by rw [tA_add]; exact h _ (by omega)

theorem tSm_le : ∀ x, x < 256 → x ≤ tSm x ∧ tSm x ≤ 2 * x := by decide

theorem tOff_le (o sl : Nat) (ho : o < 256) : tOff o sl ≤ sl ∧ tOff o sl ≤ o := by
  unfold tOff
  split
  · omega
  · have h1 := tSm_le sl (by omega)
    have h2 : o &&& tSm sl ≤ tSm sl := Nat.and_le_right
    have h3 : o &&& tSm sl ≤ o := Nat.and_le_left
    split <;> omega

theorem rr_wS {m : Memory} {G : BitVec 64} {S idx : Nat} (sz : MemWidth) (ea x : BitVec 64)
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) : ∀ c, c < S → IsRw (m.writeSized sz ea x) (tA G S idx c) :=
  fun c hc => rw_wS sz ea x (h c hc)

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

open Q812Rq (InReg rw_top metaIn)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem GF.F (X : GF env st rs L g idx) : GFacts g := gfacts (si_wf X.hsi g X.hg)

theorem GF.reg_lt (X : GF env st rs L g idx) :
    12 + idx * g.stride + g.stride ≤ fpLen g := by
  have F := X.F
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp
  omega

theorem GF.toNat (X : GF env st rs L g idx) {y : Nat} (hy : y < fpLen g) :
    (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
  toNat_add_ofNat _ _ (by have := X.F.bound; omega)

theorem GF.fp (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) : InFp g a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  unfold InFp InRange; rw [X.toNat (by omega)]; omega

theorem GF.top (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    InTopGroup st a :=
  fp_top X.hsi _ g X.hg (Nat.lt_succ_self _) (X.fp ha)

theorem GF.noMeta (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ InMetaArea st a := by
  intro hm
  have h3 := X.hsep.2.2.1 a (X.top ha)
  rcases X.hsep.2.2.2.2.2.1 a hm with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem GF.idx32 (X : GF env st rs L g idx) : idx < 32 := by
  have := X.F.len
  have := X.hidx
  obtain ⟨_, _, _, _, _, h, _⟩ := si_wf X.hsi g X.hg
  omega

end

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

theorem activeHead_cl (st : MallocngState) (gid idx : Nat) (sc : Nat) :
    activeHeadMeta { st with groups := st.groups.map (clG gid idx) } sc = activeHeadMeta st sc := by
  have := fmeta_cl st gid idx
  unfold Q812Rq.fmeta at this
  unfold activeHeadMeta
  show (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some gid' => match (st.groups.map (clG gid idx)).find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact this i

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplF
/-!
# q812 `__libc_malloc_impl` (Brief N): the slot `enframe` writes

`enM` writes only bytes of the slot's region, keeps permissions and VM metadata (`Wrote`), and
leaves the slot laid out as the user slot of `req` bytes at offset `off` (`SlotRep`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

/-- Byte `j` of a write of `x` at region byte `c`. -/
theorem rd_same {m : Memory} {G : BitVec 64} {Z idx : Nat} (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (sz : MemWidth) (hsz : sz ≠ .X64) (x : BitVec 64) {c j : Nat} (hj : j < sz.bytes) (hc : c + sz.bytes ≤ Z) :
    (m.writeSized sz (tA G Z idx c) x).read8 (tA G Z idx (c + j)) = x.extractLsb' (8 * j) 8 := by
  have hb := wS_bytes sz
  have ne : ∀ k, k < sz.bytes → k ≠ j → tA G Z idx (c + j) ≠ tA G Z idx c + BitVec.ofNat 64 k :=
    fun k hk hkj => by rw [tA_add]; exact tA_ne hGb (by omega) (by omega) (by omega)
  have eq : ∀ k, k = j → tA G Z idx (c + j) = tA G Z idx c + BitVec.ofNat 64 k :=
    fun k hk => by rw [tA_add, hk]
  have e0 : tA G Z idx c + 0#64 = tA G Z idx c + BitVec.ofNat 64 0 := rfl
  have e1 : tA G Z idx c + 1#64 = tA G Z idx c + BitVec.ofNat 64 1 := rfl
  have e2 : tA G Z idx c + 2#64 = tA G Z idx c + BitVec.ofNat 64 2 := rfl
  have e3 : tA G Z idx c + 3#64 = tA G Z idx c + BitVec.ofNat 64 3 := rfl
  cases sz
  · simp only [MemWidth.bytes] at hj
    have : j = 0 := by omega
    subst this
    simp only [Mem.writeSized]
    rw [Q772.read8_write8, if_pos (by simp)]
    apply BitVec.eq_of_toNat_eq; simp
  · simp only [MemWidth.bytes] at hj
    simp only [Mem.writeSized, Mem.write16, e0, e1]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [Q772.read8_write8, if_neg (ne 1 (by decide) (by decide)), Q772.read8_write8,
        if_pos (eq 0 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_pos (eq 1 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  · simp only [MemWidth.bytes] at hj
    simp only [Mem.writeSized, Mem.write32, e0, e1, e2, e3]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 2 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 1 (by decide) (by decide)), Q772.read8_write8, if_pos (eq 0 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 2 (by decide) (by decide)), Q772.read8_write8, if_pos (eq 1 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_pos (eq 2 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_pos (eq 3 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  · exact absurd rfl hsz

/-- A byte of the region after a write inside it. -/
theorem rd_gen {m : Memory} {G : BitVec 64} {Z idx : Nat} (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (sz : MemWidth) (hsz : sz ≠ .X64) (x : BitVec 64) {c0 c : Nat} (hc0 : c0 + sz.bytes ≤ Z)
    (hc : c < Z) :
    (m.writeSized sz (tA G Z idx c0) x).read8 (tA G Z idx c) =
      if c0 ≤ c ∧ c < c0 + sz.bytes then x.extractLsb' (8 * (c - c0)) 8 else m.read8 (tA G Z idx c) := by
  split
  · rename_i h
    have e : c = c0 + (c - c0) := by omega
    conv => lhs; rw [e]
    exact rd_same hGb sz hsz x (by omega) hc0
  · rename_i h
    exact rd_wS_tA hGb sz x hc0 hc (by omega)

theorem hb_toNat' (idx r : Nat) (h : idx < 32) :
    (ibHdrByte idx r).toNat = idx + 32 * ibHdrTag5 r := by
  have ht : ibHdrTag5 r ≤ 5 := by
    unfold ibHdrTag5; split
    · omega
    · split <;> omega
  unfold ibHdrByte
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem tag_le5 (r : Nat) : ibHdrTag5 r ≤ 5 := by
  unfold ibHdrTag5; split
  · omega
  · split <;> omega

theorem rd_tM1 {m : Memory} {G : BitVec 64} {Z idx off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 ≤ Z) (hc : c < Z) :
    (tM1 G Z idx off m).read8 (tA G Z idx c) =
      if off ≠ 0 ∧ c = 16 * off then 0#8
      else if off ≠ 0 ∧ c = 1 then 0xe0#8
      else if off ≠ 0 ∧ 2 ≤ c ∧ c < 4 then (BitVec.ofNat 64 off).extractLsb' (8 * (c - 2)) 8
      else m.read8 (tA G Z idx c) := by
  unfold tM1
  by_cases h0 : off = 0
  · simp [h0]
  rw [if_neg h0]
  rw [rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .H16 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp | (obtain rfl : c = 1 := (by omega); decide)

theorem rd_tM2 {m : Memory} {G : BitVec 64} {Z idx off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 ≤ Z) (hc : c < Z) :
    (tM2 G Z idx off m).read8 (tA G Z idx c) =
      if 16 * off + 2 ≤ c ∧ c < 16 * off + 4 then
        (BitVec.ofNat 64 (idx * (Z / 16) + off)).extractLsb' (8 * (c - (16 * off + 2))) 8
      else if c = 16 * off + 1 then (BitVec.ofNat 64 idx).extractLsb' 0 8
      else m.read8 (tA G Z idx c) := by
  unfold tM2
  rw [rd_gen hGb .H16 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (obtain rfl : c = 16 * off + 1 := (by omega); simp)

theorem rd_tM3 {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hc : c < Z) :
    (tM3 G Z idx req off m).read8 (tA G Z idx c) =
      if tRem Z req off ≠ 0 ∧ c = 16 * off + 4 + req then 0#8
      else if 5 ≤ tRem Z req off ∧ c = Z - 5 then 0#8
      else if 5 ≤ tRem Z req off ∧ Z - 4 ≤ c then
        (BitVec.ofNat 64 (tRem Z req off)).extractLsb' (8 * (c - (Z - 4))) 8
      else m.read8 (tA G Z idx c) := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  unfold tM3
  by_cases r0 : tRem Z req off = 0
  · rw [if_pos r0]; simp [r0]
  rw [if_neg r0]
  by_cases r4 : tRem Z req off ≤ 4
  · rw [if_pos r4, rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
    simp only [MemWidth.bytes]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | simp
  rw [if_neg r4]
  rw [rd_gen hGb .W32 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp | skip

/-- A region byte after all of `enframe`'s writes. -/
theorem rd_enM {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hc : c < Z) :
    (enM G Z idx req off m).read8 (tA G Z idx c) =
      if c = 16 * off + 1 then (BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z req off) + idx)).extractLsb' 0 8
      else if tRem Z req off ≠ 0 ∧ c = 16 * off + 4 + req then 0#8
      else if 5 ≤ tRem Z req off ∧ c = Z - 5 then 0#8
      else if 5 ≤ tRem Z req off ∧ Z - 4 ≤ c then
        (BitVec.ofNat 64 (tRem Z req off)).extractLsb' (8 * (c - (Z - 4))) 8
      else if 16 * off + 2 ≤ c ∧ c < 16 * off + 4 then
        (BitVec.ofNat 64 (idx * (Z / 16) + off)).extractLsb' (8 * (c - (16 * off + 2))) 8
      else if off ≠ 0 ∧ c = 16 * off then 0#8
      else if off ≠ 0 ∧ c = 1 then 0xe0#8
      else if off ≠ 0 ∧ 2 ≤ c ∧ c < 4 then (BitVec.ofNat 64 off).extractLsb' (8 * (c - 2)) 8
      else m.read8 (tA G Z idx c) := by
  unfold enM tM4
  rw [rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_tM3 hGb hfit hc, rd_tM2 hGb (by omega) hc, rd_tM1 hGb (by omega) hc]
  simp only [MemWidth.bytes]
  by_cases h : c = 16 * off + 1
  · rw [if_pos ⟨by omega, by omega⟩, if_pos h, h]; simp
  · simp only [h, if_false, show ¬(16 * off + 1 ≤ c ∧ c < 16 * off + 1 + 1) by omega]

theorem rw_enM {m : Memory} {a : BitVec 64} (G : BitVec 64) (Z idx req off : Nat) (h : IsRw m a) :
    IsRw (enM G Z idx req off m) a := by
  have h1 : IsRw (tM1 G Z idx off m) a := by
    unfold tM1; split
    · exact h
    · exact rw_wS _ _ _ (rw_wS _ _ _ (rw_wS _ _ _ h))
  have h2 : IsRw (tM2 G Z idx off (tM1 G Z idx off m)) a := rw_wS _ _ _ (rw_wS _ _ _ h1)
  have h3 : IsRw (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) a := by
    unfold tM3; split
    · exact h2
    · split
      · exact rw_wS _ _ _ h2
      · exact rw_wS _ _ _ (rw_wS _ _ _ (rw_wS _ _ _ h2))
  unfold enM tM4; exact rw_wS _ _ _ h3

theorem tA_subN (G : BitVec 64) (S idx c d : Nat) (h : d ≤ c) :
    tA G S idx c - BitVec.ofNat 64 d = tA G S idx (c - d) := by
  have : tA G S idx c = tA G S idx (c - d) + BitVec.ofNat 64 d := by
    rw [tA_add]; congr 1; omega
  rw [this]; bv_omega

theorem bytesAt_tA {m : Memory} {G : BitVec 64} {S idx c : Nat} {bs : List (BitVec 8)}
    (h : ∀ i (hi : i < bs.length), IsRw m (tA G S idx (c + i)) ∧ m.read8 (tA G S idx (c + i)) = bs[i]) :
    BytesAt m (tA G S idx c) bs := fun i hi => by rw [tA_add]; exact h i hi

theorem slot_tA {g : GroupDesc} {G : BitVec 64} {Z : Nat} (hG : g.groupAddr = G) (hZ : g.stride = Z)
    (idx : Nat) : g.slotAddr idx = tA G Z idx 4 := by
  unfold GroupDesc.slotAddr tA; rw [hG, hZ]; congr 2; omega

theorem slotEnd_tA {g : GroupDesc} {G : BitVec 64} {Z : Nat} (hG : g.groupAddr = G) (hZ : g.stride = Z)
    (idx : Nat) : g.slotEndAddr idx = tA G Z idx Z := by
  unfold GroupDesc.slotEndAddr tA; rw [hG, hZ]; congr 2; rw [Nat.add_mul]; omega

theorem rd_enM_pre {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (h0 : off ≠ 0) (hc : c < 4) :
    (enM G Z idx req off m).read8 (tA G Z idx c) =
      if c = 0 then m.read8 (tA G Z idx c) else if c = 1 then 0xe0#8
      else (BitVec.ofNat 64 off).extractLsb' (8 * (c - 2)) 8 := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  rw [rd_enM hGb hfit (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases e0 : c = 0
  · rw [if_neg (by omega), if_neg (by omega), if_pos e0]
  by_cases e1 : c = 1
  · rw [if_pos ⟨h0, e1⟩, if_neg e0, if_pos e1]
  rw [if_neg (by omega), if_pos ⟨h0, by omega, hc⟩, if_neg e0, if_neg e1]

theorem rd_enM_end {m : Memory} {G : BitVec 64} {Z idx req off : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hr : tRem Z req off ≠ 0) :
    (enM G Z idx req off m).read8 (tA G Z idx (16 * off + 4 + req)) = 0#8 := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  rw [rd_enM hGb hfit (by omega), if_neg (by omega), if_pos ⟨hr, rfl⟩]

theorem rd_enM_z5 {m : Memory} {G : BitVec 64} {Z idx req off : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hr : 5 ≤ tRem Z req off) :
    (enM G Z idx req off m).read8 (tA G Z idx (Z - 5)) = 0#8 := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  rw [rd_enM hGb hfit (by omega), if_neg (by omega)]
  by_cases e : Z - 5 = 16 * off + 4 + req
  · rw [if_pos ⟨by omega, e⟩]
  · rw [if_neg (by omega), if_pos ⟨hr, rfl⟩]

theorem rd_enM_w {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hr : 5 ≤ tRem Z req off) (hc1 : Z - 4 ≤ c) (hc : c < Z) :
    (enM G Z idx req off m).read8 (tA G Z idx c) =
      (BitVec.ofNat 64 (tRem Z req off)).extractLsb' (8 * (c - (Z - 4))) 8 := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  rw [rd_enM hGb hfit hc, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨hr, hc1⟩]

/-- `enframe` leaves slot `idx` as the user slot of `req` bytes at offset `off`. -/
theorem enM_slotRep {m : Memory} {g : GroupDesc} {G : BitVec 64} {Z idx req off aid : Nat}
    (hG : g.groupAddr = G) (hZ : g.stride = Z) (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) (hz : m.read8 (tA G Z idx 0) = 0#8)
    (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req) (hidx : idx < 32) :
    SlotRep (enM G Z idx req off m) g (.userAlloc aid req off) idx := by
  have hR : (g.stride - 4) - (16 * off + req) = tRem Z req off := by unfold tRem; omega
  have rr : ∀ c, c < Z → IsRw (enM G Z idx req off m) (tA G Z idx c) :=
    fun c hc => rw_enM _ _ _ _ _ (hrw c hc)
  have ht := tag_le5 (tRem Z req off)
  have hdr : ∀ c, c = 16 * off → BytesAt (enM G Z idx req off m) (tA G Z idx c)
      (ibHeaderBytes idx (tRem Z req off) (idx * (Z / 16) + off)) := by
    intro c hc
    apply bytesAt_tA
    intro i hi
    simp only [ibHeaderBytes, leBytes16, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] at hi ⊢
    refine ⟨rr _ (by omega), ?_⟩
    rw [rd_enM hGb hfit (by omega)]
    subst hc
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    all_goals (repeat' split) <;> first | (exfalso; omega) | rfl | skip
    · obtain rfl : off = 0 := by omega
      simpa using hz
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      apply BitVec.eq_of_toNat_eq; rw [hb_toNat' _ _ hidx]; simp; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.sub_self]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
        show 16 * off + 3 - (16 * off + 2) = 1 by omega]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  have e4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  have e5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
  simp only [SlotRep]
  rw [hR, slot_tA hG hZ, slotEnd_tA hG hZ, hZ, tA_add]
  constructor
  · unfold SlotPrefixRep
    split
    · rename_i h0
      subst h0
      rw [e4, tA_subN _ _ _ _ _ (by omega)]
      exact hdr 0 (by omega)
    · rename_i h0
      refine ⟨?_, ?_⟩
      · rw [e4, tA_subN _ _ _ _ _ (by omega)]
        apply bytesAt_tA
        intro i hi
        simp only [leBytes16, List.length_cons, List.length_nil, List.cons_append,
          List.nil_append] at hi ⊢
        refine ⟨rr _ (by omega), ?_⟩
        rw [rd_enM_pre hGb hfit hreq h0 (by omega)]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
        · simpa using hz
        · rfl
        · apply BitVec.eq_of_toNat_eq; simp
        · apply BitVec.eq_of_toNat_eq; simp; omega
      · rw [tA_add, e4, tA_subN _ _ _ _ _ (by omega)]
        exact hdr _ (by omega)
  · unfold SlotSuffixRep
    have hR' : tRem Z req off = Z - 4 - 16 * off - req := rfl
    have ea : 4 + (16 * off + req) = 16 * off + 4 + req := by omega
    rw [ea]
    split
    · trivial
    rename_i r0
    have b1 : BytesAt (enM G Z idx req off m) (tA G Z idx (16 * off + 4 + req)) [0#8] := by
      apply bytesAt_tA
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      exact ⟨rr _ (by omega), rd_enM_end hGb hfit hreq r0⟩
    have b2 : 5 ≤ tRem Z req off → BytesAt (enM G Z idx req off m) (tA G Z idx Z - 5#64)
        ([0#8] ++ leBytes32 (BitVec.ofNat 32 (tRem Z req off))) := by
      intro r5
      rw [e5, tA_subN _ _ _ _ _ (by omega)]
      apply bytesAt_tA
      intro i hi
      simp only [leBytes32, List.length_cons, List.length_nil, List.cons_append,
        List.nil_append] at hi ⊢
      refine ⟨rr _ (by omega), ?_⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact rd_enM_z5 hGb hfit hreq r5
      all_goals rw [rd_enM_w hGb hfit hreq r5 (by omega) (by omega)]
      all_goals simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      all_goals apply BitVec.eq_of_toNat_eq
      all_goals simp only [show Z - 5 + 1 - (Z - 4) = 0 by omega, show Z - 5 + 2 - (Z - 4) = 1 by omega,
        show Z - 5 + 3 - (Z - 4) = 2 by omega, show Z - 5 + 4 - (Z - 4) = 3 by omega]
      all_goals simp [Nat.shiftRight_eq_div_pow]
      all_goals omega
    split
    · exact b1
    split
    · rename_i r4 r5
      have := b2 (by omega)
      rw [r5] at this
      exact this
    · exact ⟨b1, b2 (by omega)⟩

theorem wrote_wS {m : Memory} {G : BitVec 64} {Z idx : Nat} (sz : MemWidth) (hsz : sz ≠ .X64)
    (x : BitVec 64) {c0 : Nat} (hc0 : c0 + sz.bytes ≤ Z) (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) :
    Q772.Wrote (RegA G Z idx) m (m.writeSized sz (tA G Z idx c0) x) := by
  have hin : Q772.InSet (RegA G Z idx) (tA G Z idx c0) sz.bytes :=
    fun i hi => ⟨c0 + i, by omega, (tA_add _ _ _ _ _)⟩
  have hn : Q772.RwN m (tA G Z idx c0) sz.bytes := rwN_tA hrw hc0
  cases sz
  · exact Q772.Wrote.w8 _ ⟨c0, by simp [MemWidth.bytes] at hc0; omega, rfl⟩ (hrw c0 (by simp [MemWidth.bytes] at hc0; omega))
  · simp only [Mem.writeSized, Mem.write16]
    exact ((Q772.Wrote.refl _ m).next hin hn (i := 0) (by decide) _).next hin hn (i := 1) (by decide) _
  · exact Q772.Wrote.w32 _ hin hn
  · exact absurd rfl hsz

theorem wrote_enM {m : Memory} {G : BitVec 64} {Z idx req off : Nat}
    (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) :
    Q772.Wrote (RegA G Z idx) m (enM G Z idx req off m) := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  have b8 : MemWidth.B8.bytes = 1 := rfl
  have h16 : MemWidth.H16.bytes = 2 := rfl
  have h32 : MemWidth.W32.bytes = 4 := rfl
  have w1 : Q772.Wrote (RegA G Z idx) m (tM1 G Z idx off m) ∧
      ∀ c, c < Z → IsRw (tM1 G Z idx off m) (tA G Z idx c) := by
    unfold tM1; split
    · exact ⟨Q772.Wrote.refl _ _, hrw⟩
    · refine ⟨((wrote_wS .B8 (by decide) _ (by omega) hrw).trans
        (wrote_wS .H16 (by decide) _ (by omega) (rr_wS _ _ _ hrw))).trans
        (wrote_wS .B8 (by decide) _ (by omega) (rr_wS _ _ _ (rr_wS _ _ _ hrw))), ?_⟩
      exact rr_wS _ _ _ (rr_wS _ _ _ (rr_wS _ _ _ hrw))
  obtain ⟨w1, r1⟩ := w1
  have w2 : Q772.Wrote (RegA G Z idx) m (tM2 G Z idx off (tM1 G Z idx off m)) :=
    (w1.trans (wrote_wS .B8 (by decide) _ (by omega) r1)).trans
      (wrote_wS .H16 (by decide) _ (by omega) (rr_wS _ _ _ r1))
  have r2 : ∀ c, c < Z → IsRw (tM2 G Z idx off (tM1 G Z idx off m)) (tA G Z idx c) :=
    rr_wS _ _ _ (rr_wS _ _ _ r1)
  have w3 : Q772.Wrote (RegA G Z idx) m (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) ∧
      ∀ c, c < Z → IsRw (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) (tA G Z idx c) := by
    unfold tM3; split
    · exact ⟨w2, r2⟩
    · split
      · exact ⟨w2.trans (wrote_wS .B8 (by decide) _ (by omega) r2), rr_wS _ _ _ r2⟩
      · refine ⟨((w2.trans (wrote_wS .B8 (by decide) _ (by omega) r2)).trans
          (wrote_wS .B8 (by decide) _ (by omega) (rr_wS _ _ _ r2))).trans
          (wrote_wS .W32 (by decide) _ (by omega) (rr_wS _ _ _ (rr_wS _ _ _ r2))), ?_⟩
        exact rr_wS _ _ _ (rr_wS _ _ _ (rr_wS _ _ _ r2))
  obtain ⟨w3, r3⟩ := w3
  unfold enM tM4
  exact w3.trans (wrote_wS .B8 (by decide) _ (by omega) r3)

theorem regA_in {g : GroupDesc} {idx : Nat} {a : BitVec 64} (h : RegA g.groupAddr g.stride idx a) :
    Q812Rq.InReg g idx a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨12 + idx * g.stride + c, by omega, by omega, rfl⟩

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
-- module Solutions.Q851L.Q812.CoreImplR
/-!
# q812 `__libc_malloc_impl` (Brief N): the slotted path's post

From the claimed state (`MBody` of `claimSlot st gPos idx`, after the inline claim or
`alloc_slot`), the commit `cmS` of the slot as `req` bytes at offset `off`, with `enframe`'s
writes: `MInvZ_v3` for `L ++ [(p, req)]` with the request's costs taken from the credits, and
`FreshBlock` for `p`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

theorem stride16 (g : GroupDesc) : g.stride % 16 = 0 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT
  split
  · split
    · omega
    · omega
  · omega

/-- The first header byte of a free slot is zero. -/
theorem free_z {m : Memory} {g : GroupDesc} (hg : GroupRep m g) {idx : Nat}
    (hidx : idx < g.slots.length) {h : Option (BitVec 8 × BitVec 16)} (hs : g.slots[idx] = .free h) :
    m.read8 (tA g.groupAddr g.stride idx 0) = 0#8 := by
  have hr := hg.2.2.2.2.2.2.2.2.2.2.1 idx hidx
  rw [hs] at hr
  have e : g.slotAddr idx - 4#64 = tA g.groupAddr g.stride idx 0 := by
    rw [slot_tA rfl rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      tA_subN _ _ _ _ _ (by omega)]
  cases h with
  | none =>
    have := (hr 0 (by simp)).2
    simp only [BitVec.add_zero] at this
    rw [← e]; simpa using this
  | some p =>
    obtain ⟨b3, o16⟩ := p
    have := (hr 0 (by simp)).2
    simp only [BitVec.add_zero] at this
    rw [← e]; simpa using this

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplO
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot to the stop

`finishM`: at `0x100c8f8`, with a slot `idx` of group `g` claimed in the pure state `st'` (the
`ClaimOk` facts, `MBody` of `claimSlot st' gPos idx`, `MGrow` from the entry), the frame intact,
the two runs agreeing outside the output secrets, and the footprint facts from the entry: the tail
runs to the return and `QM` holds there.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

section
variable {gid idx : Nat} {x : GroupDesc}
theorem clG_li : (clG gid idx x).lastIdx = x.lastIdx := by unfold clG; split <;> rfl
theorem clG_fr : (clG gid idx x).freeable = x.freeable := by unfold clG; split <;> rfl
theorem clG_sc : (clG gid idx x).sc = x.sc := by unfold clG; split <;> rfl
end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplK
/-!
# q812 `__libc_malloc_impl` (Brief N): the call to `alloc_slot`

`slotPath`: at `0x100ca50` (`w19 = sc`, the frame written), `x1 = req`, `w0 = sc`, `bl alloc_slot`
under `ml2_allocSlotOk` (its budgets from `ml2_physRoom`/`ml2_vaRoom` at the entry), then
`postSlot` and `finishM` to the stop.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

/-! ## State congruences -/

theorem ahm_eq {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {sc : Nat} (hh : (st.activeRings.getD sc []).head? = some g.groupId) :
    activeHeadMeta st sc = g.metaAddr := by
  unfold activeHeadMeta; rw [hh]; dsimp only
  cases hf : st.groups.find? (fun x => x.groupId == g.groupId) with
  | none =>
    have := List.find?_eq_none.1 hf g hg; simp at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    have : x = g := nodup_map_inj (si_ids hsi) hx hg (by simpa using he)
    rw [this]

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

theorem SC.s0 (c : SC env p s) : ¬ p.sec.regs 0 := (c.pre false).2.2.2.2.2.2.1
theorem SC.sc48 (c : SC env p s) : p.sc < 48 := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.1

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
-- module Solutions.Q851L.Q851.AllocSlot_GA10
/-!
# q812 `alloc_slot` (Brief T): the arithmetic of the nested call

When the nested group is taken (`size * c2 + 16 ≤ 2048`, `GrpNst`/`GrpNC`), the count is at least 2,
and the inner call's class `j = sizeToClassFromQ (units * c2)` and request `size * c2 + 12` satisfy
the inner precondition's arithmetic: `sc < j < 48`, `sc < 24`, `req' + 4 ≤ sizeClassStride j`,
`slotDepth j < slotDepth sc` and `allocSlotStack j + 96 ≤ allocSlotStack sc`
(`nest_arith`, brute force over `sc < 48`, `c ≤ 32`).

The `bl alloc_slot` at `0x100c50c`: `GrpIn` (at the inner entry `0x100be24`, `x30 = 0x100c510`),
`grpNC_of hI : GrpNC`, `grpPre_of_MI hk hP hI : GrpPre k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem hvU_pos (u : Nat) : ∀ n c, 1 ≤ c → 1 ≤ hvU u n c := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    show 1 ≤ (if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c)
    split
    · next h => exact ih _ (by omega)
    · exact hc

theorem hvS_pos (size : Nat) (hs : size ≤ 0xfffff) : ∀ n c, 1 ≤ c → 1 ≤ hvS size n c := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    show 1 ≤ (if 0xfffff < size * c then hvS size n (c / 2) else c)
    split
    · next h =>
      apply ih
      rcases Nat.lt_or_ge c 2 with h2 | h2
      · have e : c = 1 := by omega
        subst e; omega
      · omega
    · exact hc

theorem sT_pos : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → 1 ≤ sT sc i := by decide

theorem cntOf_pos (sc u : Nat) (hsc : sc < 48) : 1 ≤ cntOf sc u := by
  unfold cntOf
  split
  · unfold cS
    have := sT_pos sc (by omega)
    split
    · exact this 0 (by decide)
    split
    · exact this 1 (by decide)
    · exact this 2 (by decide)
  · unfold cM
    have hu := Q812C.units_le sc hsc
    apply hvS_pos _ (by omega)
    apply hvU_pos
    exact (mT_b (sc % 4) (by omega)).1

/-- On the nested path the count is between 2 and 32. -/
theorem c2_nest (sc u : Nat) (hsc : sc < 48) (h : sizeClassUnits sc * 16 * c2 sc u + 16 ≤ 2048) :
    2 ≤ c2 sc u ∧ c2 sc u ≤ 32 := by
  have h1 := cntOf_pos sc u hsc
  have h2 := cntOf_le sc u hsc
  have hu := Q812C.units_le sc hsc
  unfold c2 at h ⊢
  by_cases hc : cntOf sc u = 1 ∧ sizeClassUnits sc * 16 + 16 ≤ 2048
  · rw [if_pos hc]; omega
  · rw [if_neg hc] at h ⊢
    refine ⟨?_, h2⟩
    rcases Nat.lt_or_ge (cntOf sc u) 2 with h3 | h3
    · have e : cntOf sc u = 1 := by omega
      rw [e] at h
      exact absurd ⟨e, by omega⟩ hc
    · exact h3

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

/-! ## Instructions -/

/-! ## The run -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP26
/-!
# q812 `alloc_slot` (Brief T): from the recursive call's return to the nested path's data

`NestPostX`'s hypotheses unpacked:
- `nestEntry`: the state at `0x100c510` as an `SV` (pc = the outer `bl`'s return, sp = the outer
  frame base `aB (s false).sp`), `x0 = idx` (the inner result), and the callee-saved registers
  carried from the outer state before the call (`KR4`: `x19` = alloc_meta's `meta`, `x20 = x28 =`
  the slot count, `x25` = the inner class, `x21..x29` otherwise those of alloc_meta's return).
- `claim_facts`: the inner call's `ClaimOk` as the parent-group data of `NL`.
- `inner_flight`: the inner call's `MBody` (on the claimed state) gives `FlightOk w.st fl`;
  `cm_facts`: the in-flight `meta` (alloc_meta's result, last of `p'.fl`) meets `NL`'s `cm` fields.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- The inner call's claim, unpacked. -/
theorem claim_facts {sc req : Nat} {st : MallocngState} {gPos idx : Nat} {s : State}
    (h : ClaimOk sc req st gPos idx s) :
    ∃ g, st.groups[gPos]? = some g ∧ g ∈ st.groups ∧ g.sc = sc ∧ idx < g.slots.length ∧
      (∃ h, g.slots[idx]? = some (.free h)) ∧ g.availMask.getLsbD idx = true ∧
      req + 4 ≤ g.stride ∧ MExtraExcept st g.groupId ∧
      (st.activeRings.getD sc []).head? = some g.groupId := by
  obtain ⟨g, hg, hsc, hhd, ⟨hh, hs⟩, hb, hr, hx, -⟩ := h
  have hl : idx < g.slots.length := by
    rcases Nat.lt_or_ge idx g.slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hs; cases hs
  exact ⟨g, hg, List.mem_of_getElem? hg, hsc, hl, ⟨hh, hs⟩, hb, hr, hx, hhd⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP39
/-!
# q812 `alloc_slot` (Brief T): the parent group's `meta` and `ctx` reads for `NestMem`

`parentFacts`: for a group `g` of a represented pure state (`CtxRep`, `meta->mem` and the flags
word of `GroupRep`, `RoData`),
at the head of ring `j = g.sc < 48`: `ctx.active[j] = g.metaAddr` (`NestMem.hA`),
`ctx.mmap_counter` (`hC`), the flags word, byte and half-word at `meta + 0x20` (`hF`, `hr8`, `hr16`,
values `Q812C.zF`, `zF8`, `zF16`), the `size_classes` read (`ht`, value `zU`), `meta->mem`
(`hG`), and the inlined `get_stride` value: `strN (zF g) (zF8 g) (zU g) = g.stride` (`eZ`).
These are the `nestPre` fields of `NestMem` on the recursive call's return memory, with
`g` the group of the inner call's claim (`ClaimOk`: head of ring `p'.sc`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem parentFacts {m : Memory} {st : MallocngState} {g : GroupDesc} (hsi : StateInv st)
    (hctx : CtxRep m st) (gMem : U64At m (g.metaAddr + 16#64) g.groupAddr)
    (gFl : U64At m (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))
    (hro : Q812C.RoData m) (hg : g ∈ st.groups) {j : Nat}
    (hj : j < 48) (hgsc : g.sc = j) (hhd : (st.activeRings.getD j []).head? = some g.groupId)
    (hmp : g.mapPages ≤ 264) :
    U64At m (aAd j) g.metaAddr ∧
    U32At m (mallocCtxAddr + 0xc#64) (BitVec.ofNat 32 st.mmapCounter) ∧
    U64At m (g.metaAddr + 0x20#64) (Q812C.zF g) ∧
    (m.read8 (g.metaAddr + 0x20#64) = Q812C.zF8 g ∧ m.canRead (g.metaAddr + 0x20#64) 1 = true) ∧
    (m.read16 (g.metaAddr + 0x20#64) = Q812C.zF16 g ∧ m.canRead (g.metaAddr + 0x20#64) 2 = true) ∧
    (m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) = Q812C.zU g ∧
      m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) 2 = true) ∧
    U64At m (g.metaAddr + 0x10#64) g.groupAddr ∧
    Q812Re.strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) = g.stride := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, hli32, _, hfre, _⟩ := hwf
  have hFl : U64At m (g.metaAddr + 0x20#64) (Q812C.zF g) := gFl
  obtain ⟨rF16, cF16, rF8, cF8⟩ := Q812C.u64_low hFl
  have hfl : (Q812C.zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := by
    unfold Q812C.zF; rw [hfre]; exact Q812C.toNat_pack _ _ _ (by omega)
  have hsc48 : g.sc < 48 := by omega
  have hF16 : (Q812C.zF16 g).toNat = (Q812C.zF g).toNat % 65536 := Q812C.f16_toNat _
  have hsc : (Q812C.zF16 g).toNat / 64 % 64 = g.sc := by rw [hF16, hfl]; omega
  have hF8 : (Q812C.zF8 g).toNat = (Q812C.zF g).toNat % 256 := by
    unfold Q812C.zF8; simp [BitVec.extractLsb'_toNat]
  have hmp' : (Q812C.zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hli8 : (Q812C.zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hU : (Q812C.zU g).toNat = sizeClassUnits g.sc := by
    unfold Q812C.zU; simp; have := (Q812C.units_le _ hsc48).2; omega
  refine ⟨?_, hctx.2.2.1, hFl, ⟨rF8, cF8⟩, ⟨rF16, cF16⟩, ?_, gMem, ?_⟩
  · have := hctx.2.2.2.2.2.2.2.2.2.2.2.1 j hj
    rw [Q812CI.ahm_eq hsi hg hhd] at this
    exact this
  · rw [hsc]; exact Q812C.table_read hro hsc48
  · unfold Q812Re.strN; rw [hmp', hli8, hU]
    unfold GroupDesc.stride groupStride
    rw [if_pos hsc48]
    by_cases hc : g.mapPages ≠ 0 ∧ g.lastIdx = 0
    · rw [if_pos hc, if_pos (by simp; omega)]
    · rw [if_neg hc, if_neg (by simp; omega)]; unfold sizeClassStride UNIT; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP40
/-!
# q812 `alloc_slot` (Brief T): the parent slot's facts for `nestEnframe`

`slotFacts`: for the slot `idx` the inner call claimed in group `g` (`Q812CI.GF`, the claimed
state `clS st g.groupId idx` represented): its first header byte is zero (`NestMem.hz`), its bytes
are read-write (`hrw`), the stride is a multiple of 16 and at most 264 pages (`hZ16`, `hZ`, `hrem`),
the slot lies inside the address space (`hGb`) and away from `meta->mem` (`hMT`). As in
`Q812CI.finishM` (malloc's claim) for the same `enframe`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA regA_in free_z top_cl cl_mem clG clG_slots clG_addr clG_stride clS stride16)

theorem slotFacts {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {s : State}
    (hrep : MRep s (clS st g.groupId idx)) (hsc : g.sc < 48) (hmp : g.mapPages ≤ 264) :
    s.mem.read8 (tA g.groupAddr g.stride idx 0) = 0#8 ∧
    (∀ c, c < g.stride → IsRw s.mem (tA g.groupAddr g.stride idx c)) ∧
    g.stride % 16 = 0 ∧ g.stride ≤ 264 * 4096 ∧
    g.groupAddr.toNat + 12 + idx * g.stride + g.stride < 2 ^ 64 ∧
    (∀ c, c < g.stride → ∀ y, y < 8 → g.metaAddr + 0x10#64 + BitVec.ofNat 64 y ≠
      tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hrl := X.reg_lt
  have hbd := F.bound
  have hreg : ∀ c', c' < g.stride → Q812Rq.InReg g idx (tA g.groupAddr g.stride idx c') :=
    fun c' hc => regA_in ⟨c', hc, rfl⟩
  obtain ⟨h, hs'⟩ := X.hfree
  refine ⟨?_, fun c' hc => Q812Rq.rw_top hrep (top_cl.2 (X.top (hreg c' hc))), stride16 g, ?_, by omega,
    fun c' hc y hy e => X.noMeta (hreg c' hc) ?_⟩
  · have hgr : GroupRep s.mem (clG g.groupId idx g) := hrep.2.2.2.1 _ (cl_mem X.hg)
    have hidx' : idx < (clG g.groupId idx g).slots.length := by rw [clG_slots]; exact X.hidx
    have := free_z hgr hidx' (h := h) (by simp only [clG_slots]; exact hs')
    rwa [clG_addr, clG_stride] at this
  · have := F.top
    unfold GroupDesc.stride groupStride at *
    rw [if_pos hsc] at *
    split
    · omega
    · have : ∀ c', c' < 48 → sizeClassStride c' ≤ 264 * 4096 := by decide
      exact this _ hsc
  · rw [← e, BitVec.add_assoc, show (0x10#64 : BitVec 64) + BitVec.ofNat 64 y = BitVec.ofNat 64 (16 + y) by
      apply BitVec.eq_of_toNat_eq; simp]
    exact Q812Rq.metaIn X.hsi X.hg (by omega)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP41
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s `nestPre`/`nestEnframe` fields from the inner `SPost`

- `ctx_uncl`: `CtxRep` of the claimed state gives `CtxRep` of the state (`activeHead_cl`).
- `innerRep`: the inner call's `SPost` unpacked: its group `g` (`ClaimOk`), `Q812CI.GF` for the
  claimed slot, `MRep` of the claimed state, `CtxRep`, `meta->mem` and the flags word, `FlightOk`.
- **`nestPreMem`**: on the return memory of the recursive call, every `NestMem` field read by
  `nestPre` and `nestEnframe` that depends on the pure state only (`hidx`, `hro`, `hC`, `hA`,
  `hr8`, `hr16`, `hF`, `ht`, `hG`, `hz`, `hrw`, `hZ16`, `hZ`, `hrem`, `hGb`, `hMT`, `eZ`), with
  `MT = g.metaAddr`, `F = zF g`, `F8 = zF8 g`, `F16 = zF16 g`, `U' = zU g`, `G = g.groupAddr`,
  `Z = g.stride`, `Cw = w.st.mmapCounter`. Left for `NestBridge`: `hb3`/`hh` (the slot's header
  bytes, equal in both runs), `hreq` (`16 * size_classes[j] ≤ g.stride`: `g` not trimmed, as `j < 27`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA clG clS cl_mem clG_meta clG_addr clG_li clG_fr clG_sc clG_mp)

theorem ctx_uncl {m : Memory} {st : MallocngState} {gid idx : Nat} (h : CtxRep m (clS st gid idx)) :
    CtxRep m st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, fun sc hsc => ?_, c13, c14, c15, c16, c17, c18,
    c19, c20⟩
  have := c12 sc hsc
  rwa [show clS st gid idx = { st with groups := st.groups.map (clG gid idx) } from rfl,
    Q812CI.activeHead_cl] at this

/-- The inner call's postcondition, unpacked. -/
theorem innerRep {env : HeapEnv} {p' : MArgs} {w : MOut} {s₀ s : State} (h : SPost env p' w s₀ s) :
    ∃ g, w.st.groups[w.gPos]? = some g ∧ g.sc = p'.sc ∧
      (w.st.activeRings.getD p'.sc []).head? = some g.groupId ∧
      p'.req + 4 ≤ g.stride ∧ MExtraExcept w.st g.groupId ∧ g.availMask.getLsbD w.idx = true ∧
      GF env w.st w.rs p'.L g w.idx ∧ MRep s (clS w.st g.groupId w.idx) ∧ CtxRep s.mem w.st ∧
      U64At s.mem (g.metaAddr + 16#64) g.groupAddr ∧
      U64At s.mem (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∧
      FlightOk w.st p'.fl := by
  obtain ⟨-, -, hsi, -, hB, -, hc⟩ := h
  obtain ⟨g, hgp, hg, hsc, hidx, ⟨hh, hs⟩, hbit, hreq, hx, hhd⟩ := claim_facts hc
  rw [Q812CI.claim_eq hgp (si_ids hsi)] at hB
  obtain ⟨hrep, hsep, habs, -, -, -, -, -, -, -, hfl, -⟩ := Q812CI.mbody_cl.1 hB
  have hs' : g.slots[w.idx] = .free hh := by
    rw [List.getElem?_eq_getElem hidx] at hs; exact Option.some.inj hs
  have X : GF env w.st w.rs p'.L g w.idx := ⟨hsi, hsep, habs, hg, hidx, ⟨hh, hs'⟩⟩
  have hgr : GroupRep s.mem (clG g.groupId w.idx g) := hrep.2.2.2.1 _ (cl_mem hg)
  refine ⟨g, hgp, hsc, hhd, hreq, hx, hbit, X, hrep, ctx_uncl hrep.1, ?_, ?_, hfl⟩
  · have := hgr.2.2.1; rwa [clG_meta, clG_addr] at this
  · have := hgr.2.2.2.2.2.1; rwa [clG_meta, clG_li, clG_fr, clG_sc, clG_mp] at this

/-- The pure-state fields of `NestMem` read by `nestPre` and `nestEnframe`, on the return memory. -/
theorem nestPreMem {env : HeapEnv} {p' : MArgs} {w : MOut} {T U : Bool → State}
    (h4 : ∀ b, SPost env p' w (T b) (U b)) (hld : ∀ b, ImageLoaded (U b)) (hj : p'.sc < 48) :
    ∃ g : GroupDesc, w.st.groups[w.gPos]? = some g ∧ g.sc = p'.sc ∧ MExtraExcept w.st g.groupId ∧
      GF env w.st w.rs p'.L g w.idx ∧ FlightOk w.st p'.fl ∧ p'.req + 4 ≤ g.stride ∧
      w.idx < 32 ∧
      (∀ b, Q812C.RoData (U b).mem) ∧
      (∀ b, U32At (U b).mem (mallocCtxAddr + 0xc#64) (BitVec.ofNat 32 w.st.mmapCounter)) ∧
      (∀ b, U64At (U b).mem (aAd p'.sc) g.metaAddr) ∧
      (∀ b, (U b).mem.read8 (g.metaAddr + 0x20#64) = Q812C.zF8 g ∧
        (U b).mem.canRead (g.metaAddr + 0x20#64) 1 = true) ∧
      (∀ b, (U b).mem.read16 (g.metaAddr + 0x20#64) = Q812C.zF16 g ∧
        (U b).mem.canRead (g.metaAddr + 0x20#64) 2 = true) ∧
      (∀ b, U64At (U b).mem (g.metaAddr + 0x20#64) (Q812C.zF g)) ∧
      (∀ b, (U b).mem.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) =
          Q812C.zU g ∧
        (U b).mem.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) 2 = true) ∧
      (∀ b, U64At (U b).mem (g.metaAddr + 0x10#64) g.groupAddr) ∧
      (∀ b, (U b).mem.read8 (tA g.groupAddr g.stride w.idx 0) = 0#8) ∧
      (∀ b c, c < g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c)) ∧
      g.stride % 16 = 0 ∧ g.stride < 2 ^ 60 ∧ (∀ n, g.stride - 4 - n < 2 ^ 31) ∧
      g.groupAddr.toNat + 12 + w.idx * g.stride + g.stride < 2 ^ 64 ∧
      (∀ c, c < g.stride → ∀ y, y < 8 → g.metaAddr + 0x10#64 + BitVec.ofNat 64 y ≠
        tA g.groupAddr g.stride w.idx c) ∧
      g.stride = Q812Re.strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) := by
  obtain ⟨g, hgp, hsc, hhd, hreq, hx, hbit, X, hrep0, hctx0, gM0, gF0, hfl⟩ := innerRep (h4 false)
  have hg := X.hg
  have hsc48 : g.sc < 48 := by omega
  have hmp : g.mapPages ≤ 264 := hx.2.2.1 g hg hsc48
  -- the same group in both runs (the pure state is shared)
  have R : ∀ b, MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st ∧
      U64At (U b).mem (g.metaAddr + 16#64) g.groupAddr ∧
      U64At (U b).mem (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) := by
    intro b
    obtain ⟨g', hgp', -, -, -, -, -, -, hrep, hctx, gM, gF, -⟩ := innerRep (h4 b)
    rw [hgp] at hgp'
    cases hgp'
    exact ⟨hrep, hctx, gM, gF⟩
  have P := fun b => parentFacts X.hsi (R b).2.1 (R b).2.2.1 (R b).2.2.2
    (Q812C.roData_of_loaded (hld b)) hg hj hsc hhd hmp
  have S := fun b => slotFacts X (R b).1 hsc48 hmp
  refine ⟨g, hgp, hsc, hx, X, hfl, hreq, X.idx32, fun b => Q812C.roData_of_loaded (hld b),
    fun b => (P b).2.1, fun b => (P b).1, fun b => (P b).2.2.2.1, fun b => (P b).2.2.2.2.1,
    fun b => (P b).2.2.1, fun b => (P b).2.2.2.2.2.1, fun b => (P b).2.2.2.2.2.2.1, fun b => (S b).1,
    fun b => (S b).2.1, (S false).2.2.1, by have := (S false).2.2.2.1; omega,
    fun n => by have := (S false).2.2.2.1; omega, (S false).2.2.2.2.1, (S false).2.2.2.2.2,
    ((P false).2.2.2.2.2.2.2).symm⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP42
/-!
# q812 `alloc_slot` (Brief T): the parent slot is a whole class-size slot (`NestMem.hreq`)

`stc_small`: a nested group's class (`size * cnt + 16 ≤ 2048`, so `q < 128`) is below 27;
`stride_class`: a group of a class below 27 is not trimmed (`StateInv`'s last conjunct), so its
stride is the class size `16 * size_classes[sc]`; `inner_lt27`: the inner class of the nested path
is below 27. Hence `enframe`'s `n = 16 * size_classes[j] - 4` fits the parent slot: `hreq_nest`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem stc_small : ∀ q, q < 128 → sizeToClassFromQ q < 27 := by
  decide +kernel

theorem stride_class {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (hsc : g.sc < 27) : g.stride = 16 * sizeClassUnits g.sc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c28⟩ := hsi
  have h3 := c28.2.2.1 g hg (by omega)
  unfold GroupDesc.stride groupStride
  rw [if_pos (show g.sc < 48 by omega)]
  split
  · rename_i hc
    exfalso
    simp at hc
    have := h3 hc.1 hc.2
    omega
  · unfold sizeClassStride UNIT; omega

theorem inner_lt27 {env : HeapEnv} {p p' : MArgs} {s T : Bool → State} (c : SC env p s)
    (hni : V4.K.NIvK env p s p' T) : p'.sc < 27 := by
  obtain ⟨X, HW, M, T0, w0, U, G, hT0, P, hside, hV, e1, -⟩ := hni
  rw [e1]
  apply stc_small
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  have : sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat * 16 + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm]; exact h'
  omega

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

/-- A byte of a `meta` slot in flight lies in a `meta_area` page (copy of `Q812AS.flight_meta`). -/
theorem fl_meta {st : MallocngState} (hsi : StateInv st) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {a : BitVec 64} (h : InFlight fl a) : InMetaArea st a := by
  obtain ⟨f, hf, hr⟩ := h
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := hfl.2 f hf
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  refine ⟨ma, hma, ?_⟩
  unfold InRange at hr ⊢
  rw [toNat_add_ofNat _ _ (by omega)] at hr
  omega

/-- A `meta_area` byte is read-write (copy of `Q812NF.meta_rw'`). -/
theorem ma_rw {m : Memory} {X : MallocngState} (h : ∀ ma ∈ X.metaAreas, MetaAreaRep m X.secret ma)
    {a : BitVec 64} (ha : InMetaArea X a) : IsRw m a := by
  obtain ⟨ma, hma, hr⟩ := ha
  have := (h ma hma).1 (a.toNat - ma.base.toNat) (by unfold InRange at hr; omega)
  have e : ma.base + BitVec.ofNat 64 (a.toNat - ma.base.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    unfold InRange at hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (show a.toNat - ma.base.toNat < 2 ^ 64 by omega)]
    rw [show ma.base.toNat + (a.toNat - ma.base.toNat) = a.toNat by omega]
    exact Nat.mod_eq_of_lt a.isLt
  rwa [e] at this

/-- `errno` lies in the image (copy of `Q812C.errno_image`). -/
theorem errno_img {a : BitVec 64} (h : InErrno a) : InImage a := by
  unfold InErrno InRange at h; unfold InImage InRange
  have e1 : errnoAddr.toNat = 0x10110ac := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem flight_frame {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ s : State}
    (hc : MCallPost env L st rs fl lo s₀ s) (hsi : StateInv st) (hsep : MSep env st rs)
    (hfl : FlightOk st fl) (hrep : ∀ ma ∈ st.metaAreas, MetaAreaRep s₀.mem st.secret ma)
    (hstk : ∀ a, stackBelow lo s₀.sp a → env.others a) {a : BitVec 64}
    (ha : InFlight fl a) :
    s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a ∧ s.mem.read8 a = s₀.mem.read8 a := by
  have hm := fl_meta hsi hfl ha
  have hs := hsep.1 a (Or.inr (Or.inl hm))
  apply hc.2.1 a
  rintro (⟨-, -, hf⟩ | h | ⟨hn, -⟩ | h | h)
  · exact hf ha
  · exact hs.2.2.2 (heapStatic_image h)
  · have := (ma_rw hrep hm).1; rw [this] at hn; cases hn
  · exact hs.2.2.1 (hstk a h)
  · exact hs.2.2.2 (errno_img h)

theorem bytes_keep {m₀ m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m₀ a bs)
    (hk : ∀ i, i < bs.length → m.perm (a + BitVec.ofNat 64 i) = m₀.perm (a + BitVec.ofNat 64 i) ∧
      m.vmMeta (a + BitVec.ofNat 64 i) = m₀.vmMeta (a + BitVec.ofNat 64 i) ∧
      m.read8 (a + BitVec.ofNat 64 i) = m₀.read8 (a + BitVec.ofNat 64 i)) : BytesAt m a bs := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hk i hi
  exact ⟨Q772.isRw_congr ⟨h1, h2⟩ (h i hi).1, h3.trans (h i hi).2⟩

/-- The bytes of a `meta` slot in flight are in flight. -/
theorem inFlight_of {st : MallocngState} (hsi : StateInv st) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {m : BitVec 64} (hm : m ∈ fl) {i : Nat} (hi : i < 40) : InFlight fl (m + BitVec.ofNat 64 i) := by
  refine ⟨m, hm, ?_⟩
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := hfl.2 m hm
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  have h1 : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat = ma.base.toNat + (24 + 40 * k) :=
    toNat_add_ofNat _ _ (by omega)
  have h2 : (ma.base + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 i).toNat =
      ma.base.toNat + (24 + 40 * k) + i := by
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega), h1]
  unfold InRange
  rw [h2, h1]
  omega

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

/-- alloc_meta's `meta` at the recursive call's return. -/
theorem nestMeta (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) :
    ∃ mA : BitVec 64, p'.fl = p.fl ++ [mA] ∧ (∀ b, (U b).regs.read 19#5 = mA) ∧
      (∀ b, U64At (U b).mem mA 0#64 ∧ U64At (U b).mem (mA + 8#64) 0#64) ∧
      (∀ b i, i < 40 → IsRw (U b).mem (mA + BitVec.ofNat 64 i)) := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  have hns : ¬ (mSecOut (pA p (s false) X) (fun i => i = 0#5) (T0 false)).regs 0#5 := by
    intro h
    simp [mSecOut, Arm64Ct.Secrets.afterCall, pA] at h
    exact c.s0 h
  have hUa : ∀ b, (Ua b).regs.read 0#5 = (Ua false).regs.read 0#5 := fun b => by
    cases b
    · rfl
    · exact (P.low.1 0#5 hns).symm
  have hmem : (Ua false).regs.read 0#5 ∈ p'.fl := by
    rw [e7]; exact List.mem_append_right _ (List.mem_singleton_self _)
  -- the frame of the inner call, at `T b` (memory of alloc_meta's return)
  have K : ∀ b i, i < 40 →
      (U b).mem.perm ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.perm ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) ∧
        (U b).mem.vmMeta ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.vmMeta ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) ∧
        (U b).mem.read8 ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.read8 ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) := by
    intro b i hi
    obtain ⟨v, hv, -⟩ := hV b
    have hB := (N.pre b).2.2.2.2.1
    have hTm : (T b).mem = (Ua b).mem := hv.mem
    rw [← hTm]
    exact flight_frame (h4 b).2.2.1 (N.pre b).1 hB.2.1 hB.2.2.2.2.2.2.2.2.2.2.1 hB.1.2.1
      (N.pre b).2.2.2.2.2.1.2.2 (inFlight_of (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1 hmem hi)
  refine ⟨(Ua false).regs.read 0#5, e7, fun b => ?_, fun b => ?_, fun b i hi => ?_⟩
  · obtain ⟨v, hv, hk, h30, -⟩ := hV b
    obtain ⟨a1, a2, a3, a4, a5⟩ := (h4 b).2.2.1.1
    rw [a4 19#5 (by decide) (by decide), hv.regs 19#5, hk.1, ← hUa b]; rfl
  · have A := (P.post b).2.2
    have z0 : U64At (Ua b).mem ((Ua b).regs.read 0#5) 0#64 := A.2.2.2.2.2.2.2.1
    have z8 : U64At (Ua b).mem ((Ua b).regs.read 0#5 + 8#64) 0#64 := A.2.2.2.2.2.2.2.2.1
    rw [hUa b] at z0 z8
    refine ⟨bytes_keep z0 (fun i hi => K b i (by simp [leBytes64] at hi; omega)),
      bytes_keep z8 (fun i hi => ?_)⟩
    have e : (Ua false).regs.read 0#5 + 8#64 + BitVec.ofNat 64 i =
        (Ua false).regs.read 0#5 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e]
    exact K b (8 + i) (by simp [leBytes64] at hi; omega)
  · obtain ⟨v, hv, -⟩ := hV b
    have hB := (N.pre b).2.2.2.2.1
    have hrw := ma_rw hB.1.2.1 (fl_meta (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1
      (inFlight_of (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1 hmem hi))
    obtain ⟨k1, k2, -⟩ := K b i hi
    rw [← hv.mem] at k1 k2
    exact Q772.isRw_congr ⟨k1, k2⟩ hrw

end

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

open Q812CI (GF tA regA_in tA_add)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live} {g : GroupDesc}
  {idx : Nat}

theorem meta_byte (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {i : Nat} (hi : i < 40) :
    InMetaArea st (mA + BitVec.ofNat 64 i) ∧ (mA + BitVec.ofNat 64 i).toNat < 2 ^ 48 ∧
      ¬ InImage (mA + BitVec.ofNat 64 i) := by
  have hma := fl_meta X.hsi hfl (inFlight_of X.hsi hfl hm hi)
  have := X.hsep.1 _ (Or.inr (Or.inl hma))
  exact ⟨hma, this.2.1, this.2.2.2⟩

theorem ctx_toNat : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl

theorem tA_m3 (G : BitVec 64) (S idx o : Nat) (ho : 3 ≤ o) :
    tA G S idx o + 0xfffffffffffffffd#64 = tA G S idx (o - 3) := by
  have e := tA_add G S idx (o - 3) 3
  rw [Nat.sub_add_cancel ho] at e
  rw [← e, BitVec.add_assoc]
  have : BitVec.ofNat 64 3 + 0xfffffffffffffffd#64 = 0#64 := by decide
  rw [this, BitVec.add_zero]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP47
/-!
# q812 `alloc_slot` (Brief T): the nested count (`NestMem.hc1`, `hcnt`)

`nestCnt`: a count `cnt ≤ 127` that `x20` holds at the recursive call's return (both runs) is the
nested path's count `c2 sc usage` (`x20 = c2` there, by `KR4`; `BitVec.ofNat 64` is injective
below `2^64`), so `2 ≤ cnt ≤ 32` (`c2_nest`), and the inner request and class are
`16 * (size * cnt) + 12` and `sizeToClassFromQ (size * cnt)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem nestCnt (c : SC env p s) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) :
    1 ≤ cnt ∧ cnt + 1 < 2 ^ 31 ∧ 2 ≤ cnt ∧ cnt ≤ 32 ∧
      p'.req = 16 * (sizeClassUnits p.sc * cnt) + 12 ∧
      p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * cnt) := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, -⟩ := hni
  obtain ⟨v, hv, hk, h30, -⟩ := hV false
  obtain ⟨a1, a2, a3, a4, a5⟩ := (h4 false).2.2.1.1
  obtain ⟨k19, k20, -⟩ := hk
  have hx : (U false).regs.read 20#5 = BitVec.ofNat 64 (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) := by
    rw [(a4 20#5 (by decide) (by decide)).trans (hv.regs 20#5), k20]
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  obtain ⟨b1, b2⟩ := c2_nest p.sc _ c.sc48 h'
  have he : cnt = c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat := by
    have := congrArg BitVec.toNat ((h20 false).symm.trans hx)
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  subst he
  exact ⟨by omega, by omega, b1, b2, e2, e1⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP48
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s `hhb` and `hFM` through `enframe`

- `off_fit`: `enframe`'s offset fits: `16 * off + 4 + n ≤ Z` and `off < 256`.
- `hhb_nest`: the byte `enframe` writes last (`P - 3`, header byte 1 at `16 * off + 1`) reads
  `(32 * ibHdrTag5 rem + idx)`'s low byte, the same value in both runs (`NestMem.hhb`).
- `bytes_wrote`: bytes outside a written region keep their `BytesAt`.
- `fm_nest`: a word at `mA + 0x20` (a `meta` in flight) is not touched by `enframe` (`NestMem.hFM`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tO tOff tOff0 tOff_le tRem tA_add enM rd_enM RegA wrote_enM)

theorem off_fit (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) {Z n : Nat} (hreq : n + 4 ≤ Z) :
    16 * tO B3 H16 C Z n + 4 + n ≤ Z ∧ tO B3 H16 C Z n < 256 := by
  have h0 : tOff0 B3 H16 C < 256 := by unfold tOff0; split <;> omega
  have := tOff_le _ ((Z - n - 4) / 16) h0
  unfold tO; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP50
/-!
# q812 `alloc_slot` (Brief T): the child's last slot header (`NestMem.hr`)

musl's `alloc_group` writes `p[UNIT + i*size - 4] = 0` for `i ≤ cnt`; for `i = cnt` this is the
child group's last 4 bytes, and when `size_classes[j] = size * cnt + 1` (and `off = 0`) it is the
byte just past the parent slot: `tA G Z idx Z`, the next slot's header (or the group's trailing
4 bytes). It is still in a group mapping:
- `ext_top`: every byte of a group's slots *with* the trailing 4 bytes,
  `[groupAddr, groupAddr + 16 + (lastIdx + 1) * stride)`, lies in a group mapping (`InTopGroup`):
  for a nested group this range lies in its parent's slot (`16 * off + nestedBytes + 4 ≤ stride`),
  for a mapped group `16 + (lastIdx + 1) * stride ≤ mapPages * 4096` (`GFacts.top`);
- `slotZ_rw`: the bytes `tA G Z idx c`, `c ≤ Z`, are read-write;
- **`hr_nest`**: `NestMem.hr`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM rw_enM)

theorem ext_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n →
      InRange g.groupAddr (16 + (g.lastIdx + 1) * g.stride) a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    have F := gfacts (si_wf hsi g hg)
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      have hc := hp
      obtain ⟨hpm, -, hmp0, hdep, idx, hidx, off, hs, hb, haddr⟩ := hc
      have h1 := slotAddr_toNat hsi hpm hidx off (by omega)
      rw [← haddr] at h1
      have Fp := gfacts (si_wf hsi p hpm)
      have hm := mul_succ_le (S := p.stride) (show idx < p.lastIdx + 1 by have := Fp.len; omega)
      have hfp : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
      have := F.fp
      apply ih p hpm (by omega)
      unfold InRange at ha ⊢
      omega
    · have := F.top (by omega)
      have hfp : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [show 0 < g.mapPages by omega]
      exact ⟨g, hg, by omega, by unfold InRange at ha ⊢; omega⟩

theorem slotZ_rw {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {s : State}
    (hrep : MRep s (clS st g.groupId idx)) {c : Nat} (hc : c ≤ g.stride) :
    IsRw s.mem (tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hm := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp; have := F.bound
  have ht : (tA g.groupAddr g.stride idx c).toNat = g.groupAddr.toNat + (12 + idx * g.stride + c) :=
    toNat_add_ofNat _ _ (by omega)
  apply Q812Rq.rw_top hrep
  apply top_cl.2
  exact ext_top X.hsi _ g X.hg (Nat.lt_succ_self _) (by unfold InRange; rw [ht]; omega)

theorem st_addr (G : BitVec 64) (Z idx o i S : Nat) :
    tA G Z idx o + 0xc#64 + BitVec.ofNat 64 i * BitVec.ofNat 64 S = tA G Z idx (o + 12 + i * S) := by
  rw [BitVec.ofNat_mul_ofNat, show (0xc#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, tA_add, tA_add]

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

open Q812CI (GF tA tA_add top_cl clS enM rw_enM RegA wrote_enM rw_wS)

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

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem slot_top (X : GF env st rs L g idx) {c : Nat} (hc : c ≤ g.stride) :
    InTopGroup st (tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hm := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp; have := F.bound
  have ht : (tA g.groupAddr g.stride idx c).toNat = g.groupAddr.toNat + (12 + idx * g.stride + c) :=
    toNat_add_ofNat _ _ (by omega)
  exact ext_top X.hsi _ g X.hg (Nat.lt_succ_self _) (by unfold InRange; rw [ht]; omega)

theorem rwn_slot {m : Memory} {G : BitVec 64} {Z idx : Nat} (h : ∀ c, c ≤ Z → IsRw m (tA G Z idx c))
    {c n : Nat} (hc : c + n ≤ Z + 1) : Q772.RwN m (tA G Z idx c) n := fun i hi => by
  rw [tA_add]; exact h _ (by omega)

theorem rwn_meta {m : Memory} {mA : BitVec 64} (h : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i))
    {k n : Nat} (hkn : k + n ≤ 40) : Q772.RwN m (mA + BitVec.ofNat 64 k) n := fun i hi => by
  rw [addk]; exact h _ (by omega)

end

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
-- module Solutions.Q851L.Q851.AllocSlot_NP71
/-!
# q812 `alloc_slot` (Brief T): the nested path's stores with an exact footprint

`WS`: the bytes the nested path stores: the parent slot's bytes `tA G Z idx c` for `c ≤ Z`, the
new `meta`'s `40` bytes, `ctx.usage_by_class[sc]` and `ctx.active[sc]`. (`WB`/`WC` used the whole
group mapping; `MemFrame` needs the exact bytes.)
- **`wrote_fineL`**, **`wrote_fine`**: `Wrote WS` from the return memory to `nMF`'s shape;
- `nix_hdr`; `slot_noLive`: no parent-slot byte `c < Z` is live;
- **`meta_noFlight`**: no byte of a `meta` appended to the flight list is in flight before
  (carved `meta`s of `4096`-aligned pages are `40` bytes apart).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add enM wrote_enM RegA)

theorem insS {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc c n : Nat} (hc : c + n ≤ Z + 1) :
    Q772.InSet (WS G Z idx mA sc) (tA G Z idx c) n := fun i hi => by
  rw [tA_add]; exact Or.inl ⟨c + i, by omega, rfl⟩

theorem insM {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc k n : Nat} (hkn : k + n ≤ 40) :
    Q772.InSet (WS G Z idx mA sc) (mA + BitVec.ofNat 64 k) n := fun i hi =>
  Or.inr (Or.inl ⟨k + i, by omega, addk mA k i⟩)

theorem wrote_fineL {m : Memory} {G : BitVec 64} {Z idx : Nat}
    (hrw : ∀ c, c ≤ Z → IsRw m (tA G Z idx c)) {mA : BitVec 64} {sc : Nat}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ Z) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ Z)
    (FM : BitVec 64) (hb : BitVec 8) :
    ∀ k, k ≤ cnt + 1 → Q772.Wrote (WS G Z idx mA sc) m
      (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb) (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) k) := by
  have W1 : Q772.Wrote (WS G Z idx mA sc) m (enM G Z idx n off m) :=
    (wrote_enM hfit hn fun c hc => hrw c (by omega)).mono fun a ⟨c, hc, he⟩ =>
      Or.inl ⟨c, by omega, he⟩
  have W2 : Q772.Wrote (WS G Z idx mA sc) m (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb) := by
    unfold mN1
    have w := wrote_step W1 .X64 (FM &&& 4095#64) (insM (k := 32) (by decide))
      (rwn_meta hM (k := 32) (by decide))
    rw [tA_m3 _ _ _ _ ho3]
    exact wrote_step w .B8 _ (insS (by simp [MemWidth.bytes]; omega))
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))
  intro k
  induction k with
  | zero => intro _; exact W2
  | succ k ih =>
    intro hk
    have hk' := Nat.mul_le_mul_right S (show k ≤ cnt by omega)
    rw [mLp, st_addr]
    exact wrote_step (ih (by omega)) .B8 _ (insS (by simp [MemWidth.bytes]; omega))
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))

theorem wrote_fine {m : Memory} {G : BitVec 64} {Z idx : Nat}
    (hrw : ∀ c, c ≤ Z → IsRw m (tA G Z idx c)) {mA : BitVec 64}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {sc : Nat}
    (hU : Q772.RwN m (uAd sc) 8) (hA : Q772.RwN m (aAd sc) 8) {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ Z) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ Z)
    (ho16 : o + 16 ≤ Z) (FM : BitVec 64) (hb : BitVec 8) (u x28 a1 c2 : BitVec 64) (hb2 : BitVec 8)
    (H : BitVec 16) :
    Q772.Wrote (WS G Z idx mA sc) m
      (mC (mB (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb)
        (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) mA
        (tA G Z idx o) sc u x28 a1 c2 hb2 H) mA sc) := by
  have WLm := wrote_fineL (sc := sc) hrw hM hfit hn ho3 ho FM hb (cnt + 1) (Nat.le_refl _)
  have iU : Q772.InSet (WS G Z idx mA sc) (uAd sc) 8 := fun i hi => Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have iA : Q772.InSet (WS G Z idx mA sc) (aAd sc) 8 := fun i hi => Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have e8 : tA G Z idx o + 8#64 = tA G Z idx (o + 8) := tA_add _ _ _ _ _
  have WBm : Q772.Wrote (WS G Z idx mA sc) m (mB (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb)
      (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) mA (tA G Z idx o) sc u x28 a1 c2 hb2 H) := by
    unfold mB mB6
    rw [e8]
    exact wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step
      (wrote_step WLm .X64 _ iU hU) .W32 _ (insM (k := 24) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .X64 _ (insM (k := 16) (n := 8) (by omega)) (rwn_meta hM (n := 8) (by omega)))
      .W32 _ (insM (k := 28) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .X64 _ (insS (c := o) (n := 8) (by omega)) (rwn_slot hrw (n := 8) (by omega)))
      .B8 _ (insS (c := o + 8) (n := 1) (by omega)) (rwn_slot hrw (n := 1) (by omega)))
      .W32 _ (insM (k := 24) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .H16 _ (insM (k := 32) (n := 2) (by omega)) (rwn_meta hM (n := 2) (by omega))
  unfold mC
  have w1 := WBm.trans (Q772.Wrote.w64 mA (fun i hi => Or.inr (Or.inl ⟨i, by omega, rfl⟩))
    (WBm.rwN (fun i hi => hM i (by omega))))
  have w2 := w1.trans (Q772.Wrote.w64 mA (fun i hi => Or.inr (Or.inl ⟨8 + i, by omega, addk mA 8 i⟩))
    (w1.rwN (rwn_meta hM (k := 8) (n := 8) (by omega))))
  exact wrote_step w2 .X64 mA iA hA

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP72
/-!
# q812 `alloc_slot` (Brief T): `MemFrame` on the nested path

- `regChain`: a region byte of the inner call's output state is a region byte at entry or was
  unmapped at entry (inner `RegNew`, alloc_meta's, the prologue's `GM`).
- `wrote_fineF`: the final memory is the return memory with exactly `WS` written.
- **`nestMF`**: `MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b)`, given that the
  parent slot's end byte `tA G Z idx Z` is not live (`hZ`; the child's end marker lands there
  exactly when the child fills the parent slot): a byte outside the outer footprint is outside
  `WS`, the inner call's footprint, alloc_meta's footprint and the prologue's writes.
- **`NestFin8`**: the residual `hZ` and `MBody`; `nestFin7_of`; **`allocSlot_dev10`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS)

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

set_option maxHeartbeats 1000000 in
/-- The final memory: the return memory with exactly `WS` written. -/
theorem wrote_fineF (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (hld : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (b : Bool) :
    GF env w.st w.rs p'.L g w.idx ∧ FlightOk w.st p'.fl ∧
      Q772.Wrote (WS g.groupAddr g.stride w.idx mA p.sc) (U b).mem (nMF U g w p'.sc p.sc mA FM cnt b) := by
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) hld (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨mA', e7, h19, hz08, hMrw⟩ := nestMeta c N hni h4
  have emA : mA' = mA := by
    have := List.append_cancel_left (e7.symm.trans hmA)
    simpa using this
  subst emA
  have R : MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st := by
    obtain ⟨g2, hgp2, -, -, -, -, -, -, hrep, hctx, -⟩ := innerRep (h4 b).2.2
    rw [hgp] at hgp2
    cases hgp2
    exact ⟨hrep, hctx⟩
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hQ : cnt * (sizeClassUnits p.sc * 16) = 16 * (sizeClassUnits p.sc * cnt) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hcf : 4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) ≤ g.stride := by
    rw [hQ]; unfold nN at hfit'; rw [kreq] at hreq; omega
  have hUc : 1 ≤ sizeClassUnits p.sc := (Q812C.units_le p.sc hsc48).1
  have hQ2 : 2 ≤ sizeClassUnits p.sc * cnt := by
    have := Nat.mul_le_mul hUc k3; omega
  have ho16 : 4 + 16 * nOff U g w p'.sc + 16 ≤ g.stride := by rw [hQ] at hcf; omega
  have hrw' : ∀ c', c' ≤ g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun c' hc' => slotZ_rw X R.1 hc'
  have hus : U64At (U b).mem (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64) :=
    R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hact : U64At (U b).mem (aAd p.sc) (activeHeadMeta w.st p.sc) := R.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hUrw : Q772.RwN (U b).mem (uAd p.sc) 8 := fun i hi => (hus i (by simp [leBytes64]; omega)).1
  have hArw : Q772.RwN (U b).mem (aAd p.sc) 8 := fun i hi => (hact i (by simp [leBytes64]; omega)).1
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hn1 : 1 ≤ nN p'.sc := by omega
  exact ⟨X, hfl, wrote_fine (n := nN p'.sc) (off := nOff U g w p'.sc) (o := 4 + 16 * nOff U g w p'.sc)
    (cnt := cnt) (S := sizeClassUnits p.sc * 16) hrw' (hMrw b) hUrw hArw hfit' hn1 (by omega) hcf ho16 FM
    (nHb U g w p'.sc) (w.st.usageByClass.getD p.sc 0#64) (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 (cnt - 1))
    (BitVec.ofNat 64 (cnt - 1))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA' + 0x20#64))⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP82
/-!
# q812 `alloc_slot` (Brief T): slot-boundary bytes are zero

Under `GroupRep`, the byte at offset `12 + j * stride` of a group, `1 ≤ j ≤ lastIdx + 1`, is `0`:
for `j ≤ lastIdx` it is slot `j`'s `slot - 4` byte (`SlotRep` asks `0` there for every status); for
`j = lastIdx + 1` it is the end canary (`0` when `GroupRep` asks for it), or, past a nested group its
slots fill, the `pEnd` byte of its parent slot (`0` when the slack is positive) or, with no slack,
the parent's next boundary byte (induction on the nesting depth).
- `GParts`, `gparts_cl`; `slot_m4_zero`; `bnd_step`, **`bnd_zero`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add clS cmG clG)

theorem gparts_cl {m : Memory} {gid idx : Nat} {h : GroupDesc} (hg : GroupRep m (clG gid idx h)) :
    GParts m h := by
  unfold clG at hg
  split at hg
  · dsimp only [GroupRep] at hg
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13⟩ := hg
    exact ⟨fun k hk => h11 k hk, fun hp => (h12 hp).1, h13⟩
  · dsimp only [GroupRep] at hg
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13⟩ := hg
    exact ⟨fun k hk => h11 k hk, fun hp => (h12 hp).1, h13⟩

theorem bytesAt_zero0 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (hb : 0 < bs.length)
    (h : BytesAt m a bs) (h0 : bs[0] = 0#8) : m.read8 a = 0#8 := by
  have := (h 0 hb).2
  rw [show a + BitVec.ofNat 64 0 = a by simp] at this
  rw [this, h0]

theorem slot_m4_zero {m : Memory} {h : GroupDesc} {sl : SlotStatus} {k : Nat} (hs : SlotRep m h sl k) :
    m.read8 (h.groupAddr + BitVec.ofNat 64 (12 + k * h.stride)) = 0#8 := by
  rw [← sa_sub4]
  cases sl with
  | free o =>
    cases o with
    | none =>
      dsimp only [SlotRep] at hs
      exact bytesAt_zero0 (by simp) hs rfl
    | some p =>
      obtain ⟨b3, o16⟩ := p
      dsimp only [SlotRep] at hs
      exact bytesAt_zero0 (by simp) hs rfl
  | userAlloc aid req off =>
    dsimp only [SlotRep] at hs
    have hp := hs.1
    unfold SlotPrefixRep at hp
    split at hp
    · exact bytesAt_zero0 (by simp [ibHeaderBytes]) hp (by simp [ibHeaderBytes])
    · exact bytesAt_zero0 (by simp) hp.1 rfl
  | nestedGroup gid preq off =>
    dsimp only [SlotRep] at hs
    have hp := hs.1
    unfold SlotPrefixRep at hp
    split at hp
    · exact bytesAt_zero0 (by simp) hp rfl
    · exact bytesAt_zero0 (by simp) hp.1 rfl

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
open Q812CI (GF tA tA_add enM wrote_enM RegA rw_enM rd_enM tRem)

theorem tA_ne (G : BitVec 64) {Z idx c1 c2 : Nat} (hne : c1 ≠ c2) (h1 : c1 ≤ Z) (h2 : c2 ≤ Z)
    (hZ : Z < 2 ^ 64) : tA G Z idx c1 ≠ tA G Z idx c2 := by
  unfold tA
  generalize 12 + idx * Z = K
  intro h
  have h3 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h3
  omega

theorem insSE {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc c n e : Nat} (hc : c + n ≤ Z + 1)
    (he : e ≤ Z) (hZ : Z < 2 ^ 64) (hE : ∀ i, i < n → c + i ≠ e) :
    Q772.InSet (WSE G Z idx mA sc (tA G Z idx e)) (tA G Z idx c) n := fun i hi => by
  rw [tA_add]; exact ⟨Or.inl ⟨c + i, by omega, rfl⟩, tA_ne G (hE i hi) (by omega) he hZ⟩

theorem insME {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc k n : Nat} {E : BitVec 64} (hkn : k + n ≤ 40)
    (hMB : ∀ j, j < 40 → mA + BitVec.ofNat 64 j ≠ E) :
    Q772.InSet (WSE G Z idx mA sc E) (mA + BitVec.ofNat 64 k) n := fun i hi => by
  rw [addk]; exact ⟨Or.inr (Or.inl ⟨k + i, by omega, rfl⟩), hMB _ (by omega)⟩

set_option maxHeartbeats 1000000 in
/-- `mB` and `mC` keep a parent-slot byte off `[o, o + 9)`. -/
theorem post_keep {M' : Memory} {G : BitVec 64} {Z idx : Nat} (hZ : Z < 2 ^ 64)
    (hrw' : ∀ c, c ≤ Z → IsRw M' (tA G Z idx c)) {mA : BitVec 64}
    (hM2 : ∀ i, i < 40 → IsRw M' (mA + BitVec.ofNat 64 i)) {sc : Nat}
    (hU' : Q772.RwN M' (uAd sc) 8) (hA' : Q772.RwN M' (aAd sc) 8) {e o : Nat} (he : e ≤ Z)
    (heo : e < o ∨ o + 9 ≤ e)
    (hMB : ∀ j, j < 40 → mA + BitVec.ofNat 64 j ≠ tA G Z idx e)
    (hUB : ∀ j, j < 8 → uAd sc + BitVec.ofNat 64 j ≠ tA G Z idx e)
    (hAB : ∀ j, j < 8 → aAd sc + BitVec.ofNat 64 j ≠ tA G Z idx e)
    (ho16 : o + 16 ≤ Z) (u x28 a1 c2 : BitVec 64) (hb2 : BitVec 8) (H : BitVec 16) :
    (mC (mB M' mA (tA G Z idx o) sc u x28 a1 c2 hb2 H) mA sc).read8 (tA G Z idx e) = M'.read8 (tA G Z idx e) := by
  have iU : Q772.InSet (WSE G Z idx mA sc (tA G Z idx e)) (uAd sc) 8 := fun i hi =>
    ⟨Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)), hUB i hi⟩
  have iA : Q772.InSet (WSE G Z idx mA sc (tA G Z idx e)) (aAd sc) 8 := fun i hi =>
    ⟨Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)), hAB i hi⟩
  have e8 : tA G Z idx o + 8#64 = tA G Z idx (o + 8) := tA_add _ _ _ _ _
  have WBm : Q772.Wrote (WSE G Z idx mA sc (tA G Z idx e)) M' (mB M' mA (tA G Z idx o) sc u x28 a1 c2 hb2 H) := by
    unfold mB mB6
    rw [e8]
    exact wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step
      (wrote_step (Q772.Wrote.refl _ M') .X64 _ iU hU')
      .W32 _ (insME (k := 24) (n := 4) (by omega) hMB) (rwn_meta hM2 (n := 4) (by omega)))
      .X64 _ (insME (k := 16) (n := 8) (by omega) hMB) (rwn_meta hM2 (n := 8) (by omega)))
      .W32 _ (insME (k := 28) (n := 4) (by omega) hMB) (rwn_meta hM2 (n := 4) (by omega)))
      .X64 _ (insSE (c := o) (n := 8) (by omega) he hZ (fun i hi => by omega))
        (rwn_slot hrw' (n := 8) (by omega)))
      .B8 _ (insSE (c := o + 8) (n := 1) (by simp [MemWidth.bytes]; omega) he hZ
        (fun i hi => by simp [MemWidth.bytes] at hi; omega)) (rwn_slot hrw' (n := 1) (by omega)))
      .W32 _ (insME (k := 24) (n := 4) (by omega) hMB) (rwn_meta hM2 (n := 4) (by omega)))
      .H16 _ (insME (k := 32) (n := 2) (by omega) hMB) (rwn_meta hM2 (n := 2) (by omega))
  unfold mC
  have w1 := WBm.trans (Q772.Wrote.w64 mA (by
      have := insME (G := G) (Z := Z) (idx := idx) (sc := sc) (k := 0) (n := 8) (by omega) hMB
      simpa using this)
    (WBm.rwN (by have := rwn_meta hM2 (k := 0) (n := 8) (by omega); simpa using this)))
  have w2 := w1.trans (Q772.Wrote.w64 mA (insME (k := 8) (n := 8) (by omega) hMB)
    (w1.rwN (rwn_meta hM2 (k := 8) (n := 8) (by omega))))
  have W := wrote_step w2 .X64 mA iA hA'
  exact W.rd _ (fun h => h.2 rfl)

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

theorem v_av : ∀ c, c < 33 → 2 ≤ c →
    (sub1V (avV (BitVec.ofNat 64 (c - 1)))).truncate 32 = BitVec.ofNat 32 (2 ^ (c - 1 + 1) - 1) &&& ~~~(1#32 <<< 0) := by
  decide

theorem v_fr : ∀ c, c < 33 → 2 ≤ c →
    (frV (BitVec.ofNat 64 (c - 1)) (BitVec.ofNat 64 (c - 1))).truncate 32 = 0#32 := by
  decide

theorem v_hd (x a : BitVec 64) : (bfi5 x a).truncate 8 &&& 0x1f#8 = a.truncate 8 &&& 0x1f#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bfi5, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  rcases i with _|_|_|_|_|_|_|_|i <;> simp_all <;> omega

theorem v_hd5 : ∀ c, c < 32 → (BitVec.ofNat 64 c).truncate 8 &&& 0x1f#8 = BitVec.ofNat 8 (c % 32) := by
  decide

theorem v_fm (FM : BitVec 64) (k : Nat) (hk1 : 2 ≤ k) (hk : k < 8) : (FM &&& 4095#64).extractLsb' (8 * k) 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_zero]
  simp [hi]
  intro _
  rw [BitVec.getLsbD_ofNat]
  simp
  intro _
  apply Nat.testBit_lt_two_pow
  calc 4095 < 2 ^ 12 := by decide
    _ ≤ 2 ^ (8 * k + i) := Nat.pow_le_pow_right (by decide) (by omega)

theorem v_pk : ∀ sc, sc < 48 → ∀ c, c < 32 →
    orr0 (orrL6 (orr32 (and32 (BitVec.ofNat 64 c) 31#64) 32#64) (and32 (BitVec.ofNat 64 sc) 63#64)) 0#64 =
      packMetaFlags c true sc 0 := by
  decide

theorem v_pk_lt : ∀ sc, sc < 48 → ∀ c, c < 32 → (packMetaFlags c true sc 0).toNat < 4096 := by
  decide

theorem v_H (H : BitVec 16) (h : H.toNat < 4096) : and32 (BitVec.setWidth 64 H) 4294963200#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [and32, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases h12 : i < 12
  · rw [BitVec.getLsbD_ofNat]
    simp only [Bool.and_eq_false_iff]
    right; right
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i <;> first | rfl | omega
  · have : H.getLsbD i = false := by
      rw [BitVec.getLsbD]
      apply Nat.testBit_lt_two_pow
      calc H.toNat < 2 ^ 12 := by omega
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [this]

theorem ext_hi {x : BitVec 64} (hx : x.toNat < 4096) {k : Nat} (hk : 2 ≤ k) : x.extractLsb' (8 * k) 8 = 0#8 := by
  have hlt : x.toNat < 2 ^ (8 * k) :=
    calc x.toNat < 2 ^ 12 := by omega
      _ ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.zero_mod]
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

/-! ## Reads through the stores -/

theorem rw_w64 {m : Memory} {a : BitVec 64} (ea x : BitVec 64) (h : IsRw m a) : IsRw (m.write64 ea x) a :=
  rw_wS (m := m) .X64 ea x h

section
variable {M2 : Memory} {mA base : BitVec 64} {sc : Nat} {u x28 a1 c2 : BitVec 64} {hb : BitVec 8} {H : BitVec 16}

theorem rw_fin {a : BitVec 64} (h : IsRw M2 a) :
    IsRw (mC (mB M2 mA base sc u x28 a1 c2 hb H) mA sc) a := by
  unfold mC mB mB6
  have h1 := rw_wS .X64 (uAd sc) (u + x28) h
  have h2 := rw_wS .W32 (mA + 0x18#64) (avV a1) h1
  have h3 := rw_wS .X64 (mA + 0x10#64) base h2
  have h4 := rw_wS .W32 (mA + 0x1c#64) (frV a1 c2) h3
  have h5 := rw_wS .X64 base mA h4
  have h6 := rw_wS .B8 (base + 8#64) (hdV hb a1) h5
  have h7 := rw_wS .W32 (mA + 0x18#64) (sub1V (avV a1)) h6
  have h8 := rw_wS .H16 (mA + 0x20#64) (w2V sc c2 H) h7
  exact rw_wS _ _ _ (rw_w64 _ _ (rw_w64 _ _ h8))
end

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

set_option maxHeartbeats 2000000 in
theorem ch_flags_hi (C : CH M2 G Z idx o mA sc) (h : BytesAt M2 (mA + 34#64) (List.replicate 6 0#8)) :
    BytesAt (mC (mB M2 mA (tA G Z idx o) sc u x28 a1 c2 hb H) mA sc) (mA + 34#64) (List.replicate 6 0#8) := by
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
-- module Solutions.Q851L.Q851.AllocSlot_NP90
/-!
# q812 `alloc_slot` (Brief T): the child's slots, end byte and flags word

- `mLp_tgt`, `bytes_mLp`: the child's markers (`mLp`) are `0` and keep other bytes;
- **`ch_slot`**: the `slot - 4` byte of every child slot and the child's end byte are `0`;
- `trunc_ext`, `fm_lo`; **`ch_flags`**: the flags word from its low half (`segB`) and the rest (`0`,
  from `alloc_meta`'s `FM & 4095`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add enM rw_wS rd_wS_ne)

theorem mLp_tgt {M : Memory} {a st : BitVec 64} :
    ∀ k, ∀ i, i < k → (mLp M a st k).read8 (a + BitVec.ofNat 64 i * st) = 0#8
  | 0, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    rw [mLp]
    simp only [Mem.writeSized]
    rw [Q772.read8_write8]
    split
    · rfl
    · rename_i hne
      have : i < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact h
        · exact absurd (by rw [h]) hne
      exact mLp_tgt k i this

theorem bytes_mLp {M : Memory} {a A st : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt M a bs) :
    ∀ k, (∀ i, i < bs.length → ∀ t, t < k → a + BitVec.ofNat 64 i ≠ A + BitVec.ofNat 64 t * st) →
      BytesAt (mLp M A st k) a bs
  | 0, _ => h
  | k + 1, hd => by
    rw [mLp]
    exact bytes_wS .B8 _ _ (bytes_mLp h k fun i hi t ht => hd i hi t (by omega))
      (fun i hi j hj => by
        have : j = 0 := by simp [MemWidth.bytes] at hj; omega
        subst this
        simpa using hd i hi k (by omega))

section
variable {M2 : Memory} {G : BitVec 64} {Z idx o : Nat} {mA : BitVec 64} {sc : Nat}
  {u x28 a1 c2 : BitVec 64} {hb : BitVec 8} {H : BitVec 16}

/-- The child's `slot - 4` bytes and end byte. -/
theorem ch_slot {M1 : Memory} {S cnt : Nat}
    (C : CH (mLp M1 (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) G Z idx o mA sc)
    (hU : Q772.RwN (mLp M1 (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) (uAd sc) 8)
    (hA : Q772.RwN (mLp M1 (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) (aAd sc) 8)
    {k : Nat} (hk : k ≤ cnt) (hkZ : o + 12 + k * S ≤ Z) :
    BytesAt (mC (mB (mLp M1 (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) mA (tA G Z idx o) sc
      u x28 a1 c2 hb H) mA sc) (tA G Z idx (o + 12 + k * S)) [0#8] := by
  have ho := C.ho
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  obtain rfl : i = 0 := by omega
  rw [← add0]
  refine ⟨rw_fin (C.rS _ hkZ), ?_⟩
  rw [post_keep C.hZ C.rS C.rM hU hA (e := o + 12 + k * S) (o := o) hkZ (by omega) (C.MS _ hkZ)
    (C.US _ hkZ) (C.AS _ hkZ) C.ho u x28 a1 c2 hb H]
  rw [← st_addr]
  exact mLp_tgt (cnt + 1) k (by omega)

theorem trunc_ext (v : BitVec 64) {i : Nat} (hi : i < 2) :
    (v.truncate 16).extractLsb' (8 * i) 8 = v.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hj]
  omega

/-- The flags word from its two halves. -/
theorem ch_flags {m : Memory} {mA v : BitVec 64} {sc c : Nat} (hsc : sc < 48) (hc : c < 32)
    (hlo : BytesAt m (mA + 32#64) (leBytes16 ((w2V sc (BitVec.ofNat 64 c) H).truncate 16)))
    (hhi : BytesAt m (mA + 34#64) (List.replicate 6 0#8))
    (hH : and32 (BitVec.setWidth 64 H) 4294963200#64 = 0#64) :
    U64At m (mA + 32#64) (packMetaFlags c true sc 0) := by
  have hw : w2V sc (BitVec.ofNat 64 c) H = packMetaFlags c true sc 0 := by
    unfold w2V; rw [hH]; exact v_pk sc hsc c hc
  rw [hw] at hlo
  have hlt := v_pk_lt sc hsc c hc
  intro i hi
  simp only [leBytes64, List.length_cons, List.length_nil] at hi
  by_cases h2 : i < 2
  · have := hlo i (by simp [leBytes16]; omega)
    refine ⟨this.1, this.2.trans ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa [leBytes16, leBytes64] using trunc_ext (packMetaFlags c true sc 0) (i := 0) (by omega)
    · simpa [leBytes16, leBytes64] using trunc_ext (packMetaFlags c true sc 0) (i := 1) (by omega)
  · have := hhi (i - 2) (by simp; omega)
    have ea : mA + 34#64 + BitVec.ofNat 64 (i - 2) = mA + 32#64 + BitVec.ofNat 64 i := by
      rw [addk, addk]; congr 2; omega
    rw [ea] at this
    refine ⟨this.1, this.2.trans ?_⟩
    simp only [List.getElem_replicate]
    have e := ext_hi hlt (k := i) (by omega)
    rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [leBytes64] using e.symm

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP91
/-!
# q812 `alloc_slot` (Brief T): residual `R3` (the child's `GroupRep`) discharged

- **`child_fineF`**: the child's `GroupRep` in `nMF`'s memory, from `ch_*` (NP89-90), the values
  (`v_*`, NP88) and `alloc_meta`'s `FM & 4095` in the flags word;
- `nestFin18_of`, **`allocSlot_dev21`**: `ml2_allocSlotOk_v2` from `FastKX`, `AvKX` and `GrpMap` only.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add clS cmG clG)

theorem st_nest (D : GroupDesc) (h : D.sc < 48) (h0 : D.mapPages = 0) :
    D.stride = sizeClassUnits D.sc * 16 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT; simp [h, h0]

theorem sa_nest (D : GroupDesc) (k : Nat) (h : D.sc < 48) (h0 : D.mapPages = 0) :
    D.slotAddr k = D.groupAddr + BitVec.ofNat 64 (16 + k * (sizeClassUnits D.sc * 16)) := by
  unfold GroupDesc.slotAddr; rw [st_nest D h h0]

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

set_option maxHeartbeats 4000000 in
theorem child_fineF (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (hld : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (b : Bool) :
    GroupRep (nMF U g w p'.sc p.sc mA FM cnt b)
      { niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA with
        availMask := (niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA).availMask &&&
          ~~~(1#32 <<< 0) } := by
  have W := (wrote_fineF c N hni hld h4 cnt hc h20 hgp hmA FM b).2.2
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, hi32, -⟩ := nestPreMem (fun b => (h4 b).2.2) hld (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨mA', e7, h19, hz08, hMrw⟩ := nestMeta c N hni h4
  have emA : mA' = mA := by
    have := List.append_cancel_left (e7.symm.trans hmA)
    simpa using this
  subst emA
  have R : MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st := by
    obtain ⟨g2, hgp2, -, -, -, -, -, -, hrep, hctx, -⟩ := innerRep (h4 b).2.2
    rw [hgp] at hgp2
    cases hgp2
    exact ⟨hrep, hctx⟩
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hQ : cnt * (sizeClassUnits p.sc * 16) = 16 * (sizeClassUnits p.sc * cnt) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hcf : 4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) ≤ g.stride := by
    rw [hQ]; unfold nN at hfit'; rw [kreq] at hreq; omega
  have hUc : 1 ≤ sizeClassUnits p.sc := (Q812C.units_le p.sc hsc48).1
  have hQ2 : 2 ≤ sizeClassUnits p.sc * cnt := by
    have := Nat.mul_le_mul hUc k3; omega
  have ho16 : 4 + 16 * nOff U g w p'.sc + 16 ≤ g.stride := by rw [hQ] at hcf; omega
  have hrw' : ∀ c', c' ≤ g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun c' hc' => slotZ_rw X R.1 hc'
  have hus : U64At (U b).mem (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64) :=
    R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hact : U64At (U b).mem (aAd p.sc) (activeHeadMeta w.st p.sc) := R.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hUrw : Q772.RwN (U b).mem (uAd p.sc) 8 := fun i hi => (hus i (by simp [leBytes64]; omega)).1
  have hArw : Q772.RwN (U b).mem (aAd p.sc) 8 := fun i hi => (hact i (by simp [leBytes64]; omega)).1
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hn1 : 1 ≤ nN p'.sc := by omega
  have F := X.F
  have hZ : g.stride < 2 ^ 64 := by have := F.bound; have := X.reg_lt; omega
  have htop := slot_top X (Nat.le_refl g.stride)
  have hniB := (X.hsep.1 _ (Or.inl htop)).2.2.2
  have hmf : mA' ∈ p'.fl := by rw [hmA]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hMB : ∀ e, e ≤ g.stride → ∀ j, j < 40 → mA' + BitVec.ofNat 64 j ≠ tA g.groupAddr g.stride w.idx e := by
    intro e he j hj hq
    have htop := slot_top X he
    have h3 := X.hsep.2.2.1 _ htop
    rw [← hq] at h3
    rcases X.hsep.2.2.2.2.2.1 _ (meta_byte X hfl hmf hj).1 with h4 | h4
    · exact h3.1 h4
    · exact h3.2 h4
  have hUB : ∀ e, e ≤ g.stride → ∀ j, j < 8 → uAd p.sc + BitVec.ofNat 64 j ≠ tA g.groupAddr g.stride w.idx e :=
    fun e he j hj hq => (X.hsep.1 _ (Or.inl (slot_top X he))).2.2.2
      (hq ▸ heapStatic_image (hs_uAd p.sc j hsc48 hj))
  have hAB : ∀ e, e ≤ g.stride → ∀ j, j < 8 → aAd p.sc + BitVec.ofNat 64 j ≠ tA g.groupAddr g.stride w.idx e :=
    fun e he j hj hq => (X.hsep.1 _ (Or.inl (slot_top X he))).2.2.2
      (hq ▸ heapStatic_image (hs_aAd p.sc j hsc48 hj))
  have hGb : g.groupAddr.toNat + 12 + w.idx * g.stride + g.stride < 2 ^ 64 := by
    have := F.bound; have := X.reg_lt; omega
  have hgr := R.1.2.2.2.1
  have P : ∀ h ∈ w.st.groups, GParts (U b).mem h := fun h hh =>
    gparts_cl (hgr _ (List.mem_map_of_mem hh))
  have hz : (U b).mem.read8 (tA g.groupAddr g.stride w.idx 0) = 0#8 := by
    have := slot_m4_zero ((P g X.hg).slot w.idx X.hidx)
    unfold tA; rw [Nat.add_zero]; exact this
  have hs := Q812CI.enM_slotRep (aid := 0) (g := g) rfl rfl hGb (fun c hc => hrw' c (by omega)) hz hfit' hn1 hi32
  have hcnt : 12 + cnt * (sizeClassUnits p.sc * 16) ≤ nN p'.sc := by
    rw [hQ]; unfold nN; rw [kreq] at hreq; omega
  have WL := wrote_fineL (sc := p.sc) hrw' (hMrw b) hfit' hn1 (show 3 ≤ 4 + 16 * nOff U g w p'.sc by omega) hcf FM
    (nHb U g w p'.sc) (cnt + 1) (Nat.le_refl _)
  have CHf : CH (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b) g.groupAddr g.stride w.idx
      (4 + 16 * nOff U g w p'.sc) mA' p.sc :=
    { hZ := hZ, ho := ho16, rS := fun c hc => WL.isRw (hrw' c hc), rM := fun i hi => WL.isRw (hMrw b i hi),
      MS := hMB, US := hUB, AS := hAB,
      MU := fun j hj i hi hq => (meta_byte X hfl hmf hj).2.2 (hq ▸ heapStatic_image (hs_uAd p.sc i hsc48 hi)),
      MA := fun j hj i hi hq => (meta_byte X hfl hmf hj).2.2 (hq ▸ heapStatic_image (hs_aAd p.sc i hsc48 hi)) }
  have hU2 := WL.rwN hUrw
  have hA2 := WL.rwN hArw
  -- the flags word's upper bytes and its low half's old value
  have hM0 : Q772.RwN (Q812CI.enM g.groupAddr g.stride w.idx (nN p'.sc) (nOff U g w p'.sc) (U b).mem) (mA' + 0x20#64) 8 :=
    fun i hi => Q812CI.rw_enM _ _ _ _ _ (by rw [addk]; exact hMrw b _ (by omega))
  have hFM1 : BytesAt (mN1 (Q812CI.enM g.groupAddr g.stride w.idx (nN p'.sc) (nOff U g w p'.sc) (U b).mem) mA' FM
      (nP U g w p'.sc) (nHb U g w p'.sc)) (mA' + 32#64) (leBytes64 (FM &&& 4095#64)) := by
    unfold mN1 nP
    apply bytes_wS .B8 _ _ (u64At_w64 hM0)
    intro i hi j hj
    simp only [leBytes64, List.length_cons, List.length_nil, MemWidth.bytes] at hi hj
    rw [tA_m3 _ _ _ _ (by omega), addk, tA_add]
    exact hMB _ (by omega) _ (by omega)
  have hFM2 : BytesAt (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b) (mA' + 32#64)
      (leBytes64 (FM &&& 4095#64)) := by
    unfold nML
    refine bytes_mLp hFM1 _ fun i hi t ht => ?_
    simp only [leBytes64, List.length_cons, List.length_nil] at hi
    unfold nP
    rw [st_addr, addk]
    have := Nat.mul_le_mul_right (sizeClassUnits p.sc * 16) (show t ≤ cnt by omega)
    exact hMB _ (by omega) _ (by omega)
  have hhi : BytesAt (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b) (mA' + 34#64)
      (List.replicate 6 0#8) := by
    intro i hi
    simp only [List.length_replicate] at hi
    have := hFM2 (i + 2) (by simp [leBytes64]; omega)
    have ea : mA' + 32#64 + BitVec.ofNat 64 (i + 2) = mA' + 34#64 + BitVec.ofNat 64 i := by
      rw [addk, addk]; congr 2; omega
    rw [ea] at this
    refine ⟨this.1, this.2.trans ?_⟩
    simp only [List.getElem_replicate]
    have e := v_fm FM (i + 2) (by omega) (by omega)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [leBytes64] using e
  have hH : and32 (BitVec.setWidth 64 ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16
      (mA' + 0x20#64))) 4294963200#64 = 0#64 := by
    apply v_H
    have b0 := (hFM2 0 (by simp [leBytes64])).2
    have b1 := (hFM2 1 (by simp [leBytes64])).2
    unfold Mem.read16
    simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at b0 b1
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, b0, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, b1]
    have hx : (FM &&& 4095#64).toNat < 4096 := by
      rw [BitVec.toNat_and]; have := Nat.and_le_right (n := FM.toNat) (m := (4095#64).toNat)
      have h4 : (4095#64).toNat = 4095 := rfl
      omega
    rw [BitVec.toNat_append]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have h1 : (FM &&& 4095#64).toNat >>> 8 % 2 ^ 8 < 16 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    have h0 : (FM &&& 4095#64).toNat % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    rw [Nat.shiftLeft_eq]
    have := Nat.or_lt_two_pow (x := (FM &&& 4095#64).toNat >>> 8 % 2 ^ 8 * 2 ^ 8)
      (y := (FM &&& 4095#64).toNat % 2 ^ 8) (n := 12) (by omega) (by omega)
    omega
  have hst : groupStride p.sc (cnt - 1) 0 = sizeClassUnits p.sc * 16 := by
    unfold groupStride sizeClassStride UNIT; simp [hsc48]
  have hGA : g.slotAddr w.idx + BitVec.ofNat 64 (16 * nOff U g w p'.sc) =
      tA g.groupAddr g.stride w.idx (4 + 16 * nOff U g w p'.sc) := by
    rw [Q812CI.slot_tA rfl rfl, tA_add]
  have hc1 : cnt - 1 + 1 = cnt := by omega
  dsimp only [GroupRep, niC]
  rw [hGA]
  simp only [hc1]
  refine ⟨ch_prev CHf, ch_next CHf, ch_mem CHf, ?_, ?_, ?_, ch_hdr CHf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ch_avail (u := w.st.usageByClass.getD p.sc 0#64) (x28 := BitVec.ofNat 64 cnt)
      (a1 := BitVec.ofNat 64 (cnt - 1)) (c2 := BitVec.ofNat 64 (cnt - 1))
      (hb := (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
      (H := (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA' + 0x20#64)) CHf
    rw [v_av cnt (by omega) (by omega), hc1] at this
    exact this
  · have := ch_freed (u := w.st.usageByClass.getD p.sc 0#64) (x28 := BitVec.ofNat 64 cnt)
      (a1 := BitVec.ofNat 64 (cnt - 1)) (c2 := BitVec.ofNat 64 (cnt - 1))
      (hb := (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
      (H := (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA' + 0x20#64)) CHf
    rw [v_fr cnt (by omega) (by omega)] at this
    exact this
  · exact ch_flags (v := 0#64) hsc48 (by omega) (ch_flags_lo CHf) (ch_flags_hi CHf hhi) hH
  · rw [tA_add]; exact rw_fin (CHf.rS _ (by omega))
  · have h1 := (ch_hb (u := w.st.usageByClass.getD p.sc 0#64) (x28 := BitVec.ofNat 64 cnt)
      (a1 := BitVec.ofNat 64 (cnt - 1)) (c2 := BitVec.ofNat 64 (cnt - 1))
      (hb := (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
      (H := (nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA' + 0x20#64)) CHf 0
      (by simp)).2
    rw [← add0] at h1
    simp only [List.getElem_cons_zero] at h1
    have h2 : (nMF U g w p'.sc p.sc mA' FM cnt b).read8
        (tA g.groupAddr g.stride w.idx (4 + 16 * nOff U g w p'.sc) + 8#64) =
        (hdV ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
          (BitVec.ofNat 64 (cnt - 1))).truncate 8 := h1
    rw [h2]
    unfold hdV
    rw [v_hd, v_hd5 _ (by omega)]
  · intro i hi
    rw [tA_add, tA_add]; exact rw_fin (CHf.rS _ (by omega))
  · intro k hk
    simp only [List.length_replicate] at hk
    simp only [List.getElem_replicate, SlotRep]
    rw [sa_nest _ k ?_ ?_]
    · dsimp only
      rw [tA_add, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, Q812CI.tA_subN _ _ _ _ _ (by omega)]
      have := Nat.mul_le_mul_right (sizeClassUnits p.sc * 16) (show k ≤ cnt by omega)
      have e : 4 + 16 * nOff U g w p'.sc + (16 + k * (sizeClassUnits p.sc * 16)) - 4 =
          4 + 16 * nOff U g w p'.sc + 12 + k * (sizeClassUnits p.sc * 16) := by omega
      rw [e]
      exact ch_slot CHf hU2 hA2 (by omega) (by omega)
    · exact hsc48
    · rfl
  · intro h; exact absurd h (Nat.lt_irrefl 0)
  · intro _ _
    simp only [GroupDesc.stride, hst]
    rw [tA_add, show 4 + 16 * nOff U g w p'.sc + (12 + cnt * (sizeClassUnits p.sc * 16)) =
      4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) by omega]
    exact ch_slot CHf hU2 hA2 (k := cnt) (Nat.le_refl _) hcf
end

theorem nestFin18_of_q851l_oai {env : HeapEnv} : NestFin18 env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b
  rw [hm b]
  exact child_fineF c N hni h2 h4 cnt hc h20 hgp e7 FM b

end Q812AS
end

theorem solution : type_of% @Q812AS.nestFin18_of_q851l_oai := @Q812AS.nestFin18_of_q851l_oai
