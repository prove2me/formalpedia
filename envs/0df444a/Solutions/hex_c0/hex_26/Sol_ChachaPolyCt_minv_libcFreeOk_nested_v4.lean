-- Prove2me | solution 1 for ChachaPolyCt.minv_libcFreeOk_nested_v4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T02:52:20.401648+00:00
-- url     : https://prove2.me/submissions/26d47f02-f1ce-4e11-9752-efc40389cc10
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Std.Tactic.BVDecide
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
import Theorems.hex_fb.hex_88.Thm_Arm64Ct_treach_call
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_aa.hex_e4.Thm_ChachaPolyCt_ml2_nontrivialFreeOk_v2

section
section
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

theorem slot_sep_nat {S k k' o r o' r' y : Nat} (h1 : 16 * o + r + 4 ≤ S)
    (h2 : 16 * o' + r' + 4 ≤ S) (hy1 : 16 + k * S + 16 * o ≤ y) (hy2 : y < 16 + k * S + 16 * o + r)
    (hy3 : 16 + k' * S + 16 * o' ≤ y) (hy4 : y < 16 + k' * S + 16 * o' + r') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := mul_succ_le (S := S) h; omega
  · exact h
  · have := mul_succ_le (S := S) h; omega

theorem slot_region_nat {S i k o r y : Nat} (h : 16 * o + r + 4 ≤ S) (hy1 : 12 + i * S ≤ y)
    (hy2 : y < 12 + i * S + S) (hk : k ≠ i) :
    ¬ (16 + k * S + 16 * o ≤ y ∧ y < 16 + k * S + 16 * o + r) := by
  rcases Nat.lt_or_gt_of_ne hk with h' | h'
  · have := mul_succ_le (S := S) h'; omega
  · have := mul_succ_le (S := S) h'; omega

theorem toNat_add_ofNat (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Nat.mod_eq_of_lt h

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/

/-- The footprint length of a group. -/
def fpLen (g : GroupDesc) : Nat := if 0 < g.mapPages then g.mapPages * 4096 else g.nestedBytes

/-- `a` lies in the footprint of `g`. -/
def InFp (g : GroupDesc) (a : BitVec 64) : Prop := InRange g.groupAddr (fpLen g) a

/-- The interior (offset in units, length) a slot status names. -/
def slotInt : SlotStatus → Option (Nat × Nat)
  | .userAlloc _ r o => some (o, r)
  | .nestedGroup _ r o => some (o, r)
  | .free _ => none

/-- `a` lies in the interior `[slot k + 16 o, + r)` of `g`. -/
def InSlotInt (g : GroupDesc) (k o r : Nat) (a : BitVec 64) : Prop :=
  g.groupAddr.toNat + (16 + k * g.stride + 16 * o) ≤ a.toNat ∧
    a.toNat < g.groupAddr.toNat + (16 + k * g.stride + 16 * o) + r

/-- `c` is a nested group in a slot of `p`. -/
def IsChild (st : MallocngState) (p c : GroupDesc) : Prop :=
  p ∈ st.groups ∧ c ∈ st.groups ∧ c.mapPages = 0 ∧ c.nestingDepth = p.nestingDepth + 1 ∧
  ∃ idx, ∃ h : idx < p.slots.length, ∃ off,
    p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
    16 * off + c.nestedBytes + 4 ≤ p.stride ∧
    c.groupAddr = p.slotAddr idx + BitVec.ofNat 64 (16 * off)

inductive Anc (st : MallocngState) : GroupDesc → GroupDesc → Prop
  | child {p c : GroupDesc} : IsChild st p c → Anc st p c
  | step {p c h : GroupDesc} : IsChild st p c → Anc st c h → Anc st p h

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

/-- Numeric facts of a well-formed group. -/
structure GFacts (g : GroupDesc) : Prop where
  stride : 16 ≤ g.stride
  len : g.slots.length = g.lastIdx + 1
  fp : 12 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  top : 0 < g.mapPages → 16 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  bound : g.groupAddr.toNat + fpLen g ≤ 2 ^ 48
  slot : ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    16 * o + r + 4 ≤ g.stride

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

theorem anc_fp {st : MallocngState} (hsi : StateInv st) {c h : GroupDesc} (hch : Anc st c h)
    {a : BitVec 64} (ha : InFp h a) : InFp c a := by
  induction hch with
  | child hc => exact fp_child hsi hc ha
  | step hc _ ih => exact fp_child hsi hc (ih ha)

theorem anc_trans {st : MallocngState} {p c h : GroupDesc} (hpc : Anc st p c) (hch : IsChild st c h) :
    Anc st p h := by
  induction hpc with
  | child hc => exact .step hc (.child hch)
  | step hc _ ih => exact .step hc (ih hch)

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k k' o r o' r' : Nat} (hk : k < g.slots.length) (hk' : k' < g.slots.length)
    (h1 : 16 * o + r + 4 ≤ g.stride) (h2 : 16 * o' + r' + 4 ≤ g.stride) {a : BitVec 64}
    (ha : InSlotInt g k o r a) (ha' : InSlotInt g k' o' r' a) : k = k' := by
  unfold InSlotInt at ha ha'
  exact slot_sep_nat (y := a.toNat - g.groupAddr.toNat) h1 h2 (by omega) (by omega) (by omega)
    (by omega)

theorem children_eq {st : MallocngState} (hsi : StateInv st) {p c₁ c₂ : GroupDesc}
    (h₁ : IsChild st p c₁) (h₂ : IsChild st p c₂) {a : BitVec 64} (ha₁ : InFp c₁ a)
    (ha₂ : InFp c₂ a) : c₁ = c₂ := by
  obtain ⟨i₁, hi₁, o₁, hs₁, hb₁, hiff₁⟩ := child_geom hsi h₁
  obtain ⟨i₂, hi₂, o₂, hs₂, hb₂, hiff₂⟩ := child_geom hsi h₂
  have := slot_sep hsi h₁.1 hi₁ hi₂ hb₁ hb₂ ((hiff₁ a).1 ha₁) ((hiff₂ a).1 ha₂)
  subst this
  rw [hs₁] at hs₂
  injection hs₂ with hid
  exact nodup_map_inj (si_ids hsi) h₁.2.1 h₂.2.1 hid

theorem anc_dec {st : MallocngState} {p h : GroupDesc} (hph : Anc st p h) :
    ∃ c, IsChild st p c ∧ (c = h ∨ Anc st c h) := by
  cases hph with
  | child hc => exact ⟨_, hc, .inl rfl⟩
  | step hc hch => exact ⟨_, hc, .inr hch⟩

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem tri_step {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} {g h : GroupDesc}
    (IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
      g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
      InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g')
    (hg : g ∈ st.groups) (hh : h ∈ st.groups) (h0 : h.mapPages = 0) (hga : InFp g a)
    (hha : InFp h a) : g = h ∨ Anc st g h ∨ Anc st h g := by
  obtain ⟨p, hp⟩ := parent_of hsi hh h0
  have hpa : InFp p a := fp_child hsi hp hha
  by_cases hgp : g = p
  · subst hgp; exact .inr (.inl (.child hp))
  rcases IH g p hg hp.1 (by have := hp.2.2.2.1; omega) hga hpa with h1 | h1 | h1
  · exact absurd h1 hgp
  · exact .inr (.inl (anc_trans h1 hp))
  · obtain ⟨c, hc, hcg⟩ := anc_dec h1
    have hca : InFp c a := by
      rcases hcg with rfl | hcg
      · exact hga
      · exact anc_fp hsi hcg hga
    have : c = h := children_eq hsi hc hp hca hha
    subst this
    rcases hcg with rfl | hcg
    · exact .inl rfl
    · exact .inr (.inr hcg)

theorem tri {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsi : StateInv st)
    (hsep : MSep env st rs) {a : BitVec 64} :
    ∀ n, ∀ g h, g ∈ st.groups → h ∈ st.groups → g.nestingDepth + h.nestingDepth < n →
      InFp g a → InFp h a → g = h ∨ Anc st g h ∨ Anc st h g := by
  intro n
  induction n with
  | zero => intro g h _ _ hlt; omega
  | succ n ih =>
    intro g h hg hh hlt hga hha
    have IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
        g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
        InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
      fun g' h' hg' hh' hl => ih g' h' hg' hh' (by omega)
    by_cases h0 : h.mapPages = 0
    · exact tri_step hsi IH hg hh h0 hga hha
    by_cases g0 : g.mapPages = 0
    · have IH' : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
          g'.nestingDepth + h'.nestingDepth < h.nestingDepth + g.nestingDepth →
          InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
        fun g' h' hg' hh' hl => IH g' h' hg' hh' (by omega)
      rcases tri_step hsi IH' hh hg g0 hha hga with h1 | h1 | h1
      · exact .inl h1.symm
      · exact .inr (.inr h1)
      · exact .inr (.inl h1)
    · left
      refine Classical.byContradiction fun hne => ?_
      have hid : g.groupId ≠ h.groupId := fun e => hne (nodup_map_inj (si_ids hsi) hg hh e)
      exact hsep.2.1 g hg h hh (by omega) (by omega) hid a ((fp_top_eq (by omega)).1 hga)
        ((fp_top_eq (by omega)).1 hha)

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

/-- `y` (an offset in `g`) lies in no slot interior of `g`. -/
def NIX (g : GroupDesc) (y : Nat) : Prop :=
  ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    ¬ (16 + k * g.stride + 16 * o ≤ y ∧ y < 16 + k * g.stride + 16 * o + r)

theorem frame_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {g : GroupDesc}
    (hg : g ∈ st.groups) {y : Nat} (hy : y < fpLen g) (hn : NIX g y) :
    ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧ InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  refine ⟨fun hl => ?_, fp_top hsi _ g hg (Nat.lt_succ_self _) hfp⟩
  obtain ⟨h, hh, j, hj, aid, req, off, hs, hb, hin⟩ := live_slot hsi habs hl
  have hfh := slotInt_fp hsi hh hj hb hin
  rcases tri hsi hsep _ g h hg hh (Nat.lt_succ_self _) hfp hfh with e | e | e
  · subst e
    refine hn j hj off req (by rw [hs]; rfl) ?_
    unfold InSlotInt at hin; rw [hyN] at hin; omega
  · obtain ⟨c, hc, hch⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hch with rfl | hch
      · exact hfh
      · exact anc_fp hsi hch hfh
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hyN] at this; omega
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have hkj := slot_sep hsi hh hk hj hbk hb ((hiff _).1 hca) hin
    subst hkj
    rw [hs] at hsk; cases hsk


/-! ## Memory transfer -/

/-- Permissions and VM metadata agree. -/
def PV (m m' : Memory) : Prop := ∀ a, m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a

theorem metaReadable_eq {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  rcases hc : m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;> simp_all

theorem isRw_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsRw m a) : IsRw m' a := by
  unfold IsRw at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem isReadable_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsReadable m a) :
    IsReadable m' a := by
  unfold IsReadable at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem rwAt_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} {n : Nat} (h : RwAt m a n) :
    RwAt m' a n := fun i hi => isRw_tr hp (h i hi)

theorem bytesAt_tr {m m' : Memory} (hp : PV m m') {P : BitVec 64 → Prop}
    (hP : ∀ a, P a → m'.read8 a = m.read8 a) {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  exact ⟨isRw_tr hp h1, by rw [hP _ (h i hi)]; exact h2⟩

theorem bytesAt_off {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    (x : Nat) {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q (x + i))
    (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) : BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add _ _ _⟩) hb

theorem bytesAt_off0 {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q i)
    (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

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

/-- `y` lies in slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` outside its interior. -/
def SR (g : GroupDesc) (idx : Nat) (sl : SlotStatus) (y : Nat) : Prop :=
  12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    ∀ o r, slotInt sl = some (o, r) →
      ¬ (16 + idx * g.stride + 16 * o ≤ y ∧ y < 16 + idx * g.stride + 16 * o + r)

theorem SR_nix {g : GroupDesc} (F : GFacts g) {idx : Nat} (hidx : idx < g.slots.length) {y : Nat}
    (h : SR g idx (g.slots[idx]) y) : y < fpLen g ∧ NIX g y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
    have := F.fp; omega
  · intro k hk o r hs
    by_cases hki : k = idx
    · subst hki; exact h3 o r hs
    · exact slot_region_nat (F.slot k hk o r hs) h1 h2 hki

theorem nix_lt12 {g : GroupDesc} {y : Nat} (hy : y < 12) : NIX g y := by
  intro k hk o r _ h; omega

theorem nix_end {g : GroupDesc} (F : GFacts g) : NIX g (12 + (g.lastIdx + 1) * g.stride) := by
  intro k hk o r hs h
  have := F.slot k hk o r hs
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  omega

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

theorem prefix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o : Nat}
    (ho : 16 * o + 4 ≤ g.stride) {hdr : List (BitVec 8)} (hlen : hdr.length = 4)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 16 + idx * g.stride + 16 * o →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotPrefixRep m (g.slotAddr idx) o hdr) : SlotPrefixRep m' (g.slotAddr idx) o hdr := by
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 16 + idx * g.stride + 16 * o) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotPrefixRep at *
  split
  · rename_i h0
    rw [if_pos h0, sa_sub4] at h; rw [sa_sub4]
    exact bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h
  · rename_i h0
    rw [if_neg h0, sa_sub4, sa_off_sub4] at h; rw [sa_sub4, sa_off_sub4]
    exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes16] at hi; omega) h.1,
      bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h.2⟩

theorem suffix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o r : Nat}
    (hor : 16 * o + r + 4 ≤ g.stride)
    (hb : ∀ y, 16 + idx * g.stride + (16 * o + r) ≤ y → y < 12 + idx * g.stride + g.stride →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotSuffixRep m (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r))) :
    SlotSuffixRep m' (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r)) := by
  have hb' : ∀ y, (16 + idx * g.stride + (16 * o + r) ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotSuffixRep at *
  rw [sa_off, se_sub5] at *
  split
  · trivial
  · rename_i h0; rw [if_neg h0] at h
    split
    · rename_i h1; rw [if_pos h1] at h
      exact bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h
    · rename_i h1; rw [if_neg h1] at h
      split
      · rename_i h2; rw [if_pos h2] at h
        exact bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32] at hi; omega) h
      · rename_i h2; rw [if_neg h2] at h
        exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h.1,
          bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32] at hi; omega) h.2⟩


theorem slotRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, SR g idx (g.slots[idx]) y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  generalize g.slots[idx] = sl at hb h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [ibHeaderBytes, len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega

theorem groupRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → NIX g y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  have hfp := F.fp
  have hS := F.stride
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64] at hi; exact ⟨by omega, nix_lt12 (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb 8 (by omega) (nix_lt12 (by omega))]; exact h9
  · intro idx hidx
    exact slotRep_tr hp F hidx (fun y hy => hb y (SR_nix F hidx hy).1 (SR_nix F hidx hy).2)
      (h11 idx hidx)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero]
    exact ⟨by have := F.top hpos; omega, nix_end F⟩
  · intro h0 hlt
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, nix_end F⟩


/-! ## The context and `meta` areas -/

theorem ctxRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState}
    (hs : ∀ a, HeapStatic a → m'.read8 a = m.read8 a) (h : CtxRep m st) : CtxRep m' st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc hsc => bytesAt_tr hp hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c13 sc hsc), fun sc hsc => bytesAt_tr hp hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c15 sc hsc), bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem metaAreaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
    bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩

theorem freeMetaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {i : Nat} (h : FreeMetaRep m st.freeMetaRing i x) :
    FreeMetaRep m' st.freeMetaRing i x := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2⟩ := h
  rw [add_ofNat_add] at h2
  refine ⟨bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h1, ?_⟩
  rw [add_ofNat_add]
  exact bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h2

/-! ## The `auxv` clauses -/

theorem auxv_clause_tr {m m' : Memory} (C : BitVec 64 → Nat → Prop) (D : Nat → Prop)
    (auxv : BitVec 64) (len : Nat)
    (hlibc : readLe m' (libcAddr + 8#64) 8 = readLe m (libcAddr + 8#64) 8)
    (x1 : readLe m (libcAddr + 8#64) 8 = auxv.toNat)
    (x4 : readLe m (auxv + BitVec.ofNat 64 (16 * len)) 8 = 0)
    (hr : ∀ y, y + 8 ≤ 16 * (len + 1) →
      readLe m' (auxv + BitVec.ofNat 64 y) 8 = readLe m (auxv + BitVec.ofNat 64 y) 8)
    (H : ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd)) :
    ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m' (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m' (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m' (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m' (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd) := by
  intro auxv' k rnd h1 h2
  have hav : auxv' = auxv := BitVec.eq_of_toNat_eq (by rw [← h1, hlibc, x1])
  subst hav
  have hk : k ≤ len := by
    refine Nat.le_of_not_lt (fun hlt => h2 len hlt ?_)
    rw [hr _ (by omega)]; exact x4
  have h2' : ∀ i < k, readLe m (auxv' + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
    intro i hi; rw [← hr _ (by omega)]; exact h2 i hi
  obtain ⟨c1, c2⟩ := H auxv' k rnd x1 h2'
  refine ⟨c1, fun h3 h4 => c2 ?_ ?_⟩
  · rw [← hr _ (by omega)]; exact h3
  · rw [← hr _ (by omega)]; exact h4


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
end

section
section
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-- Group `x` with slot `idx` set to `sl` when `x` is group `gid`. -/
def rqG (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) : GroupDesc :=
  { x with slots := if x.groupId = gid then x.slots.set idx sl else x.slots }

/-- The pure state with slot `idx` of group `gid` set to `sl`. -/
def rqS (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) : MallocngState :=
  { st with groups := st.groups.map (rqG gid idx sl) }

theorem rqG_ne {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc} (h : x.groupId ≠ gid) :
    rqG gid idx sl x = x := by
  cases x; simp_all [rqG]

theorem mem_rq {st : MallocngState} {gid idx : Nat} {sl : SlotStatus} {y : GroupDesc}
    (hy : y ∈ (rqS st gid idx sl).groups) : ∃ x ∈ st.groups, rqG gid idx sl x = y :=
  List.mem_map.1 hy

/-- The `meta` address of group `i` (`0` if none). -/
def fmeta (st : MallocngState) (i : Nat) : BitVec 64 :=
  match st.groups.find? (fun x => x.groupId == i) with
  | some x => x.metaAddr
  | none => 0#64

theorem find_rq (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) (i : Nat) :
    fmeta (rqS st gid idx sl) i = fmeta st i := by
  unfold fmeta
  show (match (st.groups.map (rqG gid idx sl)).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ rqG gid idx sl) = (fun x => x.groupId == i) := rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) <;> rfl

theorem activeHead_rq (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) (sc : Nat) :
    activeHeadMeta (rqS st gid idx sl) sc = activeHeadMeta st sc := by
  unfold activeHeadMeta
  show (match ((st.activeRings.getD sc []).head?) with
    | none => 0#64
    | some gid' => match (rqS st gid idx sl).groups.find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr
      | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact find_rq st gid idx sl i

/-! ## `StateInv` -/

/-- The slot clause of `GroupWf`. -/
def SC (st : MallocngState) (g : GroupDesc) (idx : Nat) (bitSet : Bool) (sl : SlotStatus) : Prop :=
  match sl with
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
        preq = cg.nestedBytes

theorem sc_of {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) (idx : Nat)
    (hidx : idx < g.slots.length) :
    SC st g idx (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx))
      (g.slots[idx]'hidx) := by
  have := wf_slot hwf idx hidx
  unfold SC
  split <;> rename_i h <;> rw [h] at this <;> exact this

theorem flatMap_map_congr {α β : Type} (f : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ x) → (l.map f).flatMap φ = l.flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_congr f φ l (fun y hy => h y (by simp [hy]))]

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

/-- The user blocks of one group. -/
def UB (g : GroupDesc) : List (BitVec 64 × Nat) :=
  (g.slots.zipIdx).filterMap fun x =>
    match x.1 with
    | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
    | _ => none

theorem ub_eq (st : MallocngState) : userBlocks st = st.groups.flatMap UB := rfl

theorem zipIdx_set {α : Type} (l : List α) (i k : Nat) (a : α) :
    (l.set i a).zipIdx k = (l.zipIdx k).set i (a, k + i) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_zipIdx, List.getElem_set]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem filterMap_set_split {α β : Type} (φ : α → Option β) {u v : β} {y : α} :
    ∀ (M : List α) (i : Nat) (hi : i < M.length), φ (M[i]) = some u → φ y = some v →
      ∃ A B, M.filterMap φ = A ++ u :: B ∧ (M.set i y).filterMap φ = A ++ v :: B
  | [], _, hi, _, _ => by simp at hi
  | x :: l, 0, hi, h, hy => by
    simp only [List.getElem_cons_zero] at h
    exact ⟨[], l.filterMap φ, by simp [h], by simp [hy]⟩
  | x :: l, i + 1, hi, h, hy => by
    simp only [List.getElem_cons_succ] at h
    obtain ⟨A, B, h1, h2⟩ := filterMap_set_split φ l i (by simp at hi; omega) h hy
    cases hx : φ x with
    | none => exact ⟨A, B, by simp [hx, h1], by simp [hx, h2]⟩
    | some w => exact ⟨w :: A, B, by simp [hx, h1],
        by simp [hx, h2]⟩

end Q812Rq

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): one group replaced

`sU st g idx ns fm N`: group `g` of `st` with slot `idx` set to `ns` and `freed_mask` set to `fm`,
`nextAllocId := N`. `StateInv` carries over when the masks and the new slot meet `GroupWf`'s
clauses (`UH`); `MExtraInv`, `NoEmptyTrimmed`, `MSep`, `mPhys` carry over when the new group is
not empty. The two uses: the fast path's final state (the slot freed, its `freed_mask` bit set)
and `withUserSlot` of the vacated state (the slot handed out again under a fresh id).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

/-- Replace the group with id `gid` by `g'`. -/
def uG (gid : Nat) (g' : GroupDesc) (x : GroupDesc) : GroupDesc :=
  if x.groupId = gid then g' else x

/-- `g` with slot `idx` set to `ns` and `freed_mask` `fm`. -/
def gU (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32) : GroupDesc :=
  { g with slots := g.slots.set idx ns, freedMask := fm }

/-- `st` with group `g` replaced by `gU g idx ns fm` and `nextAllocId := N`. -/
def sU (st : MallocngState) (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32)
    (N : Nat) : MallocngState :=
  { st with nextAllocId := N, groups := st.groups.map (uG g.groupId (gU g idx ns fm)) }

theorem uG_ne {gid : Nat} {g' x : GroupDesc} (h : x.groupId ≠ gid) : uG gid g' x = x := by
  unfold uG; rw [if_neg h]

theorem uG_eq {gid : Nat} {g' x : GroupDesc} (h : x.groupId = gid) : uG gid g' x = g' := by
  unfold uG; rw [if_pos h]

theorem mem_sU {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    {N : Nat} {y : GroupDesc} (hy : y ∈ (sU st g idx ns fm N).groups) :
    ∃ x ∈ st.groups, uG g.groupId (gU g idx ns fm) x = y :=
  List.mem_map.1 hy

theorem sU_mem {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    {N : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    uG g.groupId (gU g idx ns fm) x ∈ (sU st g idx ns fm N).groups :=
  List.mem_map_of_mem hx

theorem map_uG {β : Type} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    (φ : GroupDesc → β) (hφ : φ (gU g idx ns fm) = φ g) {l : List GroupDesc}
    (hl : ∀ x ∈ l, x.groupId = g.groupId → x = g) :
    (l.map (uG g.groupId (gU g idx ns fm))).map φ = l.map φ := by
  rw [List.map_map]
  refine List.map_congr_left (fun x hx => ?_)
  show φ (uG _ _ x) = φ x
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, hl x hx h, hφ]
  · rw [uG_ne h]

/-- The hypotheses of the replacement. -/
structure UH (st : MallocngState) (g : GroupDesc) (idx : Nat) (ns : SlotStatus) (fm : BitVec 32)
    (N : Nat) : Prop where
  hsi : StateInv st
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  nn : ∀ c p o, g.slots[idx] ≠ .nestedGroup c p o
  hN : st.nextAllocId ≤ N
  fm1 : g.availMask &&& fm = 0#32
  fm2 : fm.toNat < 2 ^ (g.lastIdx + 1)
  fm3 : ∀ i, g.activeIdx < i → i ≤ g.lastIdx → fm.getLsbD i = true
  fm4 : g.sc < 48 → (g.availMask ≠ 0#32 ∨ fm ≠ 0#32) → sizeClassStride g.sc ≤ g.stride
  fmo : ∀ j, j ≠ idx → fm.getLsbD j = g.freedMask.getLsbD j
  fmr : g.freedMask ≠ 0#32 → fm ≠ 0#32
  fmz : (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
    g.sc < 48 → fm = 0#32
  hns : SC (sU st g idx ns fm N) (gU g idx ns fm) idx
    (((g.availMask ||| fm).getLsbD idx) || decide (g.activeIdx < idx)) ns
  huid : ((sU st g idx ns fm N).groups.flatMap userAllocIds).Nodup

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat}

theorem UH.eq (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  nodup_map_inj (si_ids U.hsi) hx U.hg h

theorem UH.ids (U : UH st g idx ns fm N) :
    (sU st g idx ns fm N).groups.map GroupDesc.groupId = st.groups.map GroupDesc.groupId :=
  map_uG _ rfl (fun x hx h => U.eq hx h)

theorem UH.metas (U : UH st g idx ns fm N) :
    (sU st g idx ns fm N).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr :=
  map_uG _ rfl (fun x hx h => U.eq hx h)

/-- The fields every replaced group keeps. -/
structure Same (x y : GroupDesc) : Prop where
  gid : y.groupId = x.groupId
  sc : y.sc = x.sc
  mp : y.mapPages = x.mapPages
  ps : y.parentSlot = x.parentSlot
  nd : y.nestingDepth = x.nestingDepth
  ga : y.groupAddr = x.groupAddr
  nb : y.nestedBytes = x.nestedBytes
  ai : y.activeIdx = x.activeIdx
  li : y.lastIdx = x.lastIdx
  ma : y.metaAddr = x.metaAddr
  av : y.availMask = x.availMask
  pm : y.prevMeta = x.prevMeta
  nm : y.nextMeta = x.nextMeta
  str : y.stride = x.stride

theorem same_gU : Same g (gU g idx ns fm) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_refl (x : GroupDesc) : Same x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem UH.same (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) :
    Same x (uG g.groupId (gU g idx ns fm) x) := by
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, U.eq hx h]; exact same_gU
  · rw [uG_ne h]; exact same_refl x

/-- Every group of `st` has its image in the new state, with the same fields. -/
theorem UH.lift (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ y ∈ (sU st g idx ns fm N).groups, Same x y :=
  ⟨_, sU_mem hx, U.same hx⟩

/-- The slots of a replaced group. -/
theorem UH.slot (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) (j : Nat)
    (hj : j < (uG g.groupId (gU g idx ns fm) x).slots.length) :
    (x = g ∧ j = idx ∧ (uG g.groupId (gU g idx ns fm) x).slots[j] = ns) ∨
    ((uG g.groupId (gU g idx ns fm) x).slots[j] =
        x.slots[j]'(by
          by_cases h : x.groupId = g.groupId
          · rw [uG_eq h] at hj; rw [U.eq hx h]; simpa [gU] using hj
          · rw [uG_ne h] at hj; exact hj) ∧ ¬ (x = g ∧ j = idx)) := by
  by_cases h : x.groupId = g.groupId
  · have e := U.eq hx h
    subst e
    by_cases hji : j = idx
    · subst hji; left; refine ⟨rfl, rfl, ?_⟩
      simp [uG, gU]
    · right
      refine ⟨?_, fun h' => hji h'.2⟩
      simp [uG, gU, List.getElem_set_ne (Ne.symm hji)]
  · right
    refine ⟨by simp only [uG_ne h], fun h' => h (h'.1 ▸ rfl)⟩

theorem UH.len (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) :
    (uG g.groupId (gU g idx ns fm) x).slots.length = x.slots.length := by
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, U.eq hx h]; simp [gU]
  · rw [uG_ne h]

theorem UH.sc (U : UH st g idx ns fm N) {x y : GroupDesc} (hxy : Same x y) {j : Nat} {b : Bool}
    {sl : SlotStatus} (h : SC st x j b sl) : SC (sU st g idx ns fm N) y j b sl := by
  have hsa : y.slotAddr j = x.slotAddr j := by unfold GroupDesc.slotAddr; rw [hxy.ga, hxy.str]
  unfold SC at h ⊢
  split at h
  · exact h
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    refine ⟨a1, Nat.lt_of_lt_of_le a2 U.hN, a3, by rw [hxy.str]; exact a4,
      fun e => by rw [hxy.sc]; exact a5 e, fun e => by rw [hxy.mp]; rw [hxy.sc] at e; exact a6 e⟩
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := h
    obtain ⟨cg', hcg', S⟩ := U.lift hcg
    refine ⟨a1, by rw [hxy.sc]; exact a2, a3, by rw [hxy.str]; exact a4, cg', hcg',
      by rw [S.gid]; exact c1, by rw [S.sc, hxy.sc]; exact c2, by rw [S.mp]; exact c3,
      by rw [S.ps, hxy.gid]; exact c4, by rw [S.nd, hxy.nd]; exact c5,
      by rw [S.ga, hsa]; exact c6, by rw [S.nb]; exact c7⟩

/-- The bit of the new group at slot `j`. -/
theorem UH.bit (U : UH st g idx ns fm N) {j : Nat} (hj : j ≠ idx) :
    ((g.availMask ||| fm).getLsbD j || decide (g.activeIdx < j)) =
      ((g.availMask ||| g.freedMask).getLsbD j || decide (g.activeIdx < j)) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, U.fmo j hj]

theorem UH.gwf (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (sU st g idx ns fm N) (uG g.groupId (gU g idx ns fm) x) := by
  have hwf := si_wf U.hsi x hx
  have c23' : ∀ y : GroupDesc, Same x y → (y.sc < 48 → y.activeIdx < y.lastIdx →
      ∀ g2 ∈ (sU st g idx ns fm N).groups, g2.sc = y.sc → g2.activeIdx < g2.lastIdx →
        g2.groupId = y.groupId) := by
    intro y S h1 h2 g2 hg2 h3 h4
    obtain ⟨z, hz, rfl⟩ := mem_sU hg2
    have Sz := U.same hz
    have := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (S.sc ▸ h1)
      (by rw [← S.ai, ← S.li]; exact h2) z hz (by rw [← Sz.sc, h3, S.sc])
      (by rw [← Sz.ai, ← Sz.li]; exact h4)
    rw [Sz.gid, S.gid]; exact this
  by_cases h : x.groupId = g.groupId
  · have e := U.eq hx h
    subst e
    rw [uG_eq h]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24⟩ := hwf
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, U.fm4, c15, c16,
      by simp [gU, c17], U.fm1, c19, c20, U.fm2, U.fm3, c23' _ same_gU, ?_⟩
    intro j hj
    show SC _ _ j _ _
    by_cases hji : j = idx
    · subst hji
      have e : (gU x j ns fm).slots[j] = ns := by simp [gU]
      rw [e]; exact U.hns
    · have hj' : j < x.slots.length := by simpa [gU] using hj
      have e : (gU x idx ns fm).slots[j] = x.slots[j]'hj' := by
        simp [gU, List.getElem_set_ne (Ne.symm hji)]
      rw [e]
      show SC _ _ j (((x.availMask ||| fm).getLsbD j) || decide (x.activeIdx < j)) _
      rw [U.bit hji]
      exact U.sc same_gU (sc_of (si_wf U.hsi x hx) j _)
  · rw [uG_ne h]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24⟩ := hwf
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23' _ (same_refl x), ?_⟩
    intro j hj
    show SC _ _ j _ _
    exact U.sc (same_refl x) (sc_of (si_wf U.hsi x hx) j hj)

theorem find_uG (U : UH st g idx ns fm N) (i : Nat) :
    fmeta (sU st g idx ns fm N) i = fmeta st i := by
  unfold fmeta
  show (match (st.groups.map (uG g.groupId (gU g idx ns fm))).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ uG g.groupId (gU g idx ns fm)) =
      (fun x => x.groupId == i) := by
    funext x
    show ((uG g.groupId (gU g idx ns fm) x).groupId == i) = (x.groupId == i)
    by_cases h : x.groupId = g.groupId
    · rw [uG_eq h, h]; rfl
    · rw [uG_ne h]
  rw [this]
  cases hf : st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    show (uG g.groupId (gU g idx ns fm) x).metaAddr = x.metaAddr
    exact (U.same hx).ma

theorem UH.si (U : UH st g idx ns fm N) : StateInv (sU st g idx ns fm N) := by
  have hsi := U.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    by rw [U.ids]; exact c21, by rw [U.metas]; exact c22, by rw [U.metas]; exact c23, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h0
    have := (c7 h0).2.2.2.2.2.1
    have hg := U.hg
    rw [this] at hg; cases hg
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    exact U.gwf hx
  · intro y hy pid pidx hps
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    rw [Sx.ps] at hps
    obtain ⟨pg, hpg, hpid, hpi, preq, poff, hpsl⟩ := c25 x hx pid pidx hps
    refine ⟨_, sU_mem hpg, by rw [(U.same hpg).gid]; exact hpid,
      by rw [U.len hpg]; exact hpi, preq, poff, ?_⟩
    rcases U.slot hpg pidx (by rw [U.len hpg]; exact hpi) with ⟨rfl, rfl, -⟩ | ⟨e, -⟩
    · exact absurd hpsl (U.nn _ _ _)
    · rw [e, Sx.gid]; exact hpsl
  · intro sc hsc
    obtain ⟨d1, d2, d3, d4⟩ := c26 sc hsc
    refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
    · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
      have Sx := U.same hx
      exact ⟨_, sU_mem hx, by rw [Sx.gid]; exact h1, by rw [Sx.sc]; exact h2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_sU hy
      have Sx := U.same hx
      rw [Sx.gid] at hyi
      obtain ⟨a1, a2⟩ := d3 i hi x hx hyi
      refine ⟨by rw [Sx.av]; exact a1, ?_⟩
      by_cases h : x.groupId = g.groupId
      · rw [uG_eq h]; rw [U.eq hx h] at a2; exact U.fmr a2
      · rw [uG_ne h]; exact a2
    · obtain ⟨x, hx, rfl⟩ := mem_sU hy
      have Sx := U.same hx
      rw [Sx.gid] at hyi
      have := d4 i hi x hx hyi
      have hl : ((st.activeRings[sc]'hsc).map (fmeta (sU st g idx ns fm N))) =
          ((st.activeRings[sc]'hsc).map (fmeta st)) :=
        List.map_congr_left (fun i _ => find_uG U i)
      show (uG _ _ x).prevMeta =
          ringPrev ((st.activeRings[sc]'hsc).map (fmeta (sU st g idx ns fm N))) i ∧
        (uG _ _ x).nextMeta =
          ringNext ((st.activeRings[sc]'hsc).map (fmeta (sU st g idx ns fm N))) i
      rw [hl, Sx.pm, Sx.nm]
      exact this
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨U.huid, fun y hy h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    have h' : x.sc ≥ 48 ∨ ∀ (hsc : x.sc < st.activeRings.length),
        x.groupId ∉ st.activeRings[x.sc]'hsc := by
      rw [Sx.sc, Sx.gid] at h; exact h
    obtain ⟨a1, a2, a3⟩ := d2 x hx h'
    refine ⟨by rw [Sx.pm]; exact a1, by rw [Sx.nm]; exact a2, fun h48 => ?_⟩
    rw [Sx.sc] at h48
    obtain ⟨b1, b2⟩ := a3 h48
    refine ⟨by rw [Sx.av]; exact b1, ?_⟩
    by_cases hh : x.groupId = g.groupId
    · have e := U.eq hx hh
      subst e
      rw [uG_eq hh]; exact U.fmz h' h48
    · rw [uG_ne hh]; exact b2
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨x, hx, rfl⟩ := mem_sU hy <;> have Sx := U.same hx
    · intro h0; rw [Sx.ai, Sx.li]; exact d2 x hx (Sx.sc ▸ h0)
    · intro h1 h2 h3; rw [Sx.sc, Sx.mp]
      exact d3 x hx (Sx.sc ▸ h1) (Sx.li ▸ h2) (Sx.mp ▸ h3)
    · intro h1; rw [Sx.str]; exact d4 x hx (Sx.sc ▸ h1)

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, `mPhys` -/

theorem UH.empty (U : UH st g idx ns fm N) (hne : ¬ GroupEmpty (gU g idx ns fm)) {x : GroupDesc}
    (hx : x ∈ st.groups) (h : GroupEmpty (uG g.groupId (gU g idx ns fm) x)) : GroupEmpty x := by
  by_cases hh : x.groupId = g.groupId
  · rw [uG_eq hh] at h; exact absurd h hne
  · rwa [uG_ne hh] at h

theorem UH.mextra (U : UH st g idx ns fm N) (hne : ¬ GroupEmpty (gU g idx ns fm))
    (h : MExtraInv st) : MExtraInv (sU st g idx ns fm N) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 he1 he2 hsc => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    rw [Sx.sc, Sx.mp]; exact h1 x hx (U.empty hne hx he)
  · obtain ⟨x1, hx1, rfl⟩ := mem_sU hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_sU hy2
    have S1 := U.same hx1
    have S2 := U.same hx2
    rw [S1.gid, S2.gid]
    exact h2 x1 hx1 x2 hx2 (U.empty hne hx1 he1) (U.empty hne hx2 he2) (by rw [← S1.sc, ← S2.sc, hsc])
  · obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    rw [Sx.sc, Sx.mp]; exact h3 x hx

theorem UH.net (U : UH st g idx ns fm N) (hne : ¬ GroupEmpty (gU g idx ns fm))
    (h : NoEmptyTrimmed st) : NoEmptyTrimmed (sU st g idx ns fm N) := by
  intro y hy ht he
  obtain ⟨x, hx, rfl⟩ := mem_sU hy
  have Sx := U.same hx
  refine h x hx ?_ (U.empty hne hx he)
  obtain ⟨t1, t2, t3, t4⟩ := ht
  exact ⟨Sx.sc ▸ t1, Sx.li ▸ t2, Sx.mp ▸ t3, by rw [← Sx.mp, ← Sx.sc]; exact t4⟩

theorem UH.top (U : UH st g idx ns fm N) {a : BitVec 64} :
    InTopGroup (sU st g idx ns fm N) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    exact ⟨x, hx, Sx.mp ▸ h1, by rw [← Sx.ga, ← Sx.mp]; exact h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    have Sx := U.same hx
    exact ⟨_, sU_mem hx, by rw [Sx.mp]; exact h1, by rw [Sx.ga, Sx.mp]; exact h2⟩

theorem UH.reg (U : UH st g idx ns fm N) {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (sU st g idx ns fm N) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [U.top]; exact Iff.rfl

theorem UH.msep (U : UH st g idx ns fm N) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (h : MSep env st rs) : MSep env (sU st g idx ns fm N) rs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a ha => h1 a (U.reg.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
    fun a ha => h3 a (U.top.1 ha), h4, h5, h6, h7, h8⟩
  obtain ⟨x1, hx1, rfl⟩ := mem_sU hy1
  obtain ⟨x2, hx2, rfl⟩ := mem_sU hy2
  have S1 := U.same hx1
  have S2 := U.same hx2
  rw [S1.mp, S1.gid] at *; rw [S2.mp, S2.gid] at *; rw [S1.ga] at r1; rw [S2.ga]
  exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem UH.phys (U : UH st g idx ns fm N) : mPhys (sU st g idx ns fm N) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length +
    ((st.groups.map (uG g.groupId (gU g idx ns fm))).map GroupDesc.physBytes).sum = _
  rw [map_uG _ rfl (fun x hx h => U.eq hx h)]

end

end Q812CF

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the vacated, re-handed-out and fast-path states

For a `userAlloc` slot `idx` of a group `g` of `st` (`VS`):

* `sV st g idx hdr`: the slot's header already a free slot's (`.free (some hdr)`), masks unchanged
  (`nontrivial_free`'s argument);
* `withUserSlot (sV …)` is `sU st g idx (.userAlloc st.nextAllocId r0 off) g.freedMask (N + 1)`, the
  slot under a fresh id: `StateInv`, `MExtraInv`, `NoEmptyTrimmed` (`Vacated`);
* `sF st g idx hdr`: the fast path's state, the slot free and its `freed_mask` bit set, when the
  group had a `freed_mask` bit and does not become all free (`StateInv`, `MExtraInv`,
  `NoEmptyTrimmed`, `MSep`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

theorem bit_toNat {idx : Nat} (h : idx < 32) : (1#32 <<< idx).toNat = 2 ^ idx := by
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

theorem bit_get {idx : Nat} (j : Nat) (h : idx < 32) :
    (1#32 <<< idx).getLsbD j = decide (j = idx) := by
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hj : j = idx
  · subst hj; simp; omega
  · simp [hj]; omega

/-- The vacated state: slot `idx` of `g` freed with header `hdr`, masks unchanged. -/
abbrev sV (st : MallocngState) (g : GroupDesc) (idx : Nat) (hdr : BitVec 8 × BitVec 16) :
    MallocngState :=
  sU st g idx (.free (some hdr)) g.freedMask st.nextAllocId

/-- A `userAlloc` slot of a group of a well-formed state. -/
structure VS (st : MallocngState) (g : GroupDesc) (idx aid r0 off : Nat) : Prop where
  hsi : StateInv st
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hs : g.slots[idx] = .userAlloc aid r0 off

section
variable {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}

theorem VS.wf (V : VS st g idx aid r0 off) : GroupWf st g := si_wf V.hsi g V.hg

theorem VS.sl (V : VS st g idx aid r0 off) :
    ((g.availMask ||| g.freedMask).getLsbD idx || decide (g.activeIdx < idx)) = false ∧
      aid < st.nextAllocId ∧ off ≤ 255 ∧ 16 * off + r0 + 4 ≤ g.stride ∧
      (MMAP_THRESHOLD ≤ r0 → g.sc = MMAP_SC) ∧
      (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + r0 + 4) < 4096) := by
  have := wf_slot V.wf idx V.hidx
  rw [V.hs] at this
  exact this

theorem VS.bits (V : VS st g idx aid r0 off) :
    g.availMask.getLsbD idx = false ∧ g.freedMask.getLsbD idx = false ∧ idx ≤ g.activeIdx := by
  have h := V.sl.1
  simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, by omega⟩

theorem VS.idx32 (V : VS st g idx aid r0 off) : idx < 32 := by
  have := V.wf.2.2.2.2.2.1
  have := V.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := V.hidx
  omega

theorem VS.nn (V : VS st g idx aid r0 off) : ∀ c p o, g.slots[idx]'V.hidx ≠ .nestedGroup c p o := by
  intro c p o h; rw [V.hs] at h; cases h

/-! ## User ids -/

theorem uid_lt {x : GroupDesc} (hx : x ∈ st.groups) (hsi : StateInv st) {a : Nat}
    (ha : a ∈ userAllocIds x) : a < st.nextAllocId := by
  unfold userAllocIds at ha
  obtain ⟨sl, hsl, he⟩ := List.mem_filterMap.1 ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  have h := wf_slot (si_wf hsi x hx) j hj
  rcases hsl : x.slots[j] with _ | ⟨a', r, o⟩ | _
  · rw [hsl] at he; cases he
  · rw [hsl] at he h; simp only [Option.some.injEq] at he; subst he; exact h.2.1
  · rw [hsl] at he; cases he

theorem filterMap_set_none {α β : Type} (φ : α → Option β) {y : α} (hy : φ y = none) :
    ∀ (M : List α) (i : Nat), ((M.set i y).filterMap φ).Sublist (M.filterMap φ)
  | [], _ => by simp
  | x :: l, 0 => by
    simp only [List.set_cons_zero, List.filterMap_cons, hy]
    cases φ x with
    | none => exact List.Sublist.refl _
    | some w => exact List.Sublist.cons _ (List.Sublist.refl _)
  | x :: l, i + 1 => by
    simp only [List.set_cons_succ, List.filterMap_cons]
    cases φ x with
    | none => exact filterMap_set_none φ hy l i
    | some w => exact (filterMap_set_none φ hy l i).cons_cons _

theorem flatMap_sub {α β : Type} (f : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, (φ (f x)).Sublist (φ x)) → ((l.map f).flatMap φ).Sublist (l.flatMap φ)
  | [], _ => List.Sublist.refl _
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    exact List.Sublist.append (h x (by simp)) (flatMap_sub f φ l (fun y hy => h y (by simp [hy])))

/-- The new state's ids when slot `idx` becomes free. -/
theorem uids_free (V : VS st g idx aid r0 off) (h3 : BitVec 8 × BitVec 16) (fm : BitVec 32)
    (N : Nat) : ((sU st g idx (.free (some h3)) fm N).groups.flatMap userAllocIds).Nodup := by
  obtain ⟨d1, -⟩ := V.hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine List.Nodup.sublist (flatMap_sub _ _ _ (fun x hx => ?_)) d1
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, nodup_map_inj (si_ids V.hsi) hx V.hg h]
    exact filterMap_set_none _ rfl _ _
  · rw [uG_ne h]; exact List.Sublist.refl _

/-- The new state's ids when slot `idx` gets the fresh id `st.nextAllocId`. -/
theorem uids_fresh (V : VS st g idx aid r0 off) (req o : Nat) (fm : BitVec 32) (N : Nat) :
    ((sU st g idx (.userAlloc st.nextAllocId req o) fm N).groups.flatMap userAllocIds).Nodup := by
  obtain ⟨d1, -⟩ := V.hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem V.hg
  have hn := si_ids V.hsi
  rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
  have k1 : ∀ x ∈ G1, userAllocIds (uG g.groupId (gU g idx (.userAlloc st.nextAllocId req o) fm) x) =
      userAllocIds x := by
    intro x hx
    have hne : x.groupId ≠ g.groupId := hn3 _ (List.mem_map_of_mem hx) _ List.mem_cons_self
    rw [uG_ne hne]
  have k2 : ∀ x ∈ G2, userAllocIds (uG g.groupId (gU g idx (.userAlloc st.nextAllocId req o) fm) x) =
      userAllocIds x := by
    intro x hx
    have hne : x.groupId ≠ g.groupId := fun e => hn2 (e ▸ List.mem_map_of_mem hx)
    rw [uG_ne hne]
  have hz : idx < g.slots.length := V.hidx
  obtain ⟨A, B, h1, h2⟩ := filterMap_set_split
    (fun sl : SlotStatus => match sl with
      | .userAlloc aid _ _ => some aid
      | _ => none) (y := .userAlloc st.nextAllocId req o) g.slots idx hz
    (by rw [V.hs]) rfl
  have hg' : userAllocIds (uG g.groupId (gU g idx (.userAlloc st.nextAllocId req o) fm) g) =
      A ++ st.nextAllocId :: B := by
    rw [uG_eq (x := g) rfl]; unfold userAllocIds; exact h2
  have hgo : userAllocIds g = A ++ aid :: B := h1
  show ((st.groups.map _).flatMap userAllocIds).Nodup
  rw [hG, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
    flatMap_map_congr _ _ _ k1, flatMap_map_congr _ _ _ k2, hg']
  rw [hG, List.flatMap_append, List.flatMap_cons, hgo] at d1
  have hfresh : ∀ x ∈ st.groups, st.nextAllocId ∉ userAllocIds x := fun x hx ha =>
    Nat.lt_irrefl _ (uid_lt hx V.hsi ha)
  have p1 := (List.perm_middle (a := aid) (l₁ := G1.flatMap userAllocIds ++ A)
    (l₂ := B ++ G2.flatMap userAllocIds))
  have p2 := (List.perm_middle (a := st.nextAllocId) (l₁ := G1.flatMap userAllocIds ++ A)
    (l₂ := B ++ G2.flatMap userAllocIds))
  have e1 : G1.flatMap userAllocIds ++ (A ++ aid :: B ++ G2.flatMap userAllocIds) =
      G1.flatMap userAllocIds ++ A ++ aid :: (B ++ G2.flatMap userAllocIds) := by simp
  have e2 : G1.flatMap userAllocIds ++ (A ++ st.nextAllocId :: B ++ G2.flatMap userAllocIds) =
      G1.flatMap userAllocIds ++ A ++ st.nextAllocId :: (B ++ G2.flatMap userAllocIds) := by simp
  rw [e1, p1.nodup_iff, List.nodup_cons] at d1
  rw [e2, p2.nodup_iff, List.nodup_cons]
  refine ⟨fun hm => ?_, d1.2⟩
  have hm' : st.nextAllocId ∈ st.groups.flatMap userAllocIds := by
    rw [hG, List.flatMap_append, List.flatMap_cons, hgo]
    simp only [List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr h)
  obtain ⟨x, hx, hxa⟩ := List.mem_flatMap.1 hm'
  exact hfresh x hx hxa

/-! ## The two replacements -/

theorem VS.c27 (V : VS st g idx aid r0 off) :
    (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
      g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 ∧ (g.sc < 48 → g.availMask = 0#32 ∧ g.freedMask = 0#32) :=
  (V.hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2 g V.hg

/-- The slot handed out again under the fresh id `st.nextAllocId` (`withUserSlot`). -/
theorem VS.uhW (V : VS st g idx aid r0 off) :
    UH st g idx (.userAlloc st.nextAllocId r0 off) g.freedMask (st.nextAllocId + 1) := by
  have hwf := V.wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c14, _, _, _, c18, _, _, c21, c22, _, _⟩ := hwf
  obtain ⟨a1, -, a3, a4, a5, a6⟩ := V.sl
  exact ⟨V.hsi, V.hg, V.hidx, V.nn, Nat.le_succ _, c18, c21, c22, c14, fun _ _ => rfl, id,
    fun h h48 => ((V.c27 h).2.2 h48).2, ⟨a1, Nat.lt_succ_self _, a3, a4, a5, a6⟩,
    uids_fresh V r0 off _ _⟩

theorem fm_get (fm : BitVec 32) {idx : Nat} (h : idx < 32) (j : Nat) :
    (fm ||| 1#32 <<< idx).getLsbD j = (fm.getLsbD j || decide (j = idx)) := by
  rw [BitVec.getLsbD_or, bit_get j h]

/-- The fast path's state: slot `idx` freed, its `freed_mask` bit set. -/
theorem VS.uhF (V : VS st g idx aid r0 off) (hfr : g.freedMask ≠ 0#32) (h3 : BitVec 8 × BitVec 16) :
    UH st g idx (.free (some h3)) (g.freedMask ||| 1#32 <<< idx) st.nextAllocId := by
  have hwf := V.wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c14, _, _, c17, c18, _, _, c21, c22, _, _⟩ := hwf
  have i32 := V.idx32
  obtain ⟨ba, bf, ba'⟩ := V.bits
  have hli : idx ≤ g.lastIdx := by have := V.hidx; omega
  have fne : g.freedMask ||| 1#32 <<< idx ≠ 0#32 := by
    intro h
    have := congrArg (fun x : BitVec 32 => x.getLsbD idx) h
    simp only [fm_get _ i32, decide_true, Bool.or_true, BitVec.getLsbD_zero] at this
    cases this
  refine ⟨V.hsi, V.hg, V.hidx, V.nn, Nat.le_refl _, ?_, ?_, ?_, fun h _ => c14 h (Or.inr hfr),
    fun j hj => by rw [fm_get _ i32, decide_eq_false hj, Bool.or_false], fun _ => fne,
    fun h h48 => absurd ((V.c27 h).2.2 h48).2 hfr, ?_, uids_free V h3 _ _⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, fm_get _ i32, BitVec.getLsbD_zero]
    have := congrArg (fun x : BitVec 32 => x.getLsbD j) c18
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    by_cases e : j = idx
    · subst e; rw [ba]; rfl
    · rw [decide_eq_false e, Bool.or_false, this]
  · rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow c21 (by rw [bit_toNat i32]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  · intro i h1 h2; rw [fm_get _ i32, c22 i h1 h2]; rfl
  · show (((g.availMask ||| (g.freedMask ||| 1#32 <<< idx)).getLsbD idx) || _) = true
    rw [BitVec.getLsbD_or, fm_get _ i32]; simp

theorem VS.neW (V : VS st g idx aid r0 off) :
    ¬ GroupEmpty (gU g idx (.userAlloc st.nextAllocId r0 off) g.freedMask) := by
  intro h
  obtain ⟨hh, e⟩ := h (SlotStatus.userAlloc st.nextAllocId r0 off)
    (List.mem_iff_getElem.2 ⟨idx, by simp [gU, V.hidx], by simp [gU]⟩)
  cases e

theorem set_map_uG {st : MallocngState} {g : GroupDesc} (hn : (st.groups.map GroupDesc.groupId).Nodup)
    (hg : g ∈ st.groups) {gPos : Nat} (hgp : st.groups[gPos]? = some g) (g1 g2 : GroupDesc)
    (hid : g1.groupId = g.groupId) :
    (st.groups.map (uG g.groupId g1)).set gPos g2 = st.groups.map (uG g.groupId g2) := by
  obtain ⟨hgl, hge⟩ := List.getElem?_eq_some_iff.1 hgp
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < st.groups.length := by simpa using h2
  simp only [List.getElem_set, List.getElem_map]
  by_cases e : gPos = k
  · subst e; rw [if_pos rfl, hge, uG_eq rfl]
  · rw [if_neg e]
    have hne : (st.groups[k]'hk).groupId ≠ g.groupId := by
      intro e'
      have h3 : (st.groups.map GroupDesc.groupId)[k]'(by simpa using hk) =
          (st.groups.map GroupDesc.groupId)[gPos]'(by simpa using hgl) := by
        simp only [List.getElem_map, hge]; exact e'
      exact e ((List.getElem_inj hn).1 h3).symm
    rw [uG_ne hne, uG_ne hne]

/-- `Vacated`: the vacated state, handed out again under a fresh id, meets the invariants. -/
theorem VS.vacated (V : VS st g idx aid r0 off) (hmx : MExtraInv st) (hnet : NoEmptyTrimmed st)
    {gPos : Nat} (hgp : st.groups[gPos]? = some g) (h3 : BitVec 8 × BitVec 16) :
    Vacated (sV st g idx h3) gPos idx := by
  have U := V.uhW
  have hgp' : (sV st g idx h3).groups[gPos]? = some (gU g idx (.free (some h3)) g.freedMask) := by
    show (st.groups.map _)[gPos]? = _
    rw [List.getElem?_map, hgp]; simp [uG_eq]
  have hw : withUserSlot (sV st g idx h3) gPos idx r0 off =
      sU st g idx (.userAlloc st.nextAllocId r0 off) g.freedMask (st.nextAllocId + 1) := by
    unfold withUserSlot
    rw [hgp']
    show ({ (sV st g idx h3) with nextAllocId := st.nextAllocId + 1, groups := (st.groups.map (uG g.groupId (gU g idx (.free (some h3)) g.freedMask))).set gPos { gU g idx (.free (some h3)) g.freedMask with slots := (gU g idx (.free (some h3)) g.freedMask).slots.set idx (SlotStatus.userAlloc st.nextAllocId r0 off) } } : MallocngState) = _
    rw [set_map_uG (si_ids V.hsi) V.hg hgp (gU g idx (.free (some h3)) g.freedMask) _ rfl]
    have e : ({ gU g idx (.free (some h3)) g.freedMask with slots := (gU g idx (.free (some h3)) g.freedMask).slots.set idx (SlotStatus.userAlloc st.nextAllocId r0 off) } : GroupDesc) =
        gU g idx (.userAlloc st.nextAllocId r0 off) g.freedMask := by
      simp [gU, List.set_set]
    rw [e]
    rfl
  refine ⟨_, hgp', ⟨h3, by simp [gU, V.hidx]⟩, r0, off, ?_, ?_, ?_⟩ <;> rw [hw]
  · exact U.si
  · exact U.mextra V.neW hmx
  · exact U.net V.neW hnet

end

end Q812CF

end
end

section
section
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

/-- The code segment as `m` holds it. -/
def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

/-- The instruction word at file offset `o` of the code segment. -/
def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q772

end
end

section
section
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]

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

theorem code_write8 {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : Code m) (ha : IsRw m a) :
    Code (m.write8 a v) := by
  intro i hi
  have hi' := h i hi
  have ne : 0x1001000#64 + BitVec.ofNat 64 i ≠ a := by
    intro e
    rw [e, ha.1] at hi'
    exact absurd hi'.1 (by decide)
  rw [perm_write8, read8_write8, if_neg ne]
  exact hi'

/-- `n` writable bytes at `a`. -/
def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

theorem rwN_write8 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 8)
    (h : RwN m x n) : RwN (m.write8 a v) x n := fun i hi => isRw_write8 _ _ _ _ (h i hi)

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

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem rwN_write64 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 64)
    (h : RwN m x n) : RwN (m.write64 a v) x n := by
  unfold Mem.write64
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _
    (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))))))

theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

theorem code_write64 {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : Code m) (ha : RwN m a 8) :
    Code (m.write64 a v) := by
  unfold Mem.write64
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _
    (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (k 4 (by omega)))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (k 5 (by omega))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 6 (by omega)))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 7 (by omega))))))))

/-- `x` is not among the `n` bytes at `a`. -/
def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write32_off (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Off x a 4) :
    (m.write32 a v).read8 x = m.read8 x := by
  unfold Mem.write32
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q772

namespace Q772

end Q772

end
end

section
section
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_nonDit (l : List (BitVec 64)) : Clean [.nonDit l] := by
  intro e h; simp at h; subst h; rfl

/-! ## Register-only and control-flow instructions -/

theorem exec_adrp (s : State) (d : BitVec 5) (off pcv v : BitVec 64) (hd : (d == 31#5) = false)
    (hpc : s.pc = pcv) (h : (pcv &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hpc; subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

end Q772

end
end

section
section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

/-- `T` differs from `E` at most in `x0`–`x18`, the flags and the program counter (and memory,
which is said separately). -/
structure Fr (E T : State) : Prop where
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vregs : T.vregs = E.vregs
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os

theorem Fr.upd {E T : State} (h : Fr E T) (r : RegFile) (pc : BitVec 64) (ps : PState)
    (hr : ∀ j : BitVec 5, 18 < j.toNat → r.read j = T.regs.read j) :
    Fr E { T with regs := r, pc := pc, pstate := ps } :=
  ⟨fun j hj => (hr j hj).trans (h.regs j hj), h.sp, h.vregs, h.status, h.tp, h.fpsr, h.dit,
    h.excl, h.os⟩

end Q772

namespace Q772

end Q772

end
end

section
section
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


def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)


/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x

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
end

section
section
/-!
# q812 level 1: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`malloc` and `free` are one `b` to `__libc_malloc_impl` / `__libc_free`; `realloc(NULL, n)` runs
ten instructions of `__libc_realloc` (saving and restoring `x29 x30 x21 x22` on the stack) and
branches to `__libc_malloc_impl` with `x0 = n`. Each contract follows from the callee's contract
(`minv_mallocImplOk_v2`, `minv_libcFreeOk_v2`) applied to the state at the tail branch's target.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W2

/-! ## A tail call in lockstep -/

/-! ## Steps before the tail branch -/

/-! ## Return sites -/

/-! ## A state with only its program counter changed -/

/-! ## `malloc` -/

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem e_nil (u u' : State) (i : Instr) (hd : u.dit = true) (hcov : isDitCovered i = true)
    (hb : instEffectsBase u u' i = []) : instEffects u u' i = [] := by
  unfold instEffects; rw [hd, hcov]; exact hb

theorem x_stpPre (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read 29)).write64 (u.sp + off + 8#64)
          (u.regs.read 30)), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PreIndex .sp off) = (u.sp + off, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.writeReg64]
  rfl

theorem e_stpPre (u u' : State) (off : BitVec 64) (hd : u.dit = true) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.PreIndex .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_stp (u : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) :
    execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read r1)).write64 (u.sp + off + 8#64)
          (u.regs.read r2)), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, h1, h2]

theorem e_stp (u u' : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldp (u : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) u
      = { u with regs := ((u.regs.write d1 (u.mem.read64 (u.sp + off))).write d2
          (u.mem.read64 (u.sp + off + 8#64))), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]

theorem e_ldp (u u' : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off))
      = [.memRead (u.sp + off) 8, .memRead (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldpPost (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := ((u.regs.write 29 (u.mem.read64 u.sp)).write 30
          (u.mem.read64 (u.sp + 8#64))), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PostIndex .sp off) = (u.sp, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

theorem e_ldpPost (u u' : State) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off))
      = [.memRead u.sp 8, .memRead (u.sp + 8#64) 8] := by
  have e : (evalAddrMode u (.PostIndex .sp off)).1 = u.sp := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_movsp (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) u
      = { u with regs := u.regs.write 29 u.sp, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add, BitVec.add_zero]

theorem x_movx (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift64]

/-! ## The states of the prefix -/

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem spAl (u : State) (h : u.sp.toNat % 16 = 0) : u.spAligned = true := by
  unfold CpuState.spAligned
  rw [show (0b1111#64 : BitVec 64) = 15#64 from rfl, al16 _ h]
  rfl

theorem wrote_w64' {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') (a v : BitVec 64)
    (ha : Q772.InSet A a 8) (h : Q772.RwN m a 8) : Q772.Wrote A m (m'.write64 a v) :=
  w.trans (Q772.Wrote.w64 v ha (w.rwN h))

/-! ## What the stack writes keep -/

theorem img_got {a : BitVec 64} (h : InGot a) : InImage a := by
  unfold InGot at h; unfold InImage InRange
  have e1 : gotAddr.toNat = 0x100fe10 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; unfold gotLen at h; omega

theorem img_vmlock {a : BitVec 64} (h : InVmlock a) : InImage a := by
  unfold InVmlock InRange at h; unfold InImage InRange
  have e1 : vmlockAddr.toNat = 0x1011e20 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem img_frozen {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  rcases h with h | h | h | ⟨h, -⟩
  · exact img_got h
  · unfold InRange at h; unfold InImage InRange
    have e1 : libcAddr.toNat = 0x1010f78 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega
  · exact img_vmlock h
  · unfold InThreadDesc InRange at h; unfold InImage InRange
    have e1 : threadDescAddr.toNat = 0x1011088 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega

theorem mr_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-- The image stays loaded when only read-write bytes off the image change. -/
theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Q772.Wrote A s.mem s'.mem) (hA : ∀ x, A x → IsRw s.mem x ∧ ¬ InImage x) :
    ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    refine ⟨(w.perm _).trans a, mr_of (w.perm _) (w.vm _) b, (w.rd _ ?_).trans c⟩
    intro ha
    have hp := (hA _ ha).1.1
    rw [a] at hp
    have e : r.perm = Perm.rw := (Option.some.inj hp)
    rw [e] at hfr
    exact absurd hfr (by decide)
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, mr_of (w.perm _) (w.vm _) b, (w.rd _ fun ha => ?_).trans c⟩
    refine (hA _ ha).2 (img_got ?_)
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

/-! ## `realloc(NULL, n)` -/

end Q812W2

end
end

section
section
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

abbrev TR (k : State → State) (s : Bool → State) (S : Bool → State) (Q : (Bool → State) → Prop) :
    Prop :=
  Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-- `v` with register `d` set to `x`. -/
def upd (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = d then x else v j

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

def fsub64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

def fsub32 (x y : BitVec 64) : PState :=
  (AddWithCarry32 (x.setWidth 32) (~~~(y.setWidth 32)) true).2

theorem fsub64_z (x y : BitVec 64) : (fsub64 x y).z = decide (x = y) := by
  unfold fsub64 AddWithCarry64
  simp only
  by_cases h : x = y
  · subst h; simp
    bv_omega
  · simp [h]
    bv_omega

theorem fsub64_c (x y : BitVec 64) : (fsub64 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub64 AddWithCarry64
  simp only [BitVec.msb_eq_decide]
  simp
  bv_omega

theorem se33 (x : BitVec 64) (hx : x.toNat < 2^31) :
    (BitVec.signExtend 33 (BitVec.setWidth 32 x)).toNat = x.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem fsub32_ge (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ((fsub32 x y).n == (fsub32 x y).v) = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp [se33 x hx, se33 y hy]
  by_cases h : y.toNat ≤ x.toNat
  · have h1 : (1 + (4294967295 - y.toNat % 4294967296 + x.toNat % 4294967296)) % 4294967296
        < 2147483648 := by omega
    have h2 : (1 + (8589934591 - y.toNat + x.toNat)) % 8589934592 < 4294967296 := by omega
    simp [h, Nat.not_le.mpr h1, Nat.not_le.mpr h2]
  · have h1 : 2147483648 ≤ (1 + (4294967295 - y.toNat % 4294967296 + x.toNat % 4294967296))
        % 4294967296 := by omega
    have h2 : 4294967296 ≤ (1 + (8589934591 - y.toNat + x.toNat)) % 8589934592 := by omega
    simp [h, h1, h2]

theorem fsub32_z (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    (fsub32 x y).z = decide (x.toNat = y.toNat) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.toNat = y.toNat
  · simp [h]; bv_omega
  · simp [h]; bv_omega

theorem fsub32_c (x y : BitVec 64) (hx : x.toNat < 2^32) (hy : y.toNat < 2^32) :
    (fsub32 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp
  omega


theorem c_gt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GT (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy, fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_le32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LE (fsub32 x y) = decide (x.toNat ≤ y.toNat) := by
  have := c_gt32 x y hx hy
  simp only [ConditionHolds] at this ⊢
  rw [this]; by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega

theorem c_ge32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GE (fsub32 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy]

theorem c_lt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LT (fsub32 x y) = decide (x.toNat < y.toNat) := by
  have := fsub32_ge x y hx hy
  simp only [ConditionHolds]
  revert this
  cases (fsub32 x y).n <;> cases (fsub32 x y).v <;> simp <;> omega

theorem c_hi32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .HI (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_c x y (by omega) (by omega), fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_cs64 (x y : BitVec 64) :
    ConditionHolds .CS (fsub64 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub64_c]

/-- The flags of `ANDS`/`TST` with result `r`. -/
def flog (r : BitVec 64) : PState := { n := r.msb, z := r == 0#64, c := false, v := false }

theorem c_eq_log (r : BitVec 64) : ConditionHolds .EQ (flog r) = decide (r = 0#64) := by
  simp only [ConditionHolds, flog]
  by_cases h : r = 0#64
  · subst h; rfl
  · simp [h]

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the leaf `__malloc_allzerop` (`0x100cbb4`–`0x100cd20`)

On a block `P` whose in-band header and group `meta` are as `mallocng` lays them out, the leaf
returns `1` exactly when the block's group is individually mapped (size class 63) or a trimmed
single-slot group, and `0` otherwise, reading only the header, the `meta`, the `meta_area` check
word, the secret and the size-class table.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The inputs of the leaf, the same in both runs. -/
structure AZ (m : Memory) (P M F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8)
    (AV FM : BitVec 32) (U : BitVec 16) : Prop where
  r4 : m.read8 (P + 0xfffffffffffffffc#64) = 0#8
  r3 : m.read8 (P + 0xfffffffffffffffd#64) = hb
  r2 : m.read16 (P + 0xfffffffffffffffe#64) = W
  rG : m.read64 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) = M
  rM16 : m.read64 (M + 0x10#64) = P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))
  rF8 : m.read8 (M + 0x20#64) = F8
  rAV : m.read32 (M + 0x18#64) = AV
  rFM : m.read32 (M + 0x1c#64) = FM
  rK1 : m.read64 (0x1011000#64 + 0x218#64) = K
  rK2 : m.read64 ((M &&& 0xfffffffffffff000#64) + 0#64) = K
  rF16 : m.read16 (M + 0x20#64) = F16
  rF : m.read64 (M + 0x20#64) = F
  c4 : m.canRead (P + 0xfffffffffffffffc#64) 1 = true
  c3 : m.canRead (P + 0xfffffffffffffffd#64) 1 = true
  c2 : m.canRead (P + 0xfffffffffffffffe#64) 2 = true
  cG : m.canRead (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) 8 = true
  cM16 : m.canRead (M + 0x10#64) 8 = true
  cF8 : m.canRead (M + 0x20#64) 1 = true
  cAV : m.canRead (M + 0x18#64) 4 = true
  cFM : m.canRead (M + 0x1c#64) 4 = true
  cK1 : m.canRead (0x1011000#64 + 0x218#64) 8 = true
  cK2 : m.canRead ((M &&& 0xfffffffffffff000#64) + 0#64) 8 = true
  cF16 : m.canRead (M + 0x20#64) 2 = true
  cF : m.canRead (M + 0x20#64) 8 = true


theorem v1 (hb : BitVec 8) : BitVec.setWidth 64 hb &&& 31#64 = BitVec.ofNat 64 (hb.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  have := hb.isLt
  rw [show (31 : Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem v2 (W : BitVec 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 W <<< 4) = BitVec.ofNat 64 (16 * W.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := W.isLt
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem v3 (W : BitVec 16) :
    (AddWithCarry64 (18446744073709551600#64)
      (~~~BitVec.signExtend 64 (BitVec.ofNat 32 (16 * W.toNat))) true).fst
      = 18446744073709551600#64 - BitVec.ofNat 64 (16 * W.toNat) := by
  have := W.isLt
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · unfold AddWithCarry64
    simp
    bv_omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem lsb_shr (AV : BitVec 32) (i : Nat) (hi : i < 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 AV >>> i))).getLsbD 0
      = AV.getLsbD i := by
  simp [BitVec.getLsbD_setWidth]
  omega

/-- The leaf's result. -/
def azRes (F16 : BitVec 16) (F8 : BitVec 8) (F : BitVec 64) (U : BitVec 16) : BitVec 64 :=
  if F16.toNat / 64 % 64 = 63 ∨ (F16.toNat / 64 % 64 ≤ 47 ∧ F8.toNat % 32 = 0 ∧
      0 < F.toNat / 4096 ∧ F.toNat / 4096 * 4096 - 16 < U.toNat * 16) then 1#64 else 0#64

theorem v_sc (F16 : BitVec 16) :
    BitVec.setWidth 64 F16 >>> 6 &&& 63#64 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (63 : Nat) = 2^6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := F16.isLt
  omega

theorem and4032 (n : Nat) : n &&& 4032 = (n / 64 % 64) * 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (64 : Nat) = 2^6 by rfl, Nat.testBit_mul_two_pow]
  by_cases h : 6 ≤ i
  · have e : (4032 : Nat).testBit i = decide (i < 12) := by
      rcases Nat.lt_or_ge i 12 with h' | h'
      · have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [decide_eq_false (Nat.not_lt.mpr h')]
        apply Nat.testBit_lt_two_pow
        calc 4032 < 2 ^ 12 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h'
    rw [e, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [h, decide_true, Bool.true_and]
    rw [show i - 6 + 6 = i by omega]
    by_cases h2 : i < 12
    · simp [h2, show i - 6 < 6 by omega]
    · simp [h2, show ¬ i - 6 < 6 by omega]
  · have e : (4032 : Nat).testBit i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [e, h]

theorem and_page (n : Nat) (hn : n < 2^64) : n &&& 18446744073709547520 = n / 4096 * 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (18446744073709547520 : Nat) = (2^52 - 1) * 2^12 by rfl,
    show (4096 : Nat) = 2^12 by rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 12 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 12 + 12 = i by omega]
    by_cases h2 : i - 12 < 52
    · simp [h2]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, this]
  · simp [h]
theorem toNat_page (F : BitVec 64) : (F &&& 0xfffffffffffff000#64).toNat = F.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]; exact and_page _ F.isLt

theorem awc_m1 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).fst = x - 1#64 := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega
theorem mul_small (a : Nat) (U : BitVec 16) (h : a * U.toNat < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 a * BitVec.setWidth 32 U) = BitVec.ofNat 64 (a * U.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := U.isLt
  simp [BitVec.toNat_mul]
  generalize a * U.toNat = x at *; omega
theorem add_small (p : Nat) (U : BitVec 16) (h : U.toNat + p < 2^32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 U + BitVec.ofNat 32 p) = BitVec.ofNat 64 (U.toNat + p) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]; omega

theorem awc_m16 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551599#64 true).fst = x - 16#64 := by
  unfold AddWithCarry64; simp; bv_omega
theorem ofNat_sub1 (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2^64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
theorem se16 (W : BitVec 16) : BitVec.signExtend 64 (BitVec.setWidth 32 W) = BitVec.setWidth 64 W := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp
  · rw [BitVec.msb_eq_decide]; simp; have := W.isLt; omega

end Q812C

end
end

section
section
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

theorem le16 (v : BitVec 16) : v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem le32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem le64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem bytesAt_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (j : Nat) : BytesAt m (a + BitVec.ofNat 64 j) (bs.drop j) := by
  intro i hi
  rw [add_ofNat_add]
  simp only [List.length_drop] at hi
  have := h (j + i) (by omega)
  rw [List.getElem_drop]; exact this

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

theorem u64_read {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read64 a = v ∧ m.canRead a 8 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 8 (Nat.le_refl _))⟩
  unfold Mem.read64
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2,
    (h 4 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 5 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 6 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 7 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le64 v

theorem u32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} (h : U32At m a v) :
    m.read32 a = v ∧ m.canRead a 4 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 4 (Nat.le_refl _))⟩
  unfold Mem.read32
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le32 v

theorem u16_read {m : Memory} {a : BitVec 64} {v : BitVec 16} (h : BytesAt m a (leBytes16 v)) :
    m.read16 a = v ∧ m.canRead a 2 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (Nat.le_refl _))⟩
  unfold Mem.read16
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le16 v

theorem u8_read {m : Memory} {a : BitVec 64} {v : BitVec 8} {bs : List (BitVec 8)}
    (h : BytesAt m a (v :: bs)) : m.read8 a = v ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 1 (by simp))⟩
  have := (h 0 (by simp)).2
  rw [show a + BitVec.ofNat 64 0 = a by simp] at this
  exact this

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

/-- Read-only data as `m` holds it. -/
def RoData (m : Memory) : Prop :=
  ∀ i, i < 0x1000 → (∃ q, m.perm (0x1000000#64 + BitVec.ofNat 64 i) = some q ∧ q.r = true) ∧
    m.metaReadable (0x1000000#64 + BitVec.ofNat 64 i) = true ∧
    m.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i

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

theorem units_big : ∀ sc, sc < 48 → 28 ≤ sc → 292 ≤ sizeClassUnits sc := by
  decide

theorem units_27 : sizeClassUnits 27 = 255 := by decide

/-! ## Facts of a group -/

theorem si_trim {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h28⟩ := hsi
  exact h28.2.2.1

theorem si_ma {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h18, _⟩ := hsi
  exact h18

theorem stride_mod (g : GroupDesc) : g.stride % 16 = 0 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT
  split
  · split
    · omega
    · omega
  · omega

/-- The inputs of the leaf and the facts it needs, for a user block of `g`. -/
structure AZF (m : Memory) (st : MallocngState) (g : GroupDesc) (idx req off : Nat) : Prop where
  az : AZ m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) g.metaAddr
    (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) st.secret
    (ibHdrByte idx ((g.stride - 4) - (16 * off + req)))
    (BitVec.ofNat 16 (idx * (g.stride / 16) + off))
    ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 8 8 ++
      (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8)
    ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8)
    g.availMask g.freedMask (BitVec.ofNat 16 (sizeClassUnits g.sc))
  pTo : (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
    g.groupAddr.toNat + (16 + idx * g.stride + 16 * off)
  fl : (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).toNat =
    g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096

theorem hdr_at {m : Memory} {g : GroupDesc} {idx aid req off : Nat}
    (h : SlotRep m g (.userAlloc aid req off) idx) :
    BytesAt m (g.slotAddr idx + BitVec.ofNat 64 (16 * off) - 4#64)
      (0#8 :: ibHdrByte idx ((g.stride - 4) - (16 * off + req)) ::
        leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + off))) := by
  have hp := h.1
  unfold SlotPrefixRep at hp
  split at hp
  · rename_i h0
    subst h0
    rw [show g.slotAddr idx + BitVec.ofNat 64 (16 * 0) = g.slotAddr idx by simp]
    exact hp
  · exact hp.2

theorem a_fc (P : BitVec 64) : P + 0xfffffffffffffffc#64 = P - 4#64 := by bv_omega
theorem a_fd (P : BitVec 64) : P + 0xfffffffffffffffd#64 = P - 4#64 + BitVec.ofNat 64 1 := by bv_omega
theorem a_fe (P : BitVec 64) : P + 0xfffffffffffffffe#64 = P - 4#64 + BitVec.ofNat 64 2 := by bv_omega

theorem azf_of {s : State} {st : MallocngState} (hsi : StateInv st) (hrep : MRep s st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) : AZF s.mem st g idx req off := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, ⟨ma, hma, k, hk, hM⟩, _, hG16, hli32, _, hfr, h9, h10, _, h12, _, _, h15, _, h17,
    _⟩ := hwf
  obtain ⟨gPrev, gNext, gMem, gAv, gFm, gFl, gGrp, _, _, _, gSlots, _⟩ := hrep.2.2.2.1 g hg
  have hsr := gSlots idx hidx
  rw [hs] at hsr
  have hH := hdr_at hsr
  have hmaR := hrep.2.1 ma hma
  have hmaI := si_ma hsi ma hma
  have hctx := hrep.1.1
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  -- the offset in units
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hW : idx * (g.stride / 16) + off < 65536 := by
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      have := Nat.mul_le_mul_right g.stride (show g.lastIdx + 1 ≤ g.lastIdx + 1 from Nat.le_refl _)
      omega
    · have : idx = 0 := by omega
      subst this; simp; omega
  have hWn : (BitVec.ofNat 16 (idx * (g.stride / 16) + off)).toNat = idx * (g.stride / 16) + off := by
    simp; omega
  have hGa : g.slotAddr idx + BitVec.ofNat 64 (16 * off) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * (BitVec.ofNat 16 (idx * (g.stride / 16) + off)).toNat))
      = g.groupAddr := by
    rw [hWn]
    apply BitVec.eq_of_toNat_eq
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    have hb := F.bound
    have hf := F.fp
    have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, hP]
    simp only [BitVec.toNat_ofNat]
    generalize idx * (g.stride / 16) = t at *
    omega
  -- the `meta_area` page
  have hMb : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_page, hM, toNat_add_ofNat _ _ (by unfold PURE_USER_VA_LIMIT at hmaI; unfold META_AREA_NSLOTS at hmaI; omega)]
    unfold META_AREA_NSLOTS at hmaI
    omega
  obtain ⟨rG, cG⟩ := u64_read gGrp
  obtain ⟨rM, cM⟩ := u64_read gMem
  obtain ⟨rAV, cAV⟩ := u32_read gAv
  obtain ⟨rFM, cFM⟩ := u32_read gFm
  obtain ⟨rF, cF⟩ := u64_read gFl
  obtain ⟨rF16, cF16, rF8, cF8⟩ := u64_low gFl
  obtain ⟨rK, cK⟩ := u64_read hctx
  obtain ⟨rK2, cK2⟩ := u64_read hmaR.2.1
  obtain ⟨r4, c4⟩ := u8_read hH
  obtain ⟨r3, c3⟩ := u8_read (bytesAt_drop hH 1)
  obtain ⟨r2, c2⟩ := u16_read (bytesAt_drop hH 2)
  have eK : (0x1011000#64 + 0x218#64 : BitVec 64) = mallocCtxAddr := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hP, ?_⟩
  · rw [a_fc]; exact r4
  · rw [a_fd]; exact r3
  · rw [a_fe]; exact r2
  · rw [hGa]; exact rG
  · rw [hGa]; exact rM
  · exact rF8
  · exact rAV
  · exact rFM
  · rw [eK]; exact rK
  · rw [hMb, BitVec.add_zero]; exact rK2
  · exact rF16
  · exact rF
  · rw [a_fc]; exact c4
  · rw [a_fd]; exact c3
  · rw [a_fe]; exact c2
  · rw [hGa]; exact cG
  · exact cM
  · exact cF8
  · exact cAV
  · exact cFM
  · rw [eK]; exact cK
  · rw [hMb, BitVec.add_zero]; exact cK2
  · exact cF16
  · exact cF
  · rw [hfr]
    apply toNat_pack
    by_cases h0 : 0 < g.mapPages
    · have := F.bound; unfold fpLen at this; simp only [h0, if_true] at this; omega
    · omega

/-! ## The leaf's numeric hypotheses and its result -/

def zF (g : GroupDesc) : BitVec 64 := packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
def zHb (g : GroupDesc) (idx req off : Nat) : BitVec 8 := ibHdrByte idx ((g.stride - 4) - (16 * off + req))
def zW (g : GroupDesc) (idx off : Nat) : BitVec 16 := BitVec.ofNat 16 (idx * (g.stride / 16) + off)
def zF16 (g : GroupDesc) : BitVec 16 := (zF g).extractLsb' 8 8 ++ (zF g).extractLsb' 0 8
def zF8 (g : GroupDesc) : BitVec 8 := (zF g).extractLsb' 0 8
def zU (g : GroupDesc) : BitVec 16 := BitVec.ofNat 16 (sizeClassUnits g.sc)

theorem hb_mod (idx r : Nat) : (ibHdrByte idx r).toNat % 32 = idx % 32 := by
  unfold ibHdrByte
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem f16_toNat (F : BitVec 64) : (F.extractLsb' 8 8 ++ F.extractLsb' 0 8).toNat = F.toNat % 65536 := by
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  omega

/-- The leaf's hypotheses for a user block of `g` (beyond `AZ` and the table reads). -/
structure AZN (g : GroupDesc) (idx req off : Nat) (P : BitVec 64) : Prop where
  hP : P &&& 0xf#64 = 0#64
  hli : (zHb g idx req off).toNat % 32 ≤ (zF8 g).toNat % 32
  hav : g.availMask.getLsbD ((zHb g idx req off).toNat % 32) = false
  hfm : g.freedMask.getLsbD ((zHb g idx req off).toNat % 32) = false
  hF8 : (zF8 g).toNat = (zF g).toNat % 256
  hF16 : (zF16 g).toNat = (zF g).toNat % 65536
  hsc : (zF16 g).toNat / 64 % 64 ≤ 47 ∨ (zF16 g).toNat / 64 % 64 = 63
  hA63 : (zF16 g).toNat / 64 % 64 = 63 → 0 < (zF g).toNat / 4096 ∧
    (zW g idx off).toNat + 1 ≤ (zF g).toNat / 4096 * 256
  hB : (zF16 g).toNat / 64 % 64 ≤ 47 →
    1 ≤ (zU g).toNat ∧ (zU g).toNat ≤ 8191 ∧
    ((zHb g idx req off).toNat % 32) * (zU g).toNat ≤ (zW g idx off).toNat ∧
    (zW g idx off).toNat < ((zHb g idx req off).toNat % 32) * (zU g).toNat + (zU g).toNat ∧
    (0 < (zF g).toNat / 4096 → (zW g idx off).toNat + 1 ≤ (zF g).toNat / 4096 * 256)
  sc : (zF16 g).toNat / 64 % 64 = g.sc
  res : azRes (zF16 g) (zF8 g) (zF g) (zU g) = 1#64 → g.sc = MMAP_SC ∨ TrimmedGroup g

theorem azn_of {s : State} {st : MallocngState} (hsi : StateInv st) (hrep : MRep s st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) :
    AZN g idx req off (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) := by
  have A := azf_of hsi hrep hg hidx hs
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, _, _, hG16, hli32, _, hfr, h9, h10, _, h12, _, _, h15, _, h17, _⟩ := hwf
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hoff255 : off ≤ 255 := hsl.2.2.1
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hfl : (zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := A.fl
  have hhb : (zHb g idx req off).toNat % 32 = idx := by
    unfold zHb; rw [hb_mod]; omega
  have hF16 : (zF16 g).toNat = (zF g).toNat % 65536 := f16_toNat _
  have hF8 : (zF8 g).toNat = (zF g).toNat % 256 := by
    unfold zF8; simp [BitVec.extractLsb'_toNat]
  have hscv : g.sc % 64 = g.sc := by rcases h9 with h | h <;> unfold MMAP_SC at * <;> omega
  have hsc : (zF16 g).toNat / 64 % 64 = g.sc := by rw [hF16, hfl]; omega
  have hmp : (zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hli8 : (zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hU : (zU g).toNat = sizeClassUnits g.sc := by
    unfold zU; simp; rcases h9 with h | h
    · have := (units_le _ h).2; omega
    · unfold MMAP_SC at h; rw [h]; decide
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hWn : (zW g idx off).toNat = idx * (g.stride / 16) + off := by
    unfold zW; simp
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      omega
    · have : idx = 0 := by omega
      subst this; simp; omega
  -- `W + 1 ≤ mapPages * 256` for a group with its own mapping
  have hWmp : 0 < g.mapPages → (zW g idx off).toNat + 1 ≤ g.mapPages * 256 := by
    intro h0
    have h12' := (h12 h0).2.2.2.1
    have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    have := Nat.mul_le_mul_right g.stride (show idx + 1 ≤ g.lastIdx + 1 by omega)
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    rw [hWn]
    rw [Nat.add_mul, Nat.one_mul] at this
    generalize idx * (g.stride / 16) = t at *
    omega
  refine ⟨?_, ?_, ?_, ?_, hF8, hF16, ?_, ?_, ?_, hsc, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, A.pTo]
    simp only [BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    omega
  · rw [hhb, hli8]; exact hidxl
  · rw [hhb]
    have := hsl.1
    simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or] at this
    exact this.1.1
  · rw [hhb]
    have := hsl.1
    simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or] at this
    exact this.1.2
  · rw [hsc]; rcases h9 with h | h
    · left; omega
    · right; unfold MMAP_SC at h; exact h
  · intro h63
    rw [hsc] at h63
    have := h10 h63
    rw [hmp]
    exact ⟨this.2.1, hWmp this.2.1⟩
  · intro h47
    rw [hsc] at h47
    rw [hU, hhb, hWn, hmp]
    have hu := units_le _ (show g.sc < 48 by omega)
    refine ⟨hu.1, hu.2, ?_, ?_, fun h0 => by rw [← hWn]; exact hWmp h0⟩
    · by_cases hc : g.lastIdx = 0 ∧ 0 < g.mapPages
      · have : idx = 0 := by omega
        subst this; simp
      · have hst : g.stride = sizeClassUnits g.sc * 16 := by
          unfold GroupDesc.stride groupStride sizeClassStride UNIT
          rw [if_pos (show g.sc < 48 by omega), if_neg (by simpa using hc)]
        rw [hst, Nat.mul_div_cancel _ (by decide)]; omega
    · by_cases hc : g.lastIdx = 0 ∧ 0 < g.mapPages
      · have hst : g.stride = g.mapPages * 4096 - 16 := by
          unfold GroupDesc.stride groupStride
          rw [if_pos (show g.sc < 48 by omega), if_pos (by simp [hc.1, hc.2])]
        have hi0 : idx = 0 := by omega
        subst hi0
        simp only [Nat.zero_mul, Nat.zero_add]
        rcases si_trim hsi g hg (by omega) hc.1 hc.2 with h28 | ⟨h27, h1⟩
        · have := units_big _ (by omega) h28; omega
        · rw [h27, units_27]; rw [hst, h1] at hoff; omega
      · have hst : g.stride = sizeClassUnits g.sc * 16 := by
          unfold GroupDesc.stride groupStride sizeClassStride UNIT
          rw [if_pos (show g.sc < 48 by omega), if_neg (by simpa using hc)]
        rw [hst] at hoff
        rw [hst, Nat.mul_div_cancel _ (by decide)]; omega
  · intro hr
    unfold azRes at hr
    split at hr
    · rename_i hc
      rw [hsc, hli8, hmp, hU] at hc
      rcases hc with hc | ⟨h47, hl0, hm0, hlt⟩
      · left; exact hc
      · right
        refine ⟨by omega, hl0, hm0, ?_⟩
        unfold sizeClassStride UNIT; omega
    · cases hr

/-! ## The leaf's reads in two memories that agree on them -/

theorem canRead_congr {m m' : Memory} (hp : ∀ a, m'.perm a = m.perm a)
    (hv : ∀ a, m'.vmMeta a = m.vmMeta a) : ∀ n a, m'.canRead a n = m.canRead a n := by
  have k1 : ∀ n a, m'.allPerm (·.r) a n = m.allPerm (·.r) a n := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; unfold Mem.allPerm; rw [hp a, ih]
  have k2 : ∀ n a, m'.allMetaReadable a n = m.allMetaReadable a n := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; unfold Mem.allMetaReadable; rw [metaReadable_eq (hv a), ih]
  intro n a
  unfold Mem.canRead; rw [k1, k2]

theorem rd64_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 8 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem rd32_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 4 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem rd16_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 2 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read16 x = m.read16 x := by
  unfold Mem.read16
  rw [h 0 (by decide), h 1 (by decide)]

theorem rd8_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 1 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read8 x = m.read8 x := by
  have := h 0 (by decide); simpa using this

/-- The bytes the leaf reads (the table aside). -/
def RS (P W M : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ i, i < 4 ∧ a = P - 4#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = P + (0xfffffffffffffff0#64 - W) + BitVec.ofNat 64 i) ∨
  (∃ i, i < 24 ∧ a = M + 0x10#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = 0x1011218#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = (M &&& 0xfffffffffffff000#64) + BitVec.ofNat 64 i)

theorem AZ.transfer {m m' : Memory} {P M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16}
    {F8 : BitVec 8} {AV FM : BitVec 32} {U : BitVec 16} (h : AZ m P M F K hb W F16 F8 AV FM U)
    (hp : ∀ a, m'.perm a = m.perm a) (hv : ∀ a, m'.vmMeta a = m.vmMeta a)
    (hr : ∀ a, RS P (BitVec.ofNat 64 (16 * W.toNat)) M a → m'.read8 a = m.read8 a) :
    AZ m' P M F K hb W F16 F8 AV FM U := by
  have cr := canRead_congr hp hv
  have hP : ∀ i, i < 4 → ∀ x, x = P - 4#64 + BitVec.ofNat 64 i → m'.read8 x = m.read8 x :=
    fun i hi x hx => hr x (Or.inl ⟨i, hi, hx⟩)
  have hG : ∀ i, i < 8 → m'.read8 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) +
      BitVec.ofNat 64 i) = m.read8 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) +
      BitVec.ofNat 64 i) :=
    fun i hi => hr _ (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have hM : ∀ j, ∀ i, j + i < 24 → m'.read8 (M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i) =
      m.read8 (M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i) := by
    intro j i hi
    have e : M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i = M + 0x10#64 + BitVec.ofNat 64 (j + i) := by
      rw [add_ofNat_add, add_ofNat_add]; rw [Nat.add_assoc]
    rw [e]; exact hr _ (Or.inr (Or.inr (Or.inl ⟨j + i, hi, rfl⟩)))
  have hK : ∀ i, i < 8 → m'.read8 (0x1011000#64 + 0x218#64 + BitVec.ofNat 64 i) =
      m.read8 (0x1011000#64 + 0x218#64 + BitVec.ofNat 64 i) :=
    fun i hi => hr _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
  have hK2 : ∀ i, i < 8 → m'.read8 ((M &&& 0xfffffffffffff000#64) + 0#64 + BitVec.ofNat 64 i) =
      m.read8 ((M &&& 0xfffffffffffff000#64) + 0#64 + BitVec.ofNat 64 i) := by
    intro i hi; rw [BitVec.add_zero]
    exact hr _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))))
  have e10 : M + 0x10#64 = M + BitVec.ofNat 64 (0x10 + 0) := rfl
  have e18 : M + 0x18#64 = M + BitVec.ofNat 64 (0x10 + 8) := rfl
  have e1c : M + 0x1c#64 = M + BitVec.ofNat 64 (0x10 + 12) := rfl
  have e20 : M + 0x20#64 = M + BitVec.ofNat 64 (0x10 + 16) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 0 (by decide) _ (by rw [a_fc]; simp)]; exact h.r4
  · rw [hP 1 (by decide) _ (a_fd P)]; exact h.r3
  · rw [rd16_congr (fun i hi => hP (2 + i) (by omega) _ (by rw [a_fe, add_ofNat_add]))]; exact h.r2
  · rw [rd64_congr hG]; exact h.rG
  · rw [e10, rd64_congr (fun i hi => hM 0 i (by omega))]; rw [← e10]; exact h.rM16
  · rw [e20, rd8_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF8
  · rw [e18, rd32_congr (fun i hi => hM 8 i (by omega))]; rw [← e18]; exact h.rAV
  · rw [e1c, rd32_congr (fun i hi => hM 12 i (by omega))]; rw [← e1c]; exact h.rFM
  · rw [rd64_congr hK]; exact h.rK1
  · rw [rd64_congr hK2]; exact h.rK2
  · rw [e20, rd16_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF16
  · rw [e20, rd64_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF
  all_goals rw [cr]
  · exact h.c4
  · exact h.c3
  · exact h.c2
  · exact h.cG
  · exact h.cM16
  · exact h.cF8
  · exact h.cAV
  · exact h.cFM
  · exact h.cK1
  · exact h.cK2
  · exact h.cF16
  · exact h.cF

/-! ## The leaf's reads are the allocator's or the image's -/

theorem ga_eq {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {idx : Nat} (hidx : idx < g.slots.length) {aid req off : Nat}
    (hs : g.slots[idx] = .userAlloc aid req off) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * off) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * (zW g idx off).toNat)) = g.groupAddr := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _⟩ := hwf
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
    rw [hq, Nat.mul_left_comm]; simp
  have hWn : (zW g idx off).toNat = idx * (g.stride / 16) + off := by
    unfold zW; simp
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      omega
    · have : idx = 0 := by omega
      subst this; simp; have := hsl.2.2.1; omega
  rw [hWn]
  apply BitVec.eq_of_toNat_eq
  have hb := F.bound
  have hf := F.fp
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
  rw [BitVec.toNat_add, BitVec.toNat_sub, hP]
  simp only [BitVec.toNat_ofNat]
  generalize idx * (g.stride / 16) = t at *
  omega

theorem rs_pub {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) :
    ∀ a, RS (g.slotAddr idx + BitVec.ofNat 64 (16 * off))
      (BitVec.ofNat 64 (16 * (zW g idx off).toNat)) g.metaAddr a →
      (¬ InLive L a ∧ ¬ env.others a) ∨ InImage a := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, ⟨ma, hmaM, k, hk, hM⟩, _⟩ := hwf
  have hmaI := si_ma hsi ma hmaM
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hga := ga_eq hsi hg hidx hs
  have hoth : ∀ a, InMRegion st rs a → ¬ env.others a := fun a h => (hsep.1 a h).2.2.1
  -- a byte of the group's footprint outside every slot interior
  have hfp : ∀ y, y < fpLen g → NIX g y → ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧
      ¬ env.others (g.groupAddr + BitVec.ofNat 64 y) := by
    intro y hy hn
    have := frame_noLive hsi hsep habs hg hy hn
    exact ⟨this.1, hoth _ (Or.inl this.2)⟩
  have hma : ∀ j, j < 40 → InMetaArea st (g.metaAddr + BitVec.ofNat 64 j) := by
    intro j hj
    refine ⟨ma, hmaM, ?_⟩
    unfold PURE_USER_VA_LIMIT META_AREA_NSLOTS at hmaI
    unfold InRange
    rw [hM, add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have hmeta : ∀ j, j < 40 → ¬ InLive L (g.metaAddr + BitVec.ofNat 64 j) ∧
      ¬ env.others (g.metaAddr + BitVec.ofNat 64 j) := fun j hj =>
    ⟨meta_noLive hsi hsep habs (hma j hj), hoth _ (Or.inr (Or.inl (hma j hj)))⟩
  intro a ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · -- the slot header
    left
    have e : g.slotAddr idx + BitVec.ofNat 64 (16 * off) - 4#64 + BitVec.ofNat 64 i =
        g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off - 4 + i) := by
      apply BitVec.eq_of_toNat_eq
      have := F.bound; have := F.fp
      have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      rw [toNat_add_ofNat g.groupAddr _ (by omega), BitVec.toNat_add, BitVec.toNat_sub, hP]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [e]
    refine hfp _ ?_ ?_
    · have := F.fp; have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      omega
    · intro k' hk' o r hsk hin
      have hb := F.slot k' hk' o r hsk
      rcases Nat.lt_trichotomy k' idx with hlt | heq | hgt
      · have := mul_succ_le (S := g.stride) hlt; omega
      · subst heq
        rw [hs] at hsk
        simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hsk
        omega
      · have := mul_succ_le (S := g.stride) hgt; omega
  · -- the group's `meta` pointer
    left
    rw [hga]
    exact hfp i (by have := F.fp; omega) (nix_lt12 (by omega))
  · -- the `meta`
    left
    rw [add_ofNat_add]
    exact hmeta (0x10 + i) (by omega)
  · -- the context's secret
    right
    unfold InImage InRange
    simp [BitVec.toNat_add]; omega
  · -- the `meta_area` check word
    left
    have hMb : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_page, hM, toNat_add_ofNat _ _ (by unfold PURE_USER_VA_LIMIT at hmaI; unfold META_AREA_NSLOTS at hmaI; omega)]
      unfold META_AREA_NSLOTS at hmaI
      omega
    rw [hMb]
    have hin : InMetaArea st (ma.base + BitVec.ofNat 64 i) := by
      refine ⟨ma, hmaM, ?_⟩
      unfold PURE_USER_VA_LIMIT at hmaI
      unfold InRange
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    exact ⟨meta_noLive hsi hsep habs hin, hoth _ (Or.inr (Or.inl hin))⟩

end Q812C

end
end

section
section
/-!
# q812 `__libc_realloc`: flag and instruction lemmas

Condition flags of `subs`/`cmp` (`AddWithCarry` with the second operand inverted and carry in
set) in terms of the operands' natural values, and closed forms of `execInstPure` for some of
the register-only instructions of `__libc_realloc` (0x100cd24–0x100d114). Building blocks for the
lockstep proof of `minv_reallocOk_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Re

theorem awc64_c (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth]
  omega

theorem awc64_res (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem awc64_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have h := awc64_res x y
  simp only [AddWithCarry64, if_true] at h ⊢
  rw [h]
  by_cases e : x = y
  · subst e; simp
  · simp only [decide_eq_false e]
    rw [beq_eq_false_iff_ne]
    intro h0
    apply e
    have := congrArg BitVec.toNat h0
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    omega


theorem toNat_eq_iff {w : Nat} (x y : BitVec w) : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩

/-- `cmp x, y; b.hi`: taken iff `y < x`. -/
theorem c_hi64 (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have hc := awc64_c x y; have hz := awc64_z x y
  simp only [ConditionHolds, hc, hz, toNat_eq_iff]
  by_cases h : y.toNat < x.toNat
  · simp [h, Nat.le_of_lt h, Nat.ne_of_gt h]
  · simp [h]; omega

end Q812Re

end
end

section
section
/-! Sorried local copies of the q812 nested statements until published. -/

open ChachaPolyCt


end
end

section
section
/-!
# q812 `realloc`: stepping tools

One instruction of `__libc_realloc` (`0x100cd24`–`0x100d114`), the same in both runs, inside a
`realloc` call entered at `s`. `RV E u X v dom ps`: the state `u` reached from the base state `E`
by register-only steps: at `X`, the registers of `dom` (all `≤ x26`) holding `v`, the other
registers, memory and the rest as at `E`, and the flags `ps` (when known). Unlike `Q812C.RV`, the
callee-saved registers `x19`–`x26` may be written (realloc saved them).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

/-! ## Low equivalence of two `RV` runs -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the prologue (`0x100cd20`–`0x100cd5c`)

`b __libc_realloc`, then `stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x21, x22; mov x21, x1;
cbz x0; stp x19, x20; mov x19, x0; mov x0, #0x7fffffffffffeffe; cmp x1, x0; b.hi; stp x23, x24;
ands x1, x19, #15; stp x25, x26; b.ne`, for a nonzero 16-byte aligned `x0` and `x1 ≤ 2^63 - 4098`.
The frame base is a variable `B` (`= Q812W2.Bp s`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

/-! ## The saved registers -/

/-! ## Instructions -/

/-! ## The prologue's states -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the frame, the entry facts, the state after the prologue

`RI env p s u ex fr`: the state `u` runs inside `realloc`'s frame (entered at `s`, base
`Q812W2.Bp s = s.sp - 0x50`): the ten saved registers (`x29 x30 x19`–`x26`) at the frame, `x27`,
`x28` kept, `x29` the frame base, memory changed only in the call's footprint (with the extra bytes
`ex`), permissions of `others` and of the live blocks (except `fr`) kept, the environment kept.
`EB`: `realloc`'s entry facts in one run (`HeapReallocOk`'s precondition, `RPre`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

/-! ## `HeapReallocOk`'s pre- and postcondition -/

/-! ## Facts about the environment (as in `Q812C`) -/

/-! ## Entry facts -/

/-! ## The block in the pure state -/

/-- The slot of a live block `e` in a pure state `st` represented in memory. -/
structure Slot (st : MallocngState) (e : BitVec 64 × Nat) (g : GroupDesc) (idx aid off : Nat) :
    Prop where
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hs : g.slots[idx]'hidx = .userAlloc aid e.2 off
  hp : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1

theorem slot_of {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State} {i : Nat}
    {e : BitVec 64 × Nat} (h : MInv_v2 env L R b n t s) (he : blockAt L i = some e) :
    ∃ st rs, StateInv st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
      ∃ g idx aid off, Slot st e g idx aid off := by
  obtain ⟨st, rs, hsi, -, -, hrep, hsep, habs, -⟩ := h
  have hmem : e ∈ L := List.mem_of_getElem? he
  obtain ⟨g, hg, idx, hidx, aid, req, off, hs, he'⟩ :=
    mem_userBlocks ((List.Perm.mem_iff habs).1 hmem)
  refine ⟨st, rs, hsi, hrep, hsep, habs, g, idx, aid, off, ⟨hg, hidx, ?_, ?_⟩⟩
  · rw [hs, he']
  · rw [he']

/-- A live block lies at or above `2^16 + 4` (its header is in a mapped group). -/
theorem blk_ge {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State} {i : Nat}
    {e : BitVec 64 × Nat} (h : MInv_v2 env L R b n t s) (he : blockAt L i = some e) :
    2 ^ 16 + 4 ≤ e.1.toNat ∧ e.1.toNat % 16 = 0 := by
  obtain ⟨st, rs, hsi, hrep, hsep, habs, g, idx, aid, off, S⟩ := slot_of h he
  have N := Q812C.azn_of hsi hrep S.hg S.hidx S.hs
  rw [S.hp] at N
  have hwf := si_wf hsi g S.hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx S.hidx
  rw [S.hs] at hsl
  have hoff : 16 * off + e.2 + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi S.hg S.hidx off (by omega)
  rw [S.hp] at hP
  have hidxl : idx ≤ g.lastIdx := by have := F.len; have := S.hidx; omega
  have hy : (16 + idx * g.stride + 16 * off - 4) < fpLen g := by
    have := F.fp; have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    omega
  have hn : NIX g (16 + idx * g.stride + 16 * off - 4) := by
    intro k' hk' o r hsk hin
    have hb := F.slot k' hk' o r hsk
    rcases Nat.lt_trichotomy k' idx with hlt | heq | hgt
    · have := mul_succ_le (S := g.stride) hlt; omega
    · subst heq
      rw [S.hs] at hsk
      simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hsk
      omega
    · have := mul_succ_le (S := g.stride) hgt; omega
  have ht := (frame_noLive hsi hsep habs S.hg hy hn).2
  have h16 := (hsep.1 _ (Or.inl ht)).1
  have hb := F.bound
  rw [toNat_add_ofNat _ _ (by have := F.fp; omega)] at h16
  refine ⟨by omega, ?_⟩
  have := N.hP
  have e15 := congrArg BitVec.toNat this
  rw [BitVec.toNat_and] at e15
  simp only [BitVec.toNat_ofNat] at e15
  rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] at e15
  simpa using e15

/-! ## The frame -/

/-! ## After the prologue -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: leaving the frame

`RF env p s E e ptr`: a base state `E` inside `realloc`'s frame with `HeapReallocOk`'s conclusion
about the returned block `ptr` (the old block `e` released). `ld2`: `ldp x23, x24, [sp, #0x30];
ldp x25, x26, [sp, #0x40]`. `exitTail`: `mov x0, x20; ldp x19, x20; ldp x21, x22;
ldp x29, x30, [sp], #0x50; ret` at `0x100cfb8`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: nested calls inside the frame, and the `__libc_malloc_impl` call

`RI.after`: the frame facts survive a call that returns by AAPCS64 and writes only its footprint
(below the frame). `callImpl`: `bl __libc_malloc_impl` at `0x100cf88` with `x0 = req`, by
`ChachaPolyCt.minv_mallocImplZOk_nested`; at the return `0x100cf8c` the new block is fresh and
`MInv_v2` holds with it appended.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the `memcpy` call at `0x100cfa4`

`callCpy`: `bl memcpy` with `x0 = ptr` (the new block), `x1 = e.1` (the old block),
`x2 = min e.2 req`, by `ChachaPolyCt.memOk`. At the return `0x100cfa8` the first `min e.2 req`
bytes of the new block are those of the old block at `realloc`'s entry, the frame facts and
`MInv_v2` (with the new block appended) hold.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

/-! ## `memcpy`'s parameter -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the `free` call at `0x100cfac` and the way out

`callFree`: `bl __libc_free` with `x0 = e.1` (the old block, at its index in `L ++ [new]`), by
`ChachaPolyCt.minv_libcFreeOk_nested`; at the return `0x100cfb0` the state is an `RF` base:
`HeapReallocOk`'s conclusion for the new block. `ld2Exit`: `ldp x23, x24; ldp x25, x26` and the
tail (`exitTail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the move path from `0x100cf84`

`ld2Exit`: `ldp x23, x24, [sp, #0x30]; ldp x25, x26, [sp, #0x40]` at `0x100cfb0` and the tail.
`movePath`: from `0x100cf84` (`x19 = e.1`, `x21 = req`, `x23 = e.1 + e.2`) through
`__libc_malloc_impl`, `memcpy` and `__libc_free` to `realloc`'s return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the inlined `get_meta` (`0x100cd60`–`0x100ce40`)

From the end of the prologue (`x19 = p`, `x21 = n`) through the in-band header, the group
`meta`, its `mem` back pointer, the `last_idx`, `avail_mask`/`freed_mask` checks, the
`meta_area` check word and the size-class checks, reading what `Q812C.AZ` describes (the same
reads as `__malloc_allzerop`). The run ends at `0x100ce40` with the decoded view `vC`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR AZ fsub64 fsub32 flog)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The group base `p - 16 - 16 * offset`. -/
def gBase (P : BitVec 64) (W : BitVec 16) : BitVec 64 :=
  P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))

theorem and_fc0 (F16 : BitVec 16) (h : F16.toNat / 64 % 64 = 63) :
    BitVec.setWidth 64 F16 &&& 4032#64 = 4032#64 := by
  apply BitVec.eq_of_toNat_eq
  have := F16.isLt
  simp [BitVec.toNat_and]
  rw [Q812C.and4032, Nat.mod_eq_of_lt (show F16.toNat < 18446744073709551616 by omega), h]

/-- The slot stride: `maplen * 4096 - 16` for a mapped single-slot group, else the class size. -/
def strN (F : BitVec 64) (F8 : BitVec 8) (U : BitVec 16) : Nat :=
  if F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0 then F.toNat / 4096 * 4096 - 16 else U.toNat * 16

/-- The slot's start `base + idx * stride` (`base = group + 16`). -/
def sAddr (P : BitVec 64) (W : BitVec 16) (hb : BitVec 8) (F : BitVec 64) (F8 : BitVec 8)
    (U : BitVec 16) : BitVec 64 :=
  gBase P W + 16#64 + BitVec.ofNat 64 (hb.toNat % 32) * BitVec.ofNat 64 (strN F F8 U)

/-- The slot's end, `start + stride - 4`. -/
def eAddr (P : BitVec 64) (W : BitVec 16) (hb : BitVec 8) (F : BitVec 64) (F8 : BitVec 8)
    (U : BitVec 16) : BitVec 64 :=
  sAddr P W hb F F8 U + BitVec.ofNat 64 (strN F F8 U - 4)

/-- The reserved count: from the header (`hb >> 5 ≤ 4`) or the 32-bit word at `end - 4`. -/
def resN (hb : BitVec 8) (Rw : BitVec 32) : Nat :=
  if hb.toNat ≤ 0x9f then hb.toNat / 32 else Rw.toNat

theorem awc_m4 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551611#64 true).fst = x - 4#64 := by
  unfold AddWithCarry64; simp; bv_omega

theorem ls_hi (p : PState) : ConditionHolds .LS p = !ConditionHolds .HI p := rfl

/-! ## The whole decode, and the dispatch at `0x100ceec` -/

/-- What the decode reads, as `mallocng` lays it out (both runs, same values). -/
structure DF (m : Memory) (P M F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8)
    (AV FM : BitVec 32) (U : BitVec 16) (Rw : BitVec 32) : Prop where
  az : AZ m P M F K hb W F16 F8 AV FM U
  tab : F16.toNat / 64 % 64 ≤ 47 ∨ ¬ (F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0) →
    m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
    m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true
  rw : 0x9f < hb.toNat →
    m.read32 (eAddr P W hb F F8 U + 0xfffffffffffffffc#64) = Rw ∧
    m.canRead (eAddr P W hb F F8 U + 0xfffffffffffffffc#64) 4 = true ∧
    m.read8 (eAddr P W hb F F8 U + 0xfffffffffffffffb#64) = 0#8 ∧
    m.canRead (eAddr P W hb F F8 U + 0xfffffffffffffffb#64) 1 = true
  z1 : m.read8 (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) = 0#8 ∧
    m.canRead (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) 1 = true
  z2 : m.read8 (eAddr P W hb F F8 U) = 0#8 ∧ m.canRead (eAddr P W hb F F8 U) 1 = true

/-- The arithmetic side conditions of the decode. -/
structure DN (P : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (AV FM : BitVec 32)
    (F : BitVec 64) (U : BitVec 16) (Rw : BitVec 32) : Prop where
  li : hb.toNat % 32 ≤ F8.toNat % 32
  av : AV.getLsbD (hb.toNat % 32) = false
  fm : FM.getLsbD (hb.toNat % 32) = false
  sc : F16.toNat / 64 % 64 ≤ 47 ∨ F16.toNat / 64 % 64 = 63
  cls : F16.toNat / 64 % 64 ≤ 47 →
    1 ≤ U.toNat ∧ U.toNat ≤ 8191 ∧ (hb.toNat % 32) * U.toNat ≤ W.toNat ∧
    W.toNat < (hb.toNat % 32) * U.toNat + U.toNat
  mp : F.toNat / 4096 ≠ 0 → W.toNat + 1 ≤ F.toNat / 4096 * 256
  str : 4 ≤ strN F F8 U
  r5 : 0x9f < hb.toNat → hb.toNat / 32 = 5 ∧ 4 < Rw.toNat
  res : resN hb Rw ≤ (eAddr P W hb F F8 U - P).toNat

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: assembly

`realloc_treach`: the lockstep run of `__libc_realloc` on a live block, from the prologue
(`Q812Re.prologue`) through `afterPrologue` (the `get_meta` decode, the size checks and the three
paths) to `realloc`'s return. The move path is `movePath` (proved); `afterPrologue` is the open
part.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# `realloc`'s in-place path (`inPlace'`, q812 brief B)

From `0x100cef4` with the decoded values: the inlined `size_to_class(n)` (`clsRun`), the class
comparison at `0x100cf7c`, then either the move path (`0x100cf84`, `MoveK`) or `set_size` at
`0x100cff0` (`ssRun`) and the return through `0x100d028` (`ld2ExitN`). The allocator facts the
in-place return needs (`IPF`: the bytes `set_size` writes, the fresh block, the rebuilt
`MInv_v2`) are isolated in `ipFacts`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 1000000
namespace Q812Re
open Q812C (upd rd_wr TR fsub64 fsub32)

/-! ## The size class of the request (brute force over the requests that fit in place) -/

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized


/-! ## `set_size` instruction semantics -/

/-! ## The representation facts across `set_size`'s stores -/



/-! ## The in-place path -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the decoded view of a live block (`decodeFacts'`)

From `MInv_v2` in both runs, the bytes the decode reads (the in-band header, the group `meta`, the
`meta_area` check word, the size-class table, the slot's reserved-space bytes and the byte at the
slot's end) as `mallocng` lays them out, with the same values in both runs.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

/-! ## Bytes at a slot's end -/

theorem bytesAt_head {m : Memory} {a : BitVec 64} {x : BitVec 8} {l : List (BitVec 8)}
    (h : BytesAt m a (x :: l)) : BytesAt m a [x] := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 := by omega
  subst this
  exact h 0 (by simp)

/-- Every slot status starts its 4-byte prefix with a zero byte. -/
theorem prefix0 {m : Memory} {g : GroupDesc} {sl : SlotStatus} {idx : Nat}
    (h : SlotRep m g sl idx) : BytesAt m (g.slotAddr idx - 4#64) [0#8] := by
  unfold SlotRep at h
  split at h
  · exact bytesAt_head h
  · exact h
  · have hp := h.1
    unfold SlotPrefixRep at hp
    split at hp
    · exact bytesAt_head hp
    · exact bytesAt_head hp.1
  · have hp := h.1
    unfold SlotPrefixRep at hp
    split at hp
    · exact bytesAt_head hp
    · exact bytesAt_head hp.1

theorem slotEnd_eq_next (g : GroupDesc) (idx : Nat) :
    g.slotAddr (idx + 1) - 4#64 = g.slotEndAddr idx := by
  unfold GroupDesc.slotAddr GroupDesc.slotEndAddr
  generalize (idx + 1) * g.stride = t
  bv_omega

/-- The byte at `pEnd` is zero when the slot has reserved space. -/
theorem suffix0 {m : Memory} {pEnd slotEnd : BitVec 64} {r : Nat} (h : SlotSuffixRep m pEnd slotEnd r)
    (hr : 0 < r) (he : slotEnd = pEnd + BitVec.ofNat 64 r) : BytesAt m pEnd [0#8] := by
  unfold SlotSuffixRep at h
  rw [if_neg (by omega)] at h
  split at h
  · exact h
  split at h
  · rename_i h5
    subst h5
    have e : slotEnd - 5#64 = pEnd := by rw [he]; bv_omega
    rw [e] at h
    exact bytesAt_head h
  · exact h.1

/-- The reserved-size word when the slot has at least 5 bytes of reserved space. -/
theorem suffix5 {m : Memory} {pEnd slotEnd : BitVec 64} {r : Nat} (h : SlotSuffixRep m pEnd slotEnd r)
    (hr : 5 ≤ r) : BytesAt m (slotEnd - 5#64) ([0#8] ++ leBytes32 (BitVec.ofNat 32 r)) := by
  unfold SlotSuffixRep at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  split at h
  · rename_i h5; subst h5; exact h
  · exact h.2

/-- The byte at the end of every slot of every group is zero (the next slot's prefix, the end
canary, or the parent slot's reserved space or end). -/
theorem z2_of {st : MallocngState} (hsi : StateInv st) {m : Memory}
    (hgr : ∀ g ∈ st.groups, GroupRep m g) :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth = n → ∀ idx, idx < g.slots.length →
      BytesAt m (g.slotEndAddr idx) [0#8] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro g hg hn idx hidx
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have R := hgr g hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsl, hcan, hcan0⟩ := R
  by_cases hnx : idx + 1 < g.slots.length
  · rw [← slotEnd_eq_next]
    exact prefix0 (hsl (idx + 1) hnx)
  have hl : idx = g.lastIdx := by have := F.len; omega
  subst hl
  have eE : g.slotEndAddr g.lastIdx = g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride) := rfl
  by_cases hm : 0 < g.mapPages
  · rw [eE]; exact (hcan hm).1
  have hm0 : g.mapPages = 0 := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := hwf
  have h13 := h13 hm0
  by_cases hlt : 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes
  · rw [eE]; exact hcan0 hm0 hlt
  have heq : 12 + (g.lastIdx + 1) * g.stride = g.nestedBytes := by omega
  obtain ⟨p, hpc⟩ := parent_of hsi hg hm0
  obtain ⟨hp, -, -, hdep, pidx, hpidx, off, hps, hb, haddr⟩ := hpc
  have hsr := (hgr p hp).2.2.2.2.2.2.2.2.2.2.1 pidx hpidx
  rw [hps] at hsr
  have hsuf := hsr.2
  have hpEnd : g.slotEndAddr g.lastIdx = p.slotAddr pidx + BitVec.ofNat 64 (16 * off + g.nestedBytes) := by
    rw [eE, heq, haddr, add_ofNat_add]
  rw [hpEnd]
  have hse : p.slotEndAddr pidx = p.slotAddr pidx + BitVec.ofNat 64 (16 * off + g.nestedBytes) +
      BitVec.ofNat 64 ((p.stride - 4) - (16 * off + g.nestedBytes)) := by
    unfold GroupDesc.slotEndAddr GroupDesc.slotAddr
    rw [add_ofNat_add, add_ofNat_add, Nat.succ_mul]
    congr 2
    omega
  by_cases hr : 0 < (p.stride - 4) - (16 * off + g.nestedBytes)
  · exact suffix0 hsuf hr hse
  · rw [show (p.stride - 4) - (16 * off + g.nestedBytes) = 0 by omega, BitVec.add_zero] at hse
    rw [← hse]
    exact ih p.nestingDepth (by omega) p hp rfl pidx hpidx

/-! ## Numbers of a slot -/

theorem a_m4 (x : BitVec 64) : x + 0xfffffffffffffffc#64 = x - 5#64 + BitVec.ofNat 64 1 := by
  bv_omega

theorem a_m5 (x : BitVec 64) : x + 0xfffffffffffffffb#64 = x - 5#64 := by bv_omega

theorem add_sub_left' (a x : BitVec 64) : a + x - a = x := by bv_omega

theorem hb_toNat (idx r : Nat) (h : idx < 32) :
    (ibHdrByte idx r).toNat = idx + 32 * ibHdrTag5 r := by
  have ht : ibHdrTag5 r ≤ 5 := by
    unfold ibHdrTag5; split
    · omega
    · split <;> omega
  unfold ibHdrByte
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem tag_le4 {r : Nat} (h : r ≤ 4) : ibHdrTag5 r = r := by
  unfold ibHdrTag5; by_cases h0 : r = 0 <;> simp [h0, h]

theorem tag_ge5 {r : Nat} (h : 5 ≤ r) : ibHdrTag5 r = 5 := by
  unfold ibHdrTag5; simp [show r ≠ 0 by omega, show ¬ r ≤ 4 by omega]

/-- What the decode needs from one run, with the facts that pin the witnesses. -/
structure DR (env : HeapEnv) (L : Live) (m : Memory) (P : BitVec 64) (req : Nat) (M F K : BitVec 64)
    (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (AV FM : BitVec 32) (U : BitVec 16)
    (Rw : BitVec 32) : Prop where
  df : DF m P M F K hb W F16 F8 AV FM U Rw
  dn : DN P hb W F16 F8 AV FM F U Rw
  hend : eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw) = P + BitVec.ofNat 64 req
  rwN : Rw.toNat = resN hb Rw
  uU : U = BitVec.ofNat 16 (sizeClassUnits (F16.toNat / 64 % 64))
  pub : ∀ a, Q812C.RS P (BitVec.ofNat 64 (16 * W.toNat)) M a →
    (¬ InLive L a ∧ ¬ env.others a) ∨ InImage a

/-! ## Both runs -/

theorem AZ.uniq_all {m : Memory} {P M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16}
    {F8 : BitVec 8} {AV FM : BitVec 32} {U : BitVec 16}
    {M' F' K' : BitVec 64} {hb' : BitVec 8} {W' F16' : BitVec 16}
    {F8' : BitVec 8} {AV' FM' : BitVec 32} {U' : BitVec 16}
    (h : Q812C.AZ m P M F K hb W F16 F8 AV FM U) (h' : Q812C.AZ m P M' F' K' hb' W' F16' F8' AV' FM' U') :
    M = M' ∧ F = F' ∧ K = K' ∧ hb = hb' ∧ W = W' ∧ F16 = F16' ∧ F8 = F8' ∧ AV = AV' ∧ FM = FM' := by
  have eW : W = W' := h.r2.symm.trans h'.r2
  subst eW
  have eM : M = M' := h.rG.symm.trans h'.rG
  subst eM
  exact ⟨rfl, h.rF.symm.trans h'.rF, h.rK1.symm.trans h'.rK1, h.r3.symm.trans h'.r3, rfl,
    h.rF16.symm.trans h'.rF16, h.rF8.symm.trans h'.rF8, h.rAV.symm.trans h'.rAV,
    h.rFM.symm.trans h'.rFM⟩

theorem resN_lt (hb : BitVec 8) (Rw : BitVec 32) : resN hb Rw < 2 ^ 32 := by
  unfold resN; split
  · have := hb.isLt; omega
  · exact Rw.isLt

theorem sub_inj (x u v : BitVec 64) (h : x - u = x - v) : u = v := by bv_omega

end Q812Re

end
end

section
section
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-- `a` is a byte of slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` of `g`. -/
def InReg (g : GroupDesc) (idx : Nat) (a : BitVec 64) : Prop :=
  ∃ y, 12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    a = g.groupAddr + BitVec.ofNat 64 y

/-- A `userAlloc` slot of a group of a well-formed, separated state. -/
structure GX (env : HeapEnv) (st : MallocngState) (rs : List (BitVec 64 × Nat)) (L : Live)
    (g : GroupDesc) (idx aid r0 off : Nat) : Prop where
  hsi : StateInv st
  hsep : MSep env st rs
  habs : MAbs st L
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hs : g.slots[idx] = .userAlloc aid r0 off

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem GX.F (X : GX env st rs L g idx aid r0 off) : GFacts g := gfacts (si_wf X.hsi g X.hg)

theorem GX.hor (X : GX env st rs L g idx aid r0 off) : 16 * off + r0 + 4 ≤ g.stride :=
  X.F.slot idx X.hidx off r0 (by rw [X.hs]; rfl)

theorem GX.reg_lt (X : GX env st rs L g idx aid r0 off) :
    12 + idx * g.stride + g.stride ≤ fpLen g := by
  have F := X.F
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp
  omega

theorem GX.toNat (X : GX env st rs L g idx aid r0 off) {y : Nat} (hy : y < fpLen g) :
    (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
  toNat_add_ofNat _ _ (by have := X.F.bound; omega)

theorem GX.inj (X : GX env st rs L g idx aid r0 off) {y y' : Nat} (hy : y < fpLen g)
    (hy' : y' < fpLen g) (h : g.groupAddr + BitVec.ofNat 64 y = g.groupAddr + BitVec.ofNat 64 y') :
    y = y' := by
  have := congrArg BitVec.toNat h
  rw [X.toNat hy, X.toNat hy'] at this
  omega

theorem GX.pTo (X : GX env st rs L g idx aid r0 off) :
    (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
      g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) :=
  slotAddr_toNat X.hsi X.hg X.hidx off (by have := X.hor; omega)

theorem GX.fp (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    InFp g a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  unfold InFp InRange; rw [X.toNat (by omega)]; omega

theorem GX.top (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    InTopGroup st a :=
  fp_top X.hsi _ g X.hg (Nat.lt_succ_self _) (X.fp ha)

theorem GX.sep (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ env.others a ∧ ¬ InImage a := by
  have := X.hsep.1 a (Or.inl (X.top ha))
  exact ⟨this.2.2.1, this.2.2.2⟩

theorem GX.noMeta (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ InMetaArea st a := by
  intro hm
  have h3 := X.hsep.2.2.1 a (X.top ha)
  rcases X.hsep.2.2.2.2.2.1 a hm with h | h
  · exact h3.1 h
  · exact h3.2 h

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

theorem GX.rw (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) {a : BitVec 64}
    (ha : InReg g idx a) : IsRw s.mem a :=
  rw_top hrep (X.top ha)

/-- A byte of the slot's region is in the slot's live block or in no live block. -/
theorem GX.live (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    InRange (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) r0 a ∨ ¬ InLive L a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have F := X.F
  have hP := X.pTo
  have hl := X.reg_lt
  have t1 := X.toNat (y := y) (by omega)
  by_cases hin : 16 + idx * g.stride + 16 * off ≤ y ∧ y < 16 + idx * g.stride + 16 * off + r0
  · left; unfold InRange; rw [hP, t1]; omega
  · right
    have hsr : SR g idx (g.slots[idx]'X.hidx) y := ⟨h1, h2, fun o r hsl => by
      rw [X.hs] at hsl
      simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hsl
      obtain ⟨rfl, rfl⟩ := hsl; exact hin⟩
    obtain ⟨hy, hn⟩ := SR_nix F X.hidx hsr
    exact (frame_noLive X.hsi X.hsep X.habs X.hg hy hn).1

/-- A byte of the slot's region is no bookkeeping byte (`NIX`) of another group. -/
theorem GX.other (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a)
    {g2 : GroupDesc} (hg2 : g2 ∈ st.groups) (hne : g2 ≠ g) {y2 : Nat} (hy2 : y2 < fpLen g2)
    (hn : NIX g2 y2) : a ≠ g2.groupAddr + BitVec.ofNat 64 y2 := by
  intro he
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have F2 := gfacts (si_wf X.hsi g2 hg2)
  have hl := X.reg_lt
  have t1 := X.toNat (y := y) (by omega)
  have t2 : (g2.groupAddr + BitVec.ofNat 64 y2).toNat = g2.groupAddr.toNat + y2 :=
    toNat_add_ofNat _ _ (by have := F2.bound; omega)
  rw [← he] at t2
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [t1]; omega
  have hfp2 : InFp g2 (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [t2]; omega
  rcases tri X.hsi X.hsep _ g g2 X.hg hg2 (Nat.lt_succ_self _) hfp hfp2 with e | e | e
  · exact hne e.symm
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp2
      · exact anc_fp X.hsi hcg hfp2
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom X.hsi hc
    have hin := (hiff _).1 hca
    unfold InSlotInt at hin; rw [t1] at hin
    by_cases hki : k = idx
    · subst hki; rw [X.hs] at hsk; cases hsk
    · exact slot_region_nat hbk h1 h2 hki ⟨by omega, by omega⟩
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp X.hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom X.hsi hc
    have hin := (hiff _).1 hca
    unfold InSlotInt at hin; rw [t2] at hin
    exact hn k hk o c.nestedBytes (by rw [hsk]; rfl) ⟨by omega, by omega⟩

/-- A byte of `g` outside the slot's region is not in it. -/
theorem GX.self (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a)
    {y2 : Nat} (hy2 : y2 < fpLen g)
    (hout : y2 < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y2) :
    a ≠ g.groupAddr + BitVec.ofNat 64 y2 := by
  intro he
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  have := X.inj (by omega) hy2 he
  omega

end

/-! ## `set_size`'s memory -/

theorem w32_rd (m : Memory) (a : BitVec 64) (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 k) = (leBytes32 v)[k]'(by simp [leBytes32]; omega) := by
  unfold Mem.write32
  simp only
  rcases k with _ | _ | _ | _ | k
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · omega

section
variable {P : BitVec 64} {A req : Nat}

end

theorem bsub (G : BitVec 64) {x d y : Nat} (h : x = y + d) :
    G + BitVec.ofNat 64 x - BitVec.ofNat 64 d = G + BitVec.ofNat 64 y := by
  subst h; rw [← add_ofNat_add, BitVec.add_sub_cancel]

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

end

/-! ## The new slot in memory -/

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem GX.hP3 (X : GX env st rs L g idx aid r0 off) :
    3 ≤ (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat := by
  rw [X.pTo]; omega


theorem metaIn {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < 40) : InMetaArea st (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  rw [hmeq, add_ofNat_add]
  exact inMeta_of hsi hma (by omega)

end

theorem ctx_rq {m : Memory} {st : MallocngState} {gid idx : Nat} {sl : SlotStatus}
    (h : CtxRep m st) : CtxRep m (rqS st gid idx sl) := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    fun sc hsc => by rw [activeHead_rq]; exact c12 sc hsc, c13, c14, c15, c16, c17, c18, c19, c20⟩

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

end

end Q812Rq

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the vacated slot in memory

`free` writes `p[-3] = 0xff`, `p[-2..-1] = 0` (`vMem`): the slot's header becomes a free slot's,
with `hdr` `(0xff, 0)` when `p` is the slot's start and the slot's own `(0xe0, off)` prefix otherwise
(`vHdr`). `MRep` of the vacated pure state `rqS st g.groupId idx (.free (some (vHdr off)))`, which
is `sV st g idx (vHdr off)`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

/-- The two header stores of `free`. -/
def vMem (m : Memory) (P : BitVec 64) : Memory :=
  (m.write8 (P - 3#64) 0xff#8).write16 (P - 2#64) 0#16

/-- The bytes they write. -/
def vW (P a : BitVec 64) : Prop := a = P - 3#64 ∨ a = P - 2#64 ∨ a = P - 1#64

/-- The free slot's header. -/
def vHdr (off : Nat) : BitVec 8 × BitVec 16 :=
  if off = 0 then (0xff#8, 0#16) else (0xe0#8, BitVec.ofNat 16 off)

theorem p20 (P : BitVec 64) : P - 2#64 + 0#64 = P - 2#64 := by bv_omega
theorem p21 (P : BitVec 64) : P - 2#64 + 1#64 = P - 1#64 := by bv_omega
theorem n32 (P : BitVec 64) : P - 3#64 ≠ P - 2#64 := by bv_omega
theorem n31 (P : BitVec 64) : P - 3#64 ≠ P - 1#64 := by bv_omega
theorem n21 (P : BitVec 64) : P - 2#64 ≠ P - 1#64 := by bv_omega

theorem vMem_eq (m : Memory) (P : BitVec 64) :
    vMem m P = ((m.write8 (P - 3#64) 0xff#8).write8 (P - 2#64) 0#8).write8 (P - 1#64) 0#8 := by
  unfold vMem Mem.write16; rw [p20, p21]; rfl

theorem vMem_wrote {m : Memory} {P : BitVec 64} (h3 : IsRw m (P - 3#64)) (h2 : IsRw m (P - 2#64))
    (h1 : IsRw m (P - 1#64)) : Q772.Wrote (vW P) m (vMem m P) := by
  rw [vMem_eq]
  have w1 := Q772.Wrote.w8 (A := vW P) 0xff#8 (Or.inl rfl) h3
  have w2 := Q772.Wrote.w8 (A := vW P) 0#8 (Or.inr (Or.inl rfl)) (w1.isRw h2)
  have w3 := Q772.Wrote.w8 (A := vW P) 0#8 (Or.inr (Or.inr rfl)) ((w1.trans w2).isRw h1)
  exact (w1.trans w2).trans w3

theorem vr3 (m : Memory) (P : BitVec 64) : (vMem m P).read8 (P - 3#64) = 0xff#8 := by
  rw [vMem_eq, Q772.read8_write8, if_neg (n31 P), Q772.read8_write8, if_neg (n32 P),
    Q772.read8_write8, if_pos rfl]

theorem vr2 (m : Memory) (P : BitVec 64) : (vMem m P).read8 (P - 2#64) = 0#8 := by
  rw [vMem_eq, Q772.read8_write8, if_neg (n21 P), Q772.read8_write8, if_pos rfl]

theorem vr1 (m : Memory) (P : BitVec 64) : (vMem m P).read8 (P - 1#64) = 0#8 := by
  rw [vMem_eq, Q772.read8_write8, if_pos rfl]

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

/-- The written bytes by offsets in the group. -/
theorem _root_.Q812Rq.GX.vw_y (X : GX env st rs L g idx aid r0 off) {a : BitVec 64}
    (h : vW (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) a) :
    ∃ y, (y = 13 + idx * g.stride + 16 * off ∨ y = 14 + idx * g.stride + 16 * off ∨
      y = 15 + idx * g.stride + 16 * off) ∧ a = g.groupAddr + BitVec.ofNat 64 y := by
  rw [sa_off] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨_, Or.inl rfl, bsub _ (by omega)⟩
  · exact ⟨_, Or.inr (Or.inl rfl), bsub _ (by omega)⟩
  · exact ⟨_, Or.inr (Or.inr rfl), bsub _ (by omega)⟩

theorem _root_.Q812Rq.GX.vw_reg (X : GX env st rs L g idx aid r0 off) {a : BitVec 64}
    (h : vW (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) a) : InReg g idx a := by
  obtain ⟨y, hy, rfl⟩ := X.vw_y h
  have := X.hor
  exact ⟨y, by omega, by omega, rfl⟩

theorem _root_.Q812Rq.GX.vRw (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) {a : BitVec 64}
    (h : vW (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) a) : IsRw s.mem a :=
  X.rw hrep (X.vw_reg h)

theorem _root_.Q812Rq.GX.vWrote (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) :
    Q772.Wrote (vW (g.slotAddr idx + BitVec.ofNat 64 (16 * off))) s.mem
      (vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off))) :=
  vMem_wrote (X.vRw hrep (Or.inl rfl)) (X.vRw hrep (Or.inr (Or.inl rfl)))
    (X.vRw hrep (Or.inr (Or.inr rfl)))

theorem _root_.Q812Rq.GX.vpv (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) :
    PV s.mem (vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off))) :=
  fun a => ⟨(X.vWrote hrep).perm a, (X.vWrote hrep).vm a⟩

theorem _root_.Q812Rq.GX.vU (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) {a : BitVec 64}
    (ha : ¬ InReg g idx a) :
    (vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off))).read8 a = s.mem.read8 a :=
  (X.vWrote hrep).rd a (fun h => ha (X.vw_reg h))

theorem _root_.Q812Rq.GX.vUy (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) {y : Nat}
    (hy : y < fpLen g) (hne : y < 13 + idx * g.stride + 16 * off ∨ 15 + idx * g.stride + 16 * off < y) :
    (vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off))).read8 (g.groupAddr + BitVec.ofNat 64 y) =
      s.mem.read8 (g.groupAddr + BitVec.ofNat 64 y) := by
  refine (X.vWrote hrep).rd _ (fun h => ?_)
  obtain ⟨y', hw', he⟩ := X.vw_y h
  have := X.reg_lt
  have := X.hor
  have := X.inj (y := y') (y' := y) (by omega) hy he.symm
  omega

theorem sub4_add (S : BitVec 64) (i : Nat) (hi : i < 4) (hi0 : 0 < i) :
    S - 4#64 + BitVec.ofNat 64 i = S - BitVec.ofNat 64 (4 - i) := by
  rcases i with _ | _ | _ | _ | i
  · omega
  · show S - 4#64 + 1#64 = S - 3#64; bv_omega
  · show S - 4#64 + 2#64 = S - 2#64; bv_omega
  · show S - 4#64 + 3#64 = S - 1#64; bv_omega
  · omega

/-- The vacated slot in memory. -/
theorem _root_.Q812Rq.GX.slotV (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) :
    SlotRep (vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off))) g
      (.free (some (vHdr off))) idx := by
  have hold := (hrep.2.2.2.1 g X.hg).2.2.2.2.2.2.2.2.2.2.1 idx X.hidx
  rw [X.hs] at hold
  have W := X.vWrote hrep
  have hp := X.vpv hrep
  have hor := X.hor
  have hS := X.F.stride
  have hl := X.reg_lt
  by_cases h0 : off = 0
  · subst h0
    have hh := Q812C.hdr_at hold
    have e0 : g.slotAddr idx + BitVec.ofNat 64 (16 * 0) = g.slotAddr idx := by simp
    rw [e0] at hh W ⊢
    have ev : vHdr 0 = (0xff#8, 0#16) := rfl
    rw [ev]
    dsimp only [SlotRep]
    intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil, len_leBytes16] at hi
    have hq := hh i (by simp only [List.length_cons, len_leBytes16]; omega)
    refine ⟨W.isRw hq.1, ?_⟩
    rcases i with _ | _ | _ | _ | i
    · rw [W.rd _ (fun hw => ?_), hq.2]
      · rfl
      · simp only [vW] at hw
        rcases hw with e | e | e <;> exact absurd e (by bv_omega)
    · rw [sub4_add _ 1 (by omega) (by omega), show (4 - 1 : Nat) = 3 from rfl]
      exact vr3 _ _
    · rw [sub4_add _ 2 (by omega) (by omega), show (4 - 2 : Nat) = 2 from rfl]
      exact vr2 _ _
    · rw [sub4_add _ 3 (by omega) (by omega), show (4 - 3 : Nat) = 1 from rfl]
      exact vr1 _ _
    · omega
  · have ev : vHdr off = (0xe0#8, BitVec.ofNat 16 off) := by unfold vHdr; rw [if_neg h0]
    rw [ev]
    dsimp only [SlotRep] at hold ⊢
    have hp1 := hold.1
    unfold SlotPrefixRep at hp1
    rw [if_neg h0] at hp1
    have h1 := hp1.1
    rw [sa_sub4] at h1 ⊢
    exact bytesAt_off hp _ (Q := fun y => y < fpLen g ∧
        (y < 13 + idx * g.stride + 16 * off ∨ 15 + idx * g.stride + 16 * off < y))
      (fun y hy => X.vUy hrep hy.1 hy.2) _
      (fun i hi => by
        simp only [List.length_append, List.length_cons, List.length_nil, len_leBytes16] at hi
        exact ⟨by omega, Or.inl (by omega)⟩) h1

/-- The group of the vacated slot. -/
theorem _root_.Q812Rq.GX.grpV (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) :
    GroupRep (vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)))
      (rqG g.groupId idx (.free (some (vHdr off))) g) := by
  have hp := X.vpv hrep
  have F := X.F
  have hS := F.stride
  have hl := X.reg_lt
  have hfp := F.fp
  have hlen := F.len
  have hidx := X.hidx
  have hold := hrep.2.2.2.1 g X.hg
  have e : rqG g.groupId idx (.free (some (vHdr off))) g =
      { g with slots := g.slots.set idx (.free (some (vHdr off))) } := by simp [rqG]
  rw [e]
  have hb' : ∀ y, (y < fpLen g ∧ (y < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y)) →
      (vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off))).read8 (g.groupAddr + BitVec.ofNat 64 y) =
      s.mem.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => X.vU hrep (fun hr => X.self hr hy.1 hy.2 rfl)
  have hm : ∀ y, y < 40 →
      (vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off))).read8 (g.metaAddr + BitVec.ofNat 64 y) =
      s.mem.read8 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun y hy => X.vU hrep (fun hr => X.noMeta hr (metaIn X.hsi X.hg hy))
  have hend : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride :=
    mul_succ_le (show idx < g.lastIdx + 1 by omega)
  have hst : ({ g with slots := g.slots.set idx (.free (some (vHdr off))) } : GroupDesc).stride =
      g.stride := rfl
  dsimp only [GroupRep] at hold ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hold
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by rw [len_leBytes64] at hi; exact ⟨by omega, Or.inl (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb' 8 ⟨by omega, Or.inl (by omega)⟩]; exact h9
  · intro j hj
    have hj' : j < g.slots.length := by simpa using hj
    rw [List.getElem_set]
    split
    · rename_i hij
      subst hij
      exact X.slotV hrep
    · rename_i hij
      refine slotRep_tr hp F hj' (fun y hy => hb' y ⟨(SR_nix F hj' hy).1, ?_⟩) (h11 j hj')
      obtain ⟨y1, y2, -⟩ := hy
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have := mul_succ_le (S := g.stride) h; omega
      · have := mul_succ_le (S := g.stride) h; omega
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero, hst]
    exact ⟨by have := F.top hpos; omega, Or.inr (by omega)⟩
  · intro h0 hlt
    have hlt' := hlt
    rw [hst] at hlt'
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero, hst]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, Or.inr (by omega)⟩

/-- `MRep` of the vacated state. -/
theorem _root_.Q812Rq.GX.mrepV (X : GX env st rs L g idx aid r0 off) {s s' : State} (hrep : MRep s st)
    (hm : s'.mem = vMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)))
    (hbrk : s'.os.brk = s.os.brk) (hbs : s'.os.brkStart = s.os.brkStart) :
    MRep s' (rqS st g.groupId idx (.free (some (vHdr off)))) := by
  have hp := X.vpv hrep
  have hrep0 := hrep
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep0
  rw [← hm] at hp
  have hstat : ∀ a, HeapStatic a → s'.mem.read8 a = s.mem.read8 a :=
    fun a ha => by rw [hm]; exact X.vU hrep (fun hr => (X.sep hr).2 (heapStatic_image ha))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a :=
    fun a ha => by rw [hm]; exact X.vU hrep (fun hr => X.noMeta hr ha)
  refine ⟨ctx_rq (ctxRep_tr hp hstat hctx), fun ma hma => metaAreaRep_tr hp X.hsi hmeta hma (hmas ma hma),
    fun i hi => freeMetaRep_tr hp X.hsi hmeta (List.getElem_mem hi) (hfree i hi), fun y hy => ?_,
    fun i hi => by rw [(hp _).1]; exact hav i hi, by rw [hbrk]; exact hb1, by rw [hbs]; exact hb2⟩
  obtain ⟨x, hx, rfl⟩ := mem_rq hy
  rw [hm]
  by_cases hxg : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids X.hsi) hx X.hg hxg
    subst this
    exact X.grpV hrep
  · rw [rqG_ne hxg]
    have hne : x ≠ g := fun h => hxg (h ▸ rfl)
    have hp' := X.vpv hrep
    exact groupRep_tr hp' (gfacts (si_wf X.hsi x hx))
      (fun y hy hn => X.vU hrep (fun hr => X.other hr hx hne hy hn rfl))
      (fun y hy => X.vU hrep (fun hr => X.noMeta hr (metaIn X.hsi hx hy))) (hgroups x hx)

end

/-- The vacated state as `rqS`. -/
theorem sV_eq {st : MallocngState} {g : GroupDesc} (hsi : StateInv st) (hg : g ∈ st.groups)
    (idx : Nat) (h : BitVec 8 × BitVec 16) :
    sV st g idx h = rqS st g.groupId idx (.free (some h)) := by
  show ({ st with nextAllocId := st.nextAllocId, groups := _ } : MallocngState) = _
  unfold rqS
  congr 1
  refine List.map_congr_left (fun x hx => ?_)
  by_cases e : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids hsi) hx hg e
    subst this
    rw [uG_eq rfl]
    simp [gU, rqG]
  · rw [uG_ne e, rqG_ne e]

end Q812CF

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

theorem to_v2 {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State}
    (h : MInv_v3 env L R b n t s) : MInv_v2 env L R b n t s := by
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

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

/-- `MExtra3` depends on memory only through permissions and `isAnon`. -/
theorem mextra3_mem {env : HeapEnv} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a) (ha : ∀ a, s'.mem.isAnon a = s.mem.isAnon a) :
    MExtra3 env s' st rs := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨fun g hg hm i hi => ?_, fun a h => ?_, x3, fun a h => ?_, x5⟩
  · rw [ha]; exact x1 g hg hm i hi
  · rw [hp]; exact x2 a h
  · rw [hp]; exact x4 a h

/-- `MExtra3` under a memory change keeping permissions and VM metadata. -/
theorem mextra3_pv {env : HeapEnv} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    MExtra3 env s' st rs :=
  mextra3_mem hx (fun a => (hpv a).1) (fun a => isAnon_congr (hpv a).2)

/-! ## `MExtra3` under pure-state changes -/

/-- The part of a group `MExtra3` sees: its mapping. -/
def gkey (g : GroupDesc) : BitVec 64 × Nat := (g.groupAddr, g.mapPages)

/-- `MExtra3` for a new pure state whose groups have the same mappings (in the same order) and whose
`meta` bookkeeping and break area are unchanged; e.g. only a slot's request changed. -/
theorem mextra3_pure {env : HeapEnv} {s : State} {st st' : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hg : st'.groups.map gkey = st.groups.map gkey)
    (hma : st'.metaAreas.length = st.metaAreas.length)
    (hfr : st'.freeMetaRing.length = st.freeMetaRing.length)
    (hac : st'.availMetaCount = st.availMetaCount)
    (haa : st'.availMetaAreas = st.availMetaAreas)
    (hab : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (hbs : st'.brkStart = st.brkStart) (hbc : st'.brkCur = st.brkCur) :
    MExtra3 env s st' rs := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨fun g hg' hm i hi => ?_, x2, ?_, fun a h => x4 a ?_, ?_⟩
  · have hk : gkey g ∈ st.groups.map gkey := by rw [← hg]; exact List.mem_map_of_mem hg'
    obtain ⟨g0, hg0, he⟩ := List.mem_map.1 hk
    simp only [gkey, Prod.mk.injEq] at he
    rw [← he.1]
    rw [← he.2] at hm hi
    exact x1 g0 hg0 hm i hi
  · unfold AvailInReserve at x3 ⊢
    rw [haa, hab]; exact x3
  · unfold InBrkArea at h ⊢
    rw [hbs, hbc] at h; exact h
  · unfold MetaAccounted at x5 ⊢
    have hl : st'.groups.length = st.groups.length := by
      rw [← List.length_map (f := gkey), hg, List.length_map]
    rw [hma, hl, hfr, hac]; exact x5

end Q812X3

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the user blocks after the free, and `MInv_v3` for a replaced group

* `mabs_free`: with slot `idx` freed, the user blocks are `L.eraseIdx i` (up to order);
* `MV`: `MInv_v3`'s body for given witnesses; `mv_sU`: it carries over to the replaced pure state
  `sU st g idx ns fm N` (`UH`, the group not becoming empty) and a memory with the same permissions
  and VM metadata and the image's bytes, with `MRep` and `MAbs` given and budgets that only grow.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

theorem filterMap_set_split0 {α β : Type} (φ : α → Option β) {u : β} {y : α} :
    ∀ (M : List α) (i : Nat) (hi : i < M.length), φ (M[i]) = some u → φ y = none →
      ∃ A B, M.filterMap φ = A ++ u :: B ∧ (M.set i y).filterMap φ = A ++ B
  | [], _, hi, _, _ => by simp at hi
  | x :: l, 0, hi, h, hy => by
    simp only [List.getElem_cons_zero] at h
    exact ⟨[], l.filterMap φ, by simp [h], by simp [hy]⟩
  | x :: l, i + 1, hi, h, hy => by
    simp only [List.getElem_cons_succ] at h
    obtain ⟨A, B, h1, h2⟩ := filterMap_set_split0 φ l i (by simp at hi; omega) h hy
    cases hx : φ x with
    | none => exact ⟨A, B, by simp [hx, h1], by simp [hx, h2]⟩
    | some w => exact ⟨w :: A, B, by simp [hx, h1], by simp [hx, h2]⟩

theorem ub_split0 {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}
    (V : VS st g idx aid r0 off) (h : Option (BitVec 8 × BitVec 16)) :
    ∃ A B, userBlocks st = A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0) :: B ∧
      userBlocks (rqS st g.groupId idx (.free h)) = A ++ B := by
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem V.hg
  have hn := si_ids V.hsi
  rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
  have k1 : ∀ x ∈ G1, UB (rqG g.groupId idx (.free h) x) = UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId :=
      hn3 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self)
    rw [rqG_ne this]
  have k2 : ∀ x ∈ G2, UB (rqG g.groupId idx (.free h) x) = UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId := fun e => hn2 (e ▸ List.mem_map_of_mem hx)
    rw [rqG_ne this]
  have hz : idx < (g.slots.zipIdx).length := by simp [V.hidx]
  have hzi : (g.slots.zipIdx)[idx] = (g.slots[idx]'V.hidx, idx) := by
    simp [List.getElem_zipIdx]
  obtain ⟨A, B, h1, h2⟩ := filterMap_set_split0
    (fun x : SlotStatus × Nat =>
      match x.1 with
      | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
      | _ => none) (y := (.free h, idx)) (g.slots.zipIdx) idx hz
    (by rw [hzi, V.hs]) rfl
  have hg' : UB (rqG g.groupId idx (.free h) g) =
      ((g.slots.zipIdx).set idx (.free h, idx)).filterMap
        (fun x : SlotStatus × Nat =>
          match x.1 with
          | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
          | _ => none) := by
    rw [← show (g.slots.set idx (.free h)).zipIdx =
        (g.slots.zipIdx).set idx (.free h, idx) by rw [zipIdx_set]; simp]
    unfold UB; simp only [rqG, if_true]; rfl
  have h1' : UB g = A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0) :: B := h1
  have h2' : UB (rqG g.groupId idx (.free h) g) = A ++ B := hg'.trans h2
  refine ⟨G1.flatMap UB ++ A, B ++ G2.flatMap UB, ?_, ?_⟩
  · rw [ub_eq, hG, List.flatMap_append, List.flatMap_cons, h1']; simp
  · rw [ub_eq]
    show List.flatMap UB (st.groups.map _) = _
    rw [hG, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
      flatMap_map_congr _ _ _ k1, flatMap_map_congr _ _ _ k2, h2']
    simp

theorem perm_erase {α : Type} {L A B : List α} {e : α} {i : Nat}
    (hL : L.Perm (A ++ e :: B)) (he : L[i]? = some e) : (L.eraseIdx i).Perm (A ++ B) := by
  obtain ⟨hi, hge⟩ := List.getElem?_eq_some_iff.1 he
  have hL' : L = L.take i ++ e :: L.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i L]
    rw [List.drop_eq_getElem_cons hi, hge]
  rw [List.eraseIdx_eq_take_drop_succ]
  rw [hL'] at hL
  exact List.Perm.cons_inv (List.perm_middle.symm.trans (hL.trans List.perm_middle))

theorem flatMap_map_eq {α β : Type} (f f' : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ (f' x)) → (l.map f).flatMap φ = (l.map f').flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_eq f f' φ l (fun y hy => h y (by simp [hy]))]

/-- The user blocks of a replaced group's state are those of `rqS`. -/
theorem ub_sU {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    {N : Nat} (hsi : StateInv st) (hg : g ∈ st.groups) :
    userBlocks (sU st g idx ns fm N) = userBlocks (rqS st g.groupId idx ns) := by
  rw [ub_eq, ub_eq]
  refine flatMap_map_eq _ _ UB st.groups (fun x hx => ?_)
  by_cases e : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids hsi) hx hg e
    subst this
    rw [uG_eq rfl]
    simp only [rqG, if_true]
    rfl
  · rw [uG_ne e, rqG_ne e]

theorem mabs_free {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}
    (V : VS st g idx aid r0 off) {L : Live} (habs : MAbs st L) {i : Nat}
    (he : L[i]? = some (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0))
    (h : Option (BitVec 8 × BitVec 16)) (fm : BitVec 32) (N : Nat) :
    MAbs (sU st g idx (.free h) fm N) (L.eraseIdx i) := by
  obtain ⟨A, B, h1, h2⟩ := ub_split0 V h
  unfold MAbs at *
  rw [ub_sU V.hsi V.hg, h2]
  rw [h1] at habs
  exact perm_erase habs he

/-- `MInv_v3`'s body for the witnesses `st`, `rs`. -/
def MV (env : HeapEnv) (L : Live) (R b n t : Nat) (st : MallocngState)
    (rs : List (BitVec 64 × Nat)) (s : State) : Prop :=
  StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
    HeapLive env L s ∧ MStart env L st s ∧ MAcct L R b n t st rs s ∧
    s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 ∧
    MExtra3 env s st rs

theorem MV.minv {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s : State} (h : MV env L R b n t st rs s) :
    MInv_v3 env L R b n t s := ⟨st, rs, h⟩

theorem image_l3 : InImage (libcAddr + 3#64) := by
  have := libc_image (libc_in 0 3 (by omega))
  simpa using this

/-- `MInv_v3` for a replaced group. -/
theorem mv_sU {env : HeapEnv} {L L' : Live} {R b n t b' n' t' : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s s' : State} {g : GroupDesc} {idx : Nat} {ns : SlotStatus}
    {fm : BitVec 32} {N : Nat} (hv : MV env L R b n t st rs s) (U : UH st g idx ns fm N)
    (hne : ¬ GroupEmpty (gU g idx ns fm)) (hrep : MRep s' (sU st g idx ns fm N))
    (habs : MAbs (sU st g idx ns fm N) L') (hsub : L'.Sublist L) (hL : L ≠ [])
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (himg : ∀ a, InImage a → s'.mem.read8 a = s.mem.read8 a)
    (hph : s'.physMemAvail = s.physMemAvail)
    (hb : b' + (L'.map fun e => mallocPhysCost e.2).sum ≤ b + (L.map fun e => mallocPhysCost e.2).sum)
    (hn : n' + (L'.map fun e => mapCountCost e.2).sum ≤ n + (L.map fun e => mapCountCost e.2).sum)
    (ht : t' + (L'.map fun e => mapByteCost e.2).sum ≤ t + (L.map fun e => mapByteCost e.2).sum) :
    MV env L' R b' n' t' (sU st g idx ns fm N) rs s' := by
  obtain ⟨hsi, hext, hnet, -, hsep, -, hlive, hstart, hacct, hl3, hl48, hx3⟩ := hv
  refine ⟨U.si, U.mextra hne hext, U.net hne hnet, hrep, U.msep hsep, habs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hlive.1.sublist hsub, fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := hlive.2 f (hsub.subset hf)
    exact ⟨h1, fun a ha => ⟨Q772.isRw_congr (hpv a) (h2 a ha).1, (h2 a ha).2⟩⟩
  · intro h0
    exact absurd (hstart h0).1 hL
  · obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hacct
    refine ⟨Bh, Nh, Th, I0, T0, ivs, by omega, by omega, by omega, ?_, a5, a6, fun a ha hp => ?_,
      a8, ?_⟩
    · rw [U.phys, hph]; exact a4
    · rw [(hpv a).1] at hp
      rcases a7 a ha hp with h | h
      · exact Or.inl h
      · exact Or.inr (U.reg.2 h)
    · exact a9
  · rw [himg _ image_l3]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => himg _ (libc_image (libc_in j 48 (by omega))))]
    exact hl48
  · exact Q812X3.mextra3_pure (Q812X3.mextra3_pv hx3 hpv)
      (map_uG Q812X3.gkey rfl (fun x hx h => U.eq hx h)) rfl rfl rfl rfl rfl rfl rfl

end Q812CF

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the fast path's `freed_mask` store

* `VS.notEmpty`: when `self + (avail | freed) ≠ (2 << last) - 1` (the code's test), the group does
  not become all free;
* `mrepF`: `MRep` of `sU st g idx ns fm N` in the memory with `fm` stored at `meta + 28`, from `MRep`
  of the same state with `g`'s old `freed_mask`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

theorem two_shl (last : Nat) (hl : last < 32) :
    ((2#32 <<< last) - 1#32).toNat = 2 ^ (last + 1) - 1 := by
  have h2 : (2#32 <<< last).toNat = 2 ^ (last + 1) % 2 ^ 32 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show (2 % 2 ^ 32) = 2 from rfl, ← Nat.pow_succ']
  by_cases h31 : last = 31
  · subst h31
    rw [BitVec.toNat_sub, h2]; rfl
  · rw [BitVec.toNat_sub, h2, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    have : 2 ≤ 2 ^ (last + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (last + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ (last + 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have e1 : (1#32).toNat = 1 := rfl
    rw [e1, show 2 ^ 32 - 1 + 2 ^ (last + 1) = (2 ^ (last + 1) - 1) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mask_full (x : BitVec 32) (last idx : Nat) (hl : last < 32) (hi : idx ≤ last)
    (hx : x.toNat < 2 ^ (last + 1)) (hb : ∀ j, j ≤ last → j ≠ idx → x.getLsbD j = true)
    (h0 : x.getLsbD idx = false) : 1#32 <<< idx + x = (2#32 <<< last) - 1#32 := by
  have i32 : idx < 32 := by omega
  have hand : (1#32 <<< idx) &&& x = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, bit_get j i32, BitVec.getLsbD_zero]
    by_cases e : j = idx
    · subst e; rw [h0]; simp
    · simp [e]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_or, bit_get j i32, ← BitVec.testBit_toNat ((2#32 <<< last) - 1#32),
    two_shl last hl, Nat.testBit_two_pow_sub_one]
  by_cases hj' : j ≤ last
  · rw [decide_eq_true (show j < last + 1 by omega)]
    by_cases e : j = idx
    · simp [e]
    · rw [hb j hj' e]; simp
  · rw [decide_eq_false (show ¬ j < last + 1 by omega), decide_eq_false (show j ≠ idx by omega)]
    rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

section
variable {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}

/-- The code's test that the group stays non-empty. -/
theorem VS.notEmpty (V : VS st g idx aid r0 off) (ns : SlotStatus) (fm : BitVec 32)
    (hne : 1#32 <<< idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32) :
    ¬ GroupEmpty (gU g idx ns fm) := by
  intro hE
  have hwf := V.wf
  obtain ⟨_, _, _, _, _, c6, c7, _, _, _, _, _, _, _, _, _, c17, c18, _, c20, c21, c22, _, _⟩ := hwf
  have hidx := V.hidx
  obtain ⟨ba, bf, -⟩ := V.bits
  apply hne
  refine mask_full _ g.lastIdx idx c6 (by omega) ?_ (fun j hj hji => ?_) ?_
  · rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow c20 c21
  · have hjl : j < g.slots.length := by omega
    have hmem : g.slots[j] ∈ (gU g idx ns fm).slots := by
      simp only [gU]
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp [List.getElem_set, Ne.symm hji]⟩
    obtain ⟨h, hh⟩ := hE _ hmem
    have hs := wf_slot V.wf j hjl
    rw [hh] at hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with hs | hs
    · exact hs
    · rw [BitVec.getLsbD_or, c22 j hs (by omega)]; simp
  · rw [BitVec.getLsbD_or, ba, bf]; rfl

end

/-! ## Geometry of `meta` slots (copies of `Realloc3Y7`'s) -/

theorem pg_eq {B B' : BitVec 64} {c c' : Nat} (hB : B.toNat % 4096 = 0) (hB' : B'.toNat % 4096 = 0)
    (hT : B.toNat + 4096 ≤ 2 ^ 48) (hT' : B'.toNat + 4096 ≤ 2 ^ 48) (hc : c < 4096) (hc' : c' < 4096)
    (h : B + BitVec.ofNat 64 c = B' + BitVec.ofNat 64 c') : c = c' := by
  have := congrArg BitVec.toNat h
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

theorem metaForm {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ B : BitVec 64, ∃ k, B.toNat % 4096 = 0 ∧ B.toNat + 4096 ≤ 2 ^ 48 ∧ k ≤ 100 ∧
      x.metaAddr = B + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  exact ⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, hmeq⟩

theorem freeForm {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : x ∈ st.freeMetaRing) :
    ∃ B : BitVec 64, ∃ k, B.toNat % 4096 = 0 ∧ B.toNat + 4096 ≤ 2 ^ 48 ∧ k ≤ 100 ∧
      x = B + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi x hx
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  exact ⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, rfl⟩

theorem slot_eq {B B' : BitVec 64} {k k' y y' : Nat} (hB : B.toNat % 4096 = 0)
    (hB' : B'.toNat % 4096 = 0) (hT : B.toNat + 4096 ≤ 2 ^ 48) (hT' : B'.toNat + 4096 ≤ 2 ^ 48)
    (hk : k ≤ 100) (hk' : k' ≤ 100) (hy : y < 40) (hy' : y' < 40)
    (h : B + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 y =
      B' + BitVec.ofNat 64 (24 + 40 * k') + BitVec.ofNat 64 y') :
    y = y' ∧ B + BitVec.ofNat 64 (24 + 40 * k) = B' + BitVec.ofNat 64 (24 + 40 * k') := by
  have h0 := h
  rw [add_ofNat_add, add_ofNat_add] at h
  have e := pg_eq hB hB' hT hT' (by omega) (by omega) h
  have hk : k = k' := by omega
  subst hk
  have hy : y = y' := by omega
  subst hy
  refine ⟨rfl, ?_⟩
  have := congrArg (fun a => a - BitVec.ofNat 64 y) h0
  simpa only [BitVec.add_sub_cancel] using this

/-! ## The store -/

/-- The four bytes of the `freed_mask` word of `meta` `M`. -/
def FW (M a : BitVec 64) : Prop := ∃ i < 4, a = M + 28#64 + BitVec.ofNat 64 i

theorem fw_eq (M : BitVec 64) (i : Nat) : M + 28#64 + BitVec.ofNat 64 i = M + BitVec.ofNat 64 (28 + i) :=
  add_ofNat_add M 28 i

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc}

theorem fw_meta (hsi : StateInv st) (hg : g ∈ st.groups) {a : BitVec 64} (h : FW g.metaAddr a) :
    InMetaArea st a := by
  obtain ⟨i, hi, rfl⟩ := h
  rw [fw_eq]; exact metaIn hsi hg (by omega)

theorem fw_img (hsi : StateInv st) (hsep : MSep env st rs) (hg : g ∈ st.groups) {a : BitVec 64}
    (h : FW g.metaAddr a) : ¬ InImage a :=
  (hsep.1 a (Or.inr (Or.inl (fw_meta hsi hg h)))).2.2.2

theorem fw_fp (hsi : StateInv st) (hsep : MSep env st rs) (hg : g ∈ st.groups) {x : GroupDesc}
    (hx : x ∈ st.groups) {a : BitVec 64} (hfp : InFp x a) : ¬ FW g.metaAddr a := by
  intro h
  have htop := fp_top hsi _ x hx (Nat.lt_succ_self _) hfp
  have h3 := hsep.2.2.1 _ htop
  rcases hsep.2.2.2.2.2.1 _ (fw_meta hsi hg h) with h' | h'
  · exact h3.1 h'
  · exact h3.2 h'

theorem fw_fpY (hsi : StateInv st) (hsep : MSep env st rs) (hg : g ∈ st.groups) {x : GroupDesc}
    (hx : x ∈ st.groups) {y : Nat} (hy : y < fpLen x) :
    ¬ FW g.metaAddr (x.groupAddr + BitVec.ofNat 64 y) := by
  have Fx := gfacts (si_wf hsi x hx)
  refine fw_fp hsi hsep hg hx ?_
  have := Fx.bound
  unfold InFp InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem fw_other (hsi : StateInv st) (hg : g ∈ st.groups) {x : GroupDesc} (hx : x ∈ st.groups)
    (hne : x ≠ g) {y : Nat} (hy : y < 40) : ¬ FW g.metaAddr (x.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨i, hi, he⟩
  rw [fw_eq] at he
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm hsi hg
  rw [hM, hM'] at he
  have e := (slot_eq hB hB' hT hT' hk hk' hy (by omega) he).2
  rw [← hM, ← hM'] at e
  have hnd : (st.groups.map GroupDesc.metaAddr).Nodup := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
    exact h
  exact hne (nodup_map_inj hnd hx hg e)

theorem fw_self (hsi : StateInv st) (hg : g ∈ st.groups) {y : Nat} (hy : y < 40)
    (hy' : y < 28 ∨ 32 ≤ y) : ¬ FW g.metaAddr (g.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨i, hi, he⟩
  rw [fw_eq] at he
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hg
  rw [hM, add_ofNat_add, add_ofNat_add] at he
  have := pg_eq hB hB hT hT (by omega) (by omega) he
  omega

theorem fw_free (hsi : StateInv st) (hg : g ∈ st.groups) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {y : Nat} (hy : y < 16) : ¬ FW g.metaAddr (x + BitVec.ofNat 64 y) := by
  rintro ⟨i, hi, he⟩
  rw [fw_eq] at he
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := freeForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM⟩ := metaForm hsi hg
  rw [hM] at he
  have := (slot_eq hB hB' hT hT' hk hk' (by omega) (by omega) he).1
  omega

theorem fw_hdr (hsi : StateInv st) (hg : g ∈ st.groups) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 24) :
    ¬ FW g.metaAddr (ma.base + BitVec.ofNat 64 y) := by
  rintro ⟨i, hi, he⟩
  rw [fw_eq] at he
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hg
  have hc' := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at hc'
  rw [hM, add_ofNat_add] at he
  have := pg_eq hc'.2.1 hB hc'.2.2.2.1 hT (by omega) (by omega) he
  omega

end

theorem w32_rd' (m : Memory) (a : BitVec 64) (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 k) = (leBytes32 v)[k]'(by simp [leBytes32]; omega) :=
  w32_rd m a v k hk

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc}
  {idx : Nat} {ns : SlotStatus} {fm : BitVec 32} {N : Nat}

theorem ah_sU (fm' : BitVec 32) (sc : Nat) :
    activeHeadMeta (sU st g idx ns fm N) sc = activeHeadMeta (sU st g idx ns fm' N) sc := by
  unfold activeHeadMeta
  show (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some i => match (st.groups.map (uG g.groupId (gU g idx ns fm))).find?
        (fun (x : GroupDesc) => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some i => match (st.groups.map (uG g.groupId (gU g idx ns fm'))).find?
        (fun (x : GroupDesc) => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64)
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i =>
    simp only
    rw [List.find?_map, List.find?_map]
    have e : ((fun x : GroupDesc => x.groupId == i) ∘ uG g.groupId (gU g idx ns fm)) =
        ((fun x : GroupDesc => x.groupId == i) ∘ uG g.groupId (gU g idx ns fm')) := by
      funext x; simp only [Function.comp, uG]; split <;> rfl
    rw [e]
    cases st.groups.find? ((fun x : GroupDesc => x.groupId == i) ∘ uG g.groupId (gU g idx ns fm')) with
    | none => rfl
    | some x => simp only [Option.map_some, uG]; split <;> rfl

theorem ctx_sU (fm' : BitVec 32) {m : Memory} (h : CtxRep m (sU st g idx ns fm' N)) :
    CtxRep m (sU st g idx ns fm N) := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    fun sc hsc => by rw [ah_sU fm' sc]; exact c12 sc hsc, c13, c14, c15, c16, c17, c18, c19, c20⟩

theorem gfacts_gU {g : GroupDesc} (F : GFacts g) {ns : SlotStatus} (hns : slotInt ns = none)
    {idx : Nat} (fm : BitVec 32) : GFacts (gU g idx ns fm) := by
  refine ⟨F.stride, by simp [gU, F.len], F.fp, F.top, F.bound, fun k hk o r hs => ?_⟩
  have hk' : k < g.slots.length := by simpa [gU] using hk
  by_cases e : k = idx
  · subst e
    have : (gU g k ns fm).slots[k] = ns := by simp [gU]
    rw [this, hns] at hs; cases hs
  · have : (gU g idx ns fm).slots[k] = g.slots[k] := by simp [gU, List.getElem_set, Ne.symm e]
    rw [this] at hs
    exact F.slot k hk' o r hs

/-- `MRep` after the `freed_mask` store. -/
theorem mrepF (hsi : StateInv st) (hsep : MSep env st rs) (hg : g ∈ st.groups)
    (hns : slotInt ns = none) {s1 s2 : State} (h1 : MRep s1 (sU st g idx ns g.freedMask N))
    (hm : s2.mem = s1.mem.write32 (g.metaAddr + 28#64) fm) (hb : s2.os.brk = s1.os.brk)
    (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 (sU st g idx ns fm N) := by
  have hgr0 := h1.2.2.2.1 _ (sU_mem (N := N) (fm := g.freedMask) (ns := ns) (idx := idx) hg)
  rw [uG_eq rfl] at hgr0
  have hrw : Q772.RwN s1.mem (g.metaAddr + 28#64) 4 := by
    have h5 := hgr0.2.2.2.2.1
    intro i hi
    have := (h5 i (by simp [leBytes32]; omega)).1
    exact this
  have W : Q772.Wrote (FW g.metaAddr) s1.mem s2.mem := by
    rw [hm]; exact Q772.Wrote.w32 _ (fun i hi => ⟨i, hi, rfl⟩) hrw
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := h1
  refine ⟨ctx_sU g.freedMask (ctxRep_tr hp (fun a ha => W.rd a (fun h => fw_img hsi hsep hg h (heapStatic_image ha))) hctx),
    fun ma hma => ?_, fun i hi => ?_, fun y hy => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (fw_hdr hsi hg hma hy)
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) m4⟩
  · have hx : st.freeMetaRing[i] ∈ st.freeMetaRing := List.getElem_mem hi
    obtain ⟨f1, f2⟩ := hfree i hi
    have hQ : ∀ y, y < 16 → s2.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
        s1.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (fw_free hsi hg hx hy)
    refine ⟨bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) f1, ?_⟩
    have f2' : BytesAt s1.mem (st.freeMetaRing[i] + BitVec.ofNat 64 8)
        (leBytes64 (ringNext st.freeMetaRing i)) := f2
    exact bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) f2'
  · obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Fx := gfacts (si_wf hsi x hx)
    by_cases hxg : x.groupId = g.groupId
    · have := nodup_map_inj (si_ids hsi) hx hg hxg
      subst this
      rw [uG_eq rfl]
      have hg0 := hgroups _ (sU_mem (N := N) (fm := x.freedMask) (ns := ns) (idx := idx) hx)
      rw [uG_eq rfl] at hg0
      have hbF : ∀ y, y < fpLen x → s2.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) =
          s1.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) :=
        fun y hy => W.rd _ (fw_fpY hsi hsep hg hx hy)
      have hmF : ∀ y, (y < 40 ∧ (y < 28 ∨ 32 ≤ y)) →
          s2.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) = s1.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) :=
        fun y hy => W.rd _ (fw_self hsi hg hy.1 hy.2)
      have hfp := Fx.fp
      have hS := Fx.stride
      dsimp only [GroupRep] at hg0 ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hg0
      have hb' : ∀ y, y < fpLen x → s2.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) =
          s1.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) := hbF
      refine ⟨bytesAt_off0 hp _ hmF (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
        bytesAt_off hp _ hmF 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
        bytesAt_off hp _ hmF 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
        bytesAt_off hp _ hmF 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4, ?_,
        bytesAt_off hp _ hmF 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
        bytesAt_off0 hp _ (Q := fun y => y < fpLen x) hb' (fun i hi => by
          rw [len_leBytes64] at hi; omega) h7,
        isRw_tr hp h8, by
          show s2.mem.read8 (x.groupAddr + 8#64) &&& 31#8 = BitVec.ofNat 8 (x.activeIdx % 32)
          rw [hb' 8 (by omega)]; exact h9, rwAt_tr hp h10, fun j hj => ?_, ?_, ?_⟩
      · intro i hi
        simp only [len_leBytes32] at hi
        refine ⟨W.isRw (h5 i (by simp [len_leBytes32]; omega)).1, ?_⟩
        show s2.mem.read8 (x.metaAddr + 28#64 + BitVec.ofNat 64 i) = _
        rw [hm, w32_rd' _ _ _ _ hi]; rfl
      · have F' := gfacts_gU Fx hns (idx := idx) x.freedMask
        have hj' : j < x.slots.length := by simpa [gU] using hj
        exact slotRep_tr hp F' hj (fun y hy => hb' y (by
          obtain ⟨y1, y2, -⟩ := hy
          have y2' : y < 12 + j * x.stride + x.stride := y2
          have := mul_succ_le (S := x.stride) (show j < x.lastIdx + 1 by have := Fx.len; omega)
          omega)) (h11 j hj)
      · intro hpos
        obtain ⟨e1, e2⟩ := h12 hpos
        refine ⟨bytesAt_off hp _ (Q := fun y => y < fpLen x) hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
        simp at hi; subst hi
        have := Fx.top hpos
        show 12 + (x.lastIdx + 1) * x.stride + 0 < fpLen x
        omega
      · intro h0 hlt
        refine bytesAt_off hp _ (Q := fun y => y < fpLen x) hb' _ (fun i hi => ?_) (h13 h0 hlt)
        simp at hi; subst hi
        have : fpLen x = x.nestedBytes := by unfold fpLen; simp [show x.mapPages = 0 from h0]
        have hlt' : 12 + (x.lastIdx + 1) * x.stride < x.nestedBytes := hlt
        show 12 + (x.lastIdx + 1) * x.stride + 0 < fpLen x
        omega
    · rw [uG_ne hxg]
      have hne : x ≠ g := fun h => hxg (h ▸ rfl)
      have hg0 := hgroups _ (sU_mem (N := N) (fm := g.freedMask) (ns := ns) (idx := idx) hx)
      rw [uG_ne hxg] at hg0
      exact groupRep_tr hp Fx (fun y hy _ => W.rd _ (fw_fpY hsi hsep hg hx hy))
        (fun y hy => W.rd _ (fw_other hsi hg hx hne hy)) hg0

end

end Q812CF

end
end

section
section
/-!
# q812 `realloc` in place: the allocator facts (`ipFacts'`, q812 brief C)

`ipFacts` (`ReallocN`) with one more hypothesis, `Q812C.RoData E.mem` (the image's read-only data,
as `ImageLoaded` gives it, and as `inPlace'` already has it as `hro`): without it the size-class
table entry `U` that `DF.tab` reads is unconstrained and `eAddr` need not be the slot's end. With
it, the decoded values are the slot's (`AZ.uniq_all`, `table_read`), and after `set_size` the pure
state with that slot's request changed (`Q812Rq.rqS`) represents memory: `MInv_v2` for the list
with `e` replaced by `(e.1, req)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Re

open Q812Rq

theorem sum_erase {L : Live} {i : Nat} {e : BitVec 64 × Nat} (c : Nat → Nat) (he : L[i]? = some e) :
    (L.map fun x => c x.2).sum = ((L.eraseIdx i).map fun x => c x.2).sum + c e.2 := by
  obtain ⟨hi, hge⟩ := List.getElem?_eq_some_iff.1 he
  have hL : L = L.take i ++ e :: L.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i L]
    rw [List.drop_eq_getElem_cons hi, hge]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => lhs; rw [hL]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

end Q812Re

end
end

section
section
/-! `inPlace2`: `inPlace'` with the proved rebuild `ipFacts'`. -/

open Arm64 ChachaPolyCt Mng Q812Fr2
set_option maxRecDepth 1000000
namespace Q812Re
open Q812C (upd rd_wr TR fsub64 fsub32)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: assembly with the proved decode (`decodeFacts'`) and in-place path (`inPlace'`)
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-! q812: `MInv_v3` under `HeapFrame` (`ChachaPolyCt.minv_frame_v3`): `Frame2`'s proof for the
`MInv_v2` conjuncts, with `MExtra3` kept since permissions and VM metadata are. -/

open ChachaPolyCt Arm64 Mng

end
end

section
section


end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the pre- and postcondition, the entry facts

The third-edition copies (namespace `Q812Re.V3`) of `ReallocC`'s `RPre`, `RPost`, `QR`, `EB`,
`C8`, with `MInv_v3` in place of `MInv_v2`, and the wrappers of the `MInv_v2` facts the realloc
proofs use (through `Q812X3.to_v2`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V3

open Q812C (upd rd_wr TR)

/-! ## Wrappers of the `MInv_v2` facts -/

end Q812Re.V3

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: leaving the frame

Copies of `ReallocF.exitTail`, `ReallocJ.ld2Exit` and `ReallocN.ld2ExitN` with `RF` and `QR` over
`MInv_v3` (`minv_frame_v3_dev` in place of `minv_frame_v2`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V3

open Q812C (upd rd_wr TR)

end Q812Re.V3

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the nested calls and the move path

Copies of `ReallocG.callImpl`, `ReallocH.callCpy`, `ReallocI.callFree` and `ReallocJ.movePath`
over `MInv_v3`, the nested allocator calls through `minv_mallocImplZOk_nested_v3` and
`minv_libcFreeOk_nested_v3`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V3

open Q812C (upd rd_wr TR)

end Q812Re.V3

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the in-place path

Copies of `ReallocN.IPF`, `ReallocQ.ipFacts'` (with `MExtra3` for the pure state whose slot's
request changed: `set_size` writes bytes only, so permissions and VM metadata are kept, and the
groups' mappings and the `meta` bookkeeping are unchanged), `ReallocK.MoveK` and
`ReallocR.inPlace2`, over `MInv_v3`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 1000000
set_option linter.unusedVariables false

namespace Q812Re.V3

open Q812C (upd rd_wr TR fsub64 fsub32)
open Q812Rq

end Q812Re.V3

end
end

section
section
/-!
# q812: one lockstep `svc #0` step

`stSvc`: one `svc #0`, the same in both runs, under `kernelProgram k`: the next states are the
kernel's results `wrapSvcState (S b) (k (S b))`, the step's effects those of `linuxSvcEffects`.
`stSvcRet`: the register-only system calls (`brk`, `munmap`, `mremap`, `mmap`, `madvise`) when
both runs agree on the arguments, on the result `x0`, and the kernel returns normally.
`stPlace`: a placing call (`mmap`, `mremap`) under `KernelOk k` and the two runs' `PlacementView`.
`stMremap`: the `svc` of the `mremap` wrapper at `0x100d244`, with the kernel's normal return
derived from `execMremapRel` (pc + 4, only `x0`, memory and the budget changed).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Sv

open Q812C (TR)

/-! ## The `svc` instruction and its effects -/

theorem instEffects_svc (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split
  · rfl
  · rfl

theorem readReg64_gpr (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.read i := by
  unfold CpuState.readReg64
  simp [h]

/-- The effects of a register-only system call `nr` returning normally: one `svcObs`. -/
def svcArgs (s s' : State) (nr : BitVec 64) : List (BitVec 64) :=
  let a0 := s.regs.read 0
  let a1 := s.regs.read 1
  let a2 := s.regs.read 2
  let a3 := s.regs.read 3
  let a4 := s.regs.read 4
  let a5 := s.regs.read 5
  let ret := s'.regs.read 0
  if nr = 214#64 then [a0, ret]
  else if nr = 215#64 then [a0, a1, ret]
  else if nr = 216#64 then [a0, a1, a2, a3, a4, ret]
  else if nr = 222#64 then [a0, a1, a2, a3, a4, a5, ret]
  else [a0, a1, a2, ret]

theorem clean_svcObs (nr : BitVec 64) (l : List (BitVec 64)) : Arm64Ct.Clean [.svcObs nr l] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

/-! ## The kernel's result -/

@[simp] theorem wrap_regs (s r : State) : (wrapSvcState s r).regs = r.regs := rfl
@[simp] theorem wrap_status (s r : State) : (wrapSvcState s r).status = r.status := rfl
@[simp] theorem wrap_pc (s r : State) : (wrapSvcState s r).pc = r.pc := rfl
@[simp] theorem wrap_sp (s r : State) : (wrapSvcState s r).sp = r.sp := rfl
@[simp] theorem wrap_pstate (s r : State) : (wrapSvcState s r).pstate = r.pstate := rfl
@[simp] theorem wrap_vregs (s r : State) : (wrapSvcState s r).vregs = r.vregs := rfl
@[simp] theorem wrap_dit (s r : State) : (wrapSvcState s r).dit = r.dit := rfl
@[simp] theorem wrap_tp (s r : State) : (wrapSvcState s r).tpidrEl0 = s.tpidrEl0 := rfl
@[simp] theorem wrap_os (s r : State) : (wrapSvcState s r).os = r.os := rfl

theorem wrap_cells (s r : State) (a : BitVec 64) :
    (wrapSvcState s r).mem.cells a = if (s.mem.perm a).frozen then s.mem.cells a else r.mem.cells a :=
  rfl

/-! ## One `svc #0` in both runs -/

/-! ## `mremap` -/

/-! ## Normal returns -/

/-- `t` is a normal return of a system call at `s`: pc + 4, the status kept, only `x0` of the
general registers written, `sp`, flags, vector registers, `DIT`, thread pointer, `FPSR` and the
store-exclusive schedule kept. -/
structure SvcRet (s t : State) : Prop where
  pc : t.pc = s.pc + 4#64
  status : t.status = s.status
  regs : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i
  sp : t.sp = s.sp
  pstate : t.pstate = s.pstate
  vregs : t.vregs = s.vregs
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails

end Q812Sv

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: tools for the `mremap` path

One instruction below the realloc frame (`cst2`, for the `mremap` wrapper, `__syscall_ret` and
`__errno_location`, whose pcs lie below `0x100b238`: these steps run with the stack pointer below
the call's entry stack pointer); the outcomes of a MAYMOVE `mremap` of a plain anonymous
read-write mapping (`mremap_out`); and the observables of `Mem.remapRw`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR)

/-! ## One step with the stack pointer below the entry's -/

theorem nns2 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hsp; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction, the same in both runs, with the next states given, the stack pointer strictly
below the entry's. -/
theorem cst2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hx he hc h

/-! ## `mremap` -/


theorem allPerm_of {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, (∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true) →
      m.allPerm p a n = true
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold Mem.allPerm
    rw [show p (m.perm a) = true by simpa using h 0 (by omega), Bool.true_and]
    refine allPerm_of (fun i hi => ?_)
    have := h (i + 1) (by omega)
    rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem untag_lt {a : BitVec 64} (h : a.toNat < 2 ^ 48) : untaggedAddr a = a := by
  unfold untaggedAddr
  have h55 : a.getLsbD 55 = false := by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
  rw [h55]
  simp only [Bool.false_eq_true, if_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]


/-! ## `remapRw`'s observables -/

section remap

variable (m : Memory) (G : BitVec 64) (L : Nat) (nb : BitVec 64) (N : Nat)

end remap

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


theorem x_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]


theorem x_mrs (u : State) :
    execInstPure (.sysReg true 24194#15 (.gpr 0#5)) u
      = { u with regs := u.regs.write 0 u.tpidrEl0, pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.advancePC]
  

theorem x_sub164 (u : State) :
    execInstPure (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 164#12 false) u
      = { u with regs := u.regs.write 0 (u.regs.read 0 - 164#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  congr 1
  exact Q812Re.awc64_res _ 164#64



theorem e_mrs (u u' : State) (h : u'.regs.read 0#5 = tpAddr) :
    instEffects u u' (.sysReg true 24194#15 (.gpr 0#5)) = [.nonDit [tpAddr]] := by
  simp [instEffects, isDitCovered, instEffectsBase, nonDitDataVals, CpuState.readReg64, h]

/-! ## Memory helpers -/


theorem code_wrap {S r : State} (h : Q772.Code S.mem) : Q772.Code (wrapSvcState S r).mem := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hf : (S.mem.perm (0x1001000#64 + BitVec.ofNat 64 i)).frozen = true := by rw [h1]; rfl
  have hc : (wrapSvcState S r).mem.cells (0x1001000#64 + BitVec.ofNat 64 i) =
      S.mem.cells (0x1001000#64 + BitVec.ofNat 64 i) := by
    rw [Q812Sv.wrap_cells, if_pos hf]
  refine ⟨?_, ?_⟩
  · unfold Mem.perm at h1 ⊢; rw [hc]; exact h1
  · unfold Mem.read8 at h2 ⊢; rw [hc]; exact h2


/-! ## More instruction forms -/

theorem x_stsp (u : State) (r : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw : Q772.RwN u.mem (u.sp + off) 8) (hr : (r == 31#5) = false) :
    execInstPure (.str .X64 (.gpr r) (.Offset .sp off)) u
      = { u with mem := u.mem.write64 (u.sp + off) (u.regs.read r), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw, Bool.not_true,
    Bool.false_eq_true, if_false, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, hr]

theorem e_stsp (u u' : State) (r : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true) (hw : Q772.RwN u.mem (u.sp + off) 8) :
    instEffects u u' (.str .X64 (.gpr r) (.Offset .sp off)) = [.memWrite (u.sp + off) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self, if_true]

end Q812R3S

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the `mremap` wrapper (`0x100d214`)

The wrapper `__mremap` (`__vm_wait` skipped: `MREMAP_FIXED` is not set), its `svc` (the kernel
`k`, `KernelOk`), `__syscall_ret` (`0x100b1fc`) with `__errno_location` (`0x100b0f0`) on an error
return, back to `0x100d104` in both runs: the run's registers `x19`–`x30` and stack pointer
restored, `x0` the result (`-1` after an error, the new base after a move), memory the kernel's
with the 0x90 stack bytes below the entry's stack pointer and, after an error, `errno` written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR rd_wr)

/-! ## `__syscall_ret`'s and the wrapper's epilogue (`0x100b214`–`0x100d254`) -/

section tail

variable (t : State)

end tail

/-! ## The wrapper's prologue (`0x100d214`–`0x100d240`) -/

section pro

variable (S : State) (F : BitVec 64)

end pro

theorem awc_add_c (x y : BitVec 64) : (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, Bool.false_eq_true, if_false]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
  omega

theorem c_hi_cmnF (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := by
  simp only [ConditionHolds, awc_add_c]
  simp; omega

/-! ## After the `svc`: `__syscall_ret` (`0x100d248`–`0x100b210`, then `0x100b214` or the
`errno` path) -/

section post

variable (V : State) (X : BitVec 64)

end post

theorem apartE (x a d : BitVec 64) (hd : x - a = d) (h1 : 8 ≤ d.toNat) (h2 : d.toNat + 8 ≤ 2 ^ 64) :
    Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  have : x + BitVec.ofNat 64 i - a = d + BitVec.ofNat 64 i := by rw [← hd]; bv_omega
  rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  omega

end Q812R3S

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the whole `mremap` wrapper call in both runs

`wrapRun`: from the wrapper's entry `0x100d214` to `0x100d104` in both runs, through the kernel's
`mremap` (`KernelOk`): either an error return (`x0 = -1`, `errno` written) or the move to the
kernel's new base, the wrapper's and `__syscall_ret`'s stack bytes (the 0x90 bytes below `B`)
written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR rd_wr)

/-! ## The wrapper call -/

end Q812R3S

end
end

section
section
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

open Q812C (TR rd_wr upd)

/-- A run state inside an internal call. -/
structure SV (E u : State) (X SP : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 64)
    (ps : Option PState) (O : LinuxOsState) : Prop where
  pc : u.pc = X
  sp : u.sp = SP
  mem : u.mem = m
  regs : ∀ j, u.regs.read j = v j
  fl : ∀ p, ps = some p → u.pstate = p
  vregs : u.vregs = E.vregs
  status : u.status = .Running
  dit : u.dit = true
  tp : u.tpidrEl0 = E.tpidrEl0
  fpsr : u.fpsr = E.fpsr
  excl : u.exclFails = E.exclFails
  os : u.os = O
  code : Q772.Code m

theorem SV.good {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact h.code, h.status, h.dit⟩

theorem SV.weak {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) : SV E u X SP m v none O :=
  ⟨h.pc, h.sp, h.mem, h.regs, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr,
    h.excl, h.os, h.code⟩

theorem SV.regs_eq {E u : State} {X SP : BitVec 64} {m : Memory} {v v' : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) (hv : ∀ j, v j = v' j) :
    SV E u X SP m v' ps O :=
  ⟨h.pc, h.sp, h.mem, fun j => (h.regs j).trans (hv j), h.fl, h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩

/-- The view of an entry state. -/
theorem sv_entry (u : State) (hc : Q772.Code u.mem) (hr : u.status = .Running)
    (hd : u.dit = true) : SV u u u.pc u.sp u.mem (fun j => u.regs.read j) none u.os :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ hp => (by cases hp), rfl, hr, hd, rfl, rfl, rfl, rfl, hc⟩

/-! ## The generic step -/

/-- One instruction, the same in both runs, below the enclosing call's entry stack pointer. -/
theorem gst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Q812R3S.cst2 X o i eff T hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hlt b) hx he hc h ha ho h4 hpv hi

/-! ## Step shapes -/

/-- A register write `d := x b`, no flags, no effects, next pc `Y`. -/
theorem stR {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d (x b), pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, fun j => by
    show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr]; unfold upd; split
    · rfl
    · exact H.regs j, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os, H.code⟩

/-- A jump to `Y` (registers, flags, memory unchanged), no effects. -/
theorem stJ {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pc := Y })
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-- A compare: flags `p b`, next pc `Y`, no effects. -/
theorem stF {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp,
    H.fpsr, H.excl, H.os, H.code⟩

/-- A store: new memory `m' b`, next pc `Y`, effects `eff`. -/
theorem stM {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- A load or a pair load: registers `R b` (as the function `v'`), stack pointer `SP'`, next pc
`Y`, effects `eff`. -/
theorem stL {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (R : Bool → RegFile)
    (v' : Bool → BitVec 5 → BitVec 64) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := R b, sp := SP', pc := Y })
    (hR : ∀ b j, (R b).read j = v' b j)
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m b) (v' b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, H.mem, hR b, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-! ## Instruction semantics -/

theorem x_nop (u : State) : execInstPure .nop u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC]

theorem x_adr (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) u
      = { u with regs := u.regs.write d (u.pc + off), pc := u.pc + 4#64 } := by
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true,
    if_false]

theorem x_adrp (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr true (.gpr d) off) u
      = { u with regs := u.regs.write d ((u.pc &&& 0xfffffffffffff000#64) + off), pc := u.pc + 4#64 } :=
  Q772.exec_adrp u d off u.pc _ hd rfl rfl

theorem x_bl (u : State) (off : BitVec 64) :
    execInstPure (.bl off) u = { u with regs := u.regs.write 30 (u.pc + 4#64), pc := u.pc + off } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.setPC]

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem x_movz (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_movz32 (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d ((imm.zeroExtend 32).zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_addi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n + BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812W2.addWC_add]

/-! ## Stores and loads at the stack pointer -/

section mem

variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem sv_spAl (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) (hal : SP.toNat % 16 = 0)
    (b : Bool) : (S b).spAligned = true := Q812W2.spAl _ (by rw [(hS b).sp]; exact hal)

theorem sv_rwN (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) {a : BitVec 64} {n : Nat}
    (h : ∀ b, Q772.RwN (m b) a n) (b : Bool) : Q772.RwN (S b).mem a n := by
  rw [(hS b).mem]; exact h b

/-- `stp x29, x30, [sp, #off]!` -/
theorem stStpPre (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

/-- `stp xr1, xr2, [sp, #off]` -/
theorem stStp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r1 r2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      (((m b).write64 (SP + off) (v b r1)).write64 (SP + off + 8#64) (v b r2)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hr1 : (r1 == 31#5) = false := by decide) (hr2 : (r2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stp _ _ _ _ (hal' b) (q1 b) (q2 b) hr1 hr2, (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

/-- `str xr, [sp, #off]` -/
theorem stStr (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.str .X64 (.gpr r) (.Offset .sp off)))
    (hw : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      ((m b).write64 (SP + off) (v b r)) (v b) (ps b) (O b)) → TR k s T Q)
    (hr : (r == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812R3S.x_stsp _ _ _ (hal' b) (q b) hr, (hS b).sp, (hS b).mem, (hS b).regs, (hS b).pc, hX']
  · rw [Q812R3S.e_stsp _ _ _ _ (hS b).dit (hal' b) (q b), (hS b).sp]
  · exact Q772.code_write64 _ (hS b).code (hw b)

/-- `ldp xd1, xd2, [sp, #off]` -/
theorem stLdp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d1 d2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (upd (v b) d1 ((m b).read64 (SP + off))) d2 ((m b).read64 (SP + off + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hd1 : (d1 == 31#5) = false := by decide) (hd2 : (d2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' SP
    (fun b => ((S b).regs.write d1 ((S b).mem.read64 (SP + off))).write d2 ((S b).mem.read64 (SP + off + 8#64)))
    _ [.memRead (SP + off) 8, .memRead (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldp _ _ _ _ (hal' b) (q1 b) (q2 b) hd1 hd2, (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write d1 _).write d2 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldp x29, x30, [sp], #off` -/
theorem stLdpPost (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) SP 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off) (m b)
      (upd (upd (v b) 29 ((m b).read64 SP)) 30 ((m b).read64 (SP + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem (S b).sp 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' (SP + off)
    (fun b => ((S b).regs.write 29 ((S b).mem.read64 SP)).write 30 ((S b).mem.read64 (SP + 8#64)))
    _ [.memRead SP 8, .memRead (SP + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldpPost _ _ (hal' b) (q1 b) (q2 b), (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write 29 _).write 30 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldpPost _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldr xd, [sp, #off]` -/
theorem stLdrSp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr .W64 .X64 false (.gpr d) (.Offset .sp off)))
    (hr : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (v b) d ((m b).read64 (SP + off))) (ps b) (O b)) → TR k s T Q)
    (hd : (d == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr b
  have hea : ∀ b, evalAddrMode (S b) (.Offset .sp off) = (SP + off, none) := fun b => by
    simp only [evalAddrMode, CpuState.readReg64, (hS b).sp]
  have hca : ∀ b, checkAddrSPAligned (S b) (.Offset .sp off) = true := fun b => by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal' b]
  refine stL hS hlt o _ X' SP (fun b => (S b).regs.write d ((S b).mem.read64 (SP + off)))
    (fun b => upd (v b) d ((m b).read64 (SP + off)))
    [.memRead (SP + off) 8] hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_)
    (Q772.clean_read _ _) h ha ho h4 hpv (fun e => by cases e)
  · rw [Q772.exec_ldr (S b) .W64 .X64 d _ (SP + off) ((S b).mem.read64 (SP + off)) hd (hca b) (hea b)
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b)) rfl, (hS b).pc, hX', (hS b).sp]
  · show ((S b).regs.write d _).read j = _
    rw [rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · exact (hS b).regs j
  · rw [Q772.eff_ldr _ _ _ _ _ _ (SP + off) (hS b).dit (hca b) (by rw [hea b])
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b))]

end mem

/-! ## Casting a view -/

theorem SV.cast {E u : State} {X SP X' SP' : BitVec 64} {m m' : Memory}
    {v v' : BitVec 5 → BitVec 64} {ps : Option PState} {O : LinuxOsState}
    (h : SV E u X SP m v ps O) (hX : X = X') (hSP : SP = SP') (hm : m = m')
    (hv : ∀ j, v j = v' j) : SV E u X' SP' m' v' ps O := by
  subst hX; subst hSP; subst hm; exact h.regs_eq hv

/-! ## Stack windows -/

/-- The `n` bytes below `B`. -/
def Win (B : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := B.toNat - n ≤ a.toNat ∧ a.toNat < B.toNat

theorem win_set {B x : BitVec 64} {n o : Nat} (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n)
    (hn : n ≤ B.toNat) : Q772.InSet (Win B n) x 8 := by
  intro i hi
  unfold Win
  have : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
  omega

theorem win_rw {B x : BitVec 64} {n o : Nat} {m : Memory} (hW : ∀ a, Win B n a → IsRw m a)
    (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n) (hn : n ≤ B.toNat) : Q772.RwN m x 8 :=
  fun i hi => hW _ (win_set hx ho hn i hi)

theorem win_mono {B B' : BitVec 64} {n n' : Nat} (h1 : B.toNat ≤ B'.toNat)
    (h2 : B'.toNat - n' ≤ B.toNat - n) {a : BitVec 64} (h : Win B n a) : Win B' n' a := by
  unfold Win at *; omega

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

/-- Reads of a 3-slot frame `[A, A + 24)` after writing it. -/
theorem rd_frame3 (m : Memory) (A v0 v8 v16 : BitVec 64) (hA : A.toNat + 24 ≤ 2 ^ 64) :
    let M := ((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 := by
  intro M
  refine ⟨?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

end Q812L2

end
end

section
section
/-!
# q812 level 2: `__syscall_ret`, `__errno_location` and `__vm_wait` in both runs (Brief K, item 3)

- `sysretRun`: `__syscall_ret` (`0x100b1fc`) entered with a result `x0` below `-4096` (every
  system call the allocator makes returns normally): back at the return address with every
  register as at the entry, the 32 bytes below the entry stack pointer written.
- `errnoRun`: `__errno_location` (`0x100b0f0`): `x0 := errnoAddr`.
- `vmwaitRun`: `__vm_wait` (`0x100e948`) with `vmlock` zero (`EnvOk`): `x0`–`x3` set to
  `vmlockAddr`, `vmlockAddr + 4`, `0`, `1`, the 32 bytes below the entry stack pointer written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem upd_apply (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5) :
    upd v d x j = if j = d then x else v j := rfl

theorem upd_restore (v : BitVec 5 → BitVec 64) (a x y z w : BitVec 64) (hy : y = v 19)
    (hz : z = v 29) (hw : w = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd v 29 a) 19 x) 19 y) 29 z) 30 w j = v j := by
  simp only [upd_apply]
  by_cases h30 : j = 30#5
  · subst h30; simp [hw]
  by_cases h29 : j = 29#5
  · subst h29; simp [hz]
  by_cases h19 : j = 19#5
  · subst h19; simp [hy]
  simp [h30, h29, h19]

theorem c_hi_cmn (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := Q812R3S.c_hi_cmnF x h

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } :=
  Q812R3S.x_cmn4096 u

/-- `__syscall_ret` entered at `0x100b1fc` with stack pointer `SP`, return address `r` and a
result `x` with `x + 4096 < 2^64`: back at `r`, every register as at the entry, the 32 bytes below
`SP` written. -/
theorem sysretRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {r x : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b1fc#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0) (h20 : 0x20 ≤ SP.toNat)
    (hW : ∀ b a, Win SP 0x20 a → IsRw (m b) a)
    (hr : ∀ b, v b 30 = r) (hx : ∀ b, v b 0#5 = x) (hx4 : x.toNat + 4096 < 2 ^ 64)
    (h : ∀ (T : Bool → State) (M : Bool → Memory), (∀ b, Q772.Wrote (Win SP 0x20) (m b) (M b)) →
      (∀ b, SV (E b) (T b) r SP (M b) (v b) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h20 (by decide) (by decide)
  have hA8 : (SP + 0xffffffffffffffe0#64 + 8#64).toNat = SP.toNat - 0x20 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (SP + 0xffffffffffffffe0#64 + 16#64).toNat = SP.toNat - 0x20 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hAl : (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (SP + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have w0 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64) 8 := fun b =>
    win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) h20
  have w8 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (hW b) hA8 (by omega) h20
  have w16 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64) 8 := fun b =>
    win_rw (o := 16) (hW b) hA16 (by omega) h20
  -- stp x29, x30, [sp, #-0x20]!
  refine stStpPre hS hlt hal 0xa1fc 0xffffffffffffffe0#64 0x100b200#64 rfl w0 w8 (fun T1 h1 => ?_)
  -- cmn x0, #0x1000
  refine stF h1 hlA 0xa200 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) 0x100b204#64 (fun _ => (AddWithCarry64 x 4096#64 false).2) rfl
    (fun b => by rw [x_cmn4096, (h1 b).regs, hx b, (h1 b).pc]; rfl) (fun T2 h2 => ?_)
  -- mov x29, sp
  refine stR h2 hlA 0xa204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100b208#64 29 (fun b => (T2 b).sp) rfl
    (fun b => by rw [Q812W2.x_movsp]; rw [(h2 b).pc]; rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- str x19, [sp, #0x10]
  refine stStr h3 hlA hAl 0xa208 19 16#64 0x100b20c#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b))) (fun T4 h4 => ?_)
  -- mov x19, x0
  refine stR h4 hlA 0xa20c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100b210#64 19 (fun _ => x) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h4 b).regs]; simp only [upd_apply]; rw [hx b, (h4 b).pc]; rfl)
    (fun T5 h5 => ?_)
  -- b.hi (not taken)
  refine stJ h5 hlA 0xa210 (.bCond .HI 16#64) 0x100b214#64 rfl
    (fun b => by rw [Q812R3S.x_bcN _ _ _ (by rw [(h5 b).fl _ rfl]; exact c_hi_cmn x hx4), (h5 b).pc]; rfl)
    (fun T6 h6 => ?_)
  -- the frame's memory
  have F := fun b => rd_frame3 (m b) (SP + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19)
    (by rw [hAn]; omega)
  -- ldr x19, [sp, #0x10]
  refine stLdrSp h6 hlA hAl 0xa214 19 16#64 0x100b218#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b))))
    (fun T7 h7 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h7 hlA hAl 0xa218 0x20#64 0x100b21c#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w0 b))))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w8 b))))
    (fun T8 h8 => ?_)
  have hSP : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero SP
  have H8 := fun b => (h8 b).cast rfl hSP rfl (upd_restore (v b) _ _ _ _ _ (F b).2.2 (F b).1 (F b).2.1)
  -- ret
  refine stJ H8 hlt 0xa21c (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H8 b).regs, hr b]) (fun T9 h9 => ?_)
  refine h T9 _ (fun b => ?_) (fun b => (h9 b).weak)
  have i0 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h20
  have i8 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h20
  have i16 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64) 8 :=
    win_set (o := 16) hA16 (by omega) h20
  exact Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b))
    _ _ i8 (w8 b)) _ _ i16 (w16 b)

/-! ## `__errno_location` -/

/-- `__errno_location` entered at `0x100b0f0` with return address `r` and the thread pointer at
`tpAddr`: back at `r` with `x0 := errnoAddr`. -/
theorem errnoRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {r : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b0f0#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (htp : ∀ b, (E b).tpidrEl0 = tpAddr)
    (hr : ∀ b, v b 30 = r)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) r SP (m b) (upd (v b) 0 errnoAddr) (ps b) (O b)) →
      TR k s T Q) :
    TR k s S Q := by
  -- mrs x0, tpidr_el0
  refine gst hS hlt 0xa0f0 (.sysReg true 24194#15 (.gpr 0#5)) [.nonDit [tpAddr]]
    (fun b => { S b with regs := (S b).regs.write 0 tpAddr, pc := 0x100b0f4#64 }) rfl
    (fun b => by
      rw [Q812R3S.x_mrs, show (S b).regs.write 0 (S b).tpidrEl0 = (S b).regs.write 0 tpAddr by
        rw [(hS b).tp, htp b], show (S b).pc + 4#64 = 0x100b0f4#64 by rw [(hS b).pc]; rfl])
    (fun b => Q812R3S.e_mrs _ _ (by
      show ((S b).regs.write 0 tpAddr).read 0#5 = tpAddr
      rw [rd_wr]; rfl))
    (Q772.clean_nonDit _) ?_ (hi := fun e => by cases e)
  have H1 : ∀ b, SV (E b) ({ S b with regs := (S b).regs.write 0 tpAddr, pc := 0x100b0f4#64 })
      0x100b0f4#64 SP (m b) (upd (v b) 0 tpAddr) (ps b) (O b) := fun b => by
    have H := hS b
    exact ⟨rfl, H.sp, H.mem, fun j => by
      show ((S b).regs.write 0 tpAddr).read j = _
      rw [rd_wr]; unfold upd; split
      · rfl
      · exact H.regs j, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os, H.code⟩
  -- sub x0, x0, #164
  refine stR H1 hlt 0xa0f4 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 164#12 false) 0x100b0f8#64 0
    (fun _ => errnoAddr) rfl
    (fun b => by
      rw [Q812R3S.x_sub164, (H1 b).regs, (H1 b).pc, upd_apply, if_pos rfl,
        show tpAddr - 164#64 = errnoAddr by decide]
      rfl) (fun T2 h2 => ?_)
  -- ret
  have H2 : ∀ b, SV (E b) (T2 b) 0x100b0f8#64 SP (m b) (upd (v b) 0 errnoAddr) (ps b) (O b) :=
    fun b => (h2 b).regs_eq (fun j => by simp only [upd_apply]; split <;> rfl)
  refine stJ H2 hlt 0xa0f8 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H2 b).regs, upd_apply, if_neg (by decide), hr b]) h

/-! ## `__vm_wait` (the short path: `vmlock` zero) -/

/-- The registers after `__vm_wait`'s short path. -/
def vwRegs (v : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd v 0 vmlockAddr) 1 0x1011e24#64) 2 0#64) 3 1#64

theorem vw_restore (v : BitVec 5 → BitVec 64) (sp y19 y20 y29 y30 : BitVec 64) (h19 : y19 = v 19)
    (h20 : y20 = v 20) (h29 : y29 = v 29) (h30 : y30 = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd v 29 sp) 19 vmlockAddr) 20
      0x1011e24#64) 2 0#64) 1 0x1011e24#64) 0 vmlockAddr) 3 1#64) 19 y19) 20 y20) 29 y29) 30 y30 j
      = vwRegs v j := by
  unfold vwRegs
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a20 : j = 20#5
  · subst a20; simp [h20]
  by_cases a19 : j = 19#5
  · subst a19; simp [h19]
  by_cases a3 : j = 3#5
  · subst a3; simp
  by_cases a0 : j = 0#5
  · subst a0; simp
  by_cases a1 : j = 1#5
  · subst a1; simp
  by_cases a2 : j = 2#5
  · subst a2; simp
  simp [a30, a29, a20, a19, a3, a0, a1, a2]

theorem rd_frame4 (m : Memory) (A v0 v8 v16 v24 : BitVec 64) :
    let M := (((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16).write64
      (A + 16#64 + 8#64) v24
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 ∧
      M.read64 (A + 16#64 + 8#64) = v24 := by
  intro M
  refine ⟨?_, ?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

theorem x_cbz32T (u : State) (t : BitVec 5) (off : BitVec 64) (h : u.regs.read t = 0#64)
    (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 false (.gpr t) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, ht, h,
    CpuState.setPC]

theorem upd_ne (v : BitVec 5 → BitVec 64) (d j : BitVec 5) (x : BitVec 64) (h : j ≠ d) :
    upd v d x j = v j := by
  unfold upd; exact if_neg h

end Q812L2

end
end

section
section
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

open Q812C (TR rd_wr upd)

/-! ## The kernel's relation at each call -/

theorem k_munmap {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 215#64) :
    k s = execMunmap s := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 215#64 from h8, show Syscall.standardTable.find? (·.1 == 215#64) =
    some (215#64, SvcRel.ofFn execMunmap) from rfl] at hs
  exact hs

/-! ## Normal returns -/

/-- `s'` is a normal return of a system call at `s`: only memory, the OS state and `x0` written,
pc + 4. -/
def KRet (s s' : State) : Prop :=
  ∃ (m : Memory) (o : LinuxOsState) (x : BitVec 64),
    s' = (({ s with mem := m, os := o } : State).writeReg64 Reg.x0 x).advancePC

theorem kret_mp (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with physMemAvail := n }, x, rfl⟩

theorem kret_svcRet {s r : State} (h : KRet s r) : Q812Sv.SvcRet s (wrapSvcState s r) := by
  obtain ⟨m, o, x, rfl⟩ := h
  refine ⟨rfl, rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show (s.regs.write 0#5 x).read i = s.regs.read i
  rw [rd_wr, if_neg hi]

/-! ## Cross-run equality of the non-placing calls -/

theorem allPerm_congr {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m₁.allPerm p a n = m₂.allPerm p a n
  | 0, _ => rfl
  | n + 1, a => by
    unfold Mem.allPerm
    rw [hp a, allPerm_congr hp p n]

theorem countPerm_congr {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m₁.countPerm p a n = m₂.countPerm p a n
  | 0, _ => rfl
  | n + 1, a => by
    unfold Mem.countPerm
    rw [hp a, countPerm_congr hp p n]

/-! ## One allocator `svc #0` in both runs, on the `SV` view -/

/-- The register-only allocator calls, `mprotect` (226) included. -/
def RegOnly' (nr : BitVec 64) : Prop :=
  nr = 214#64 ∨ nr = 215#64 ∨ nr = 216#64 ∨ nr = 222#64 ∨ nr = 226#64 ∨ nr = 233#64

theorem eff_regOnly' (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr) (ho : RegOnly' nr)
    (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (Q812Sv.svcArgs s s' nr)] := by
  have r8 : s.readReg64 Reg.x8 = nr := by rw [← hnr]; rfl
  unfold linuxSvcEffects Q812Sv.svcArgs
  rw [r8, hst]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Q812L2

end
end

section
section
/-!
# q812 level 2: the `munmap` wrapper in both runs (Brief K, item 3)

`munmapRun`: musl's `munmap` (`0x100d2a4`: frame, `__vm_wait`, `svc #0` with `x8 = 215`,
`__syscall_ret`, epilogue) entered in both runs with the same registers, a call the kernel
accepts (page-aligned address, non-zero length inside the user VA space, no frozen byte, the
stack frames outside the range): back at the return address with `x0 = 0`, the kernel's `munmap`
applied to the memory at the `svc` (which differs from the entry memory only in the 64 bytes
below the entry stack pointer), and those 64 bytes written once more.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's successful `munmap` -/

theorem munmap_succ (u : State)
    (h0 : (untaggedAddr (u.regs.read 0#5)).toNat % PAGE_SIZE = 0) (h1 : (u.regs.read 1#5).toNat ≠ 0)
    (h2 : (untaggedAddr (u.regs.read 0#5)).toNat + pageAlignUp (u.regs.read 1#5).toNat ≤ 2 ^ 48)
    (h3 : u.mem.allPerm (fun p => !p.frozen) (untaggedAddr (u.regs.read 0#5))
      (pageAlignUp (u.regs.read 1#5).toNat) = true) :
    execMunmap u = (((u.setMem (u.mem.unmapNonFrozen (untaggedAddr (u.regs.read 0#5))
      (pageAlignUp (u.regs.read 1#5).toNat))).setPhysMemAvail (u.physMemAvail +
      u.mem.countRw (untaggedAddr (u.regs.read 0#5)) (pageAlignUp (u.regs.read 1#5).toNat))).writeReg64
      Reg.x0 0#64).advancePC := by
  have r0 : u.readReg64 Reg.x0 = u.regs.read 0#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r1 : u.readReg64 Reg.x1 = u.regs.read 1#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have h2' : (untaggedAddr (u.regs.read 0#5)).toNat + pageAlignUp (u.regs.read 1#5).toNat ≤
      281474976710656 := h2
  unfold execMunmap
  simp only [r0, r1]
  rw [if_neg (by simp [h0, h1, h2']), if_neg (by rw [h3]; decide)]

theorem cells_read8 {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by
  unfold Mem.read8; rw [h]

theorem cells_isRw {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) (hr : IsRw m a) :
    IsRw m' a := by
  unfold IsRw Mem.perm Mem.metaReadable at *; rw [h]; exact hr

/-- Outside the unmapped range, a successful `munmap` (through `wrapSvcState`) keeps every cell. -/
theorem munmap_cells_out (u : State) (base : BitVec 64) (size n : Nat) (x : BitVec 64)
    (a : BitVec 64) (ha : ¬ (a - base).toNat < size) :
    (wrapSvcState u (((u.setMem (u.mem.unmapNonFrozen base size)).setPhysMemAvail n).writeReg64
      Reg.x0 x).advancePC).mem.cells a = u.mem.cells a := by
  rw [Q812Sv.wrap_cells]
  split
  · rfl
  · show (if (a - base).toNat < size && !(u.mem.perm a).frozen then none else u.mem.cells a) = _
    rw [if_neg (by intro hc; rw [Bool.and_eq_true] at hc; exact ha (of_decide_eq_true hc.1))]

/-- The registers after a successful `munmap`. -/
def muRegs (v : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd v 0 0#64) 2 0#64) 3 1#64) 8 215#64

theorem mu_restore (v : BitVec 5 → BitVec 64) (A y19 y20 y29 y30 : BitVec 64) (h19 : y19 = v 19)
    (h20 : y20 = v 20) (h29 : y29 = v 29) (h30 : y30 = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd (upd (upd (upd (vwRegs (upd (upd (upd (upd v 29 A) 20 (v 0)) 19
      (v 1)) 30 0x100d2bc#64)) 0 (v 0)) 1 (v 1)) 8 215#64) 0 0#64) 30 0x100d2d0#64) 19 y19) 20 y20)
      29 y29) 30 y30 j = muRegs v j := by
  unfold muRegs vwRegs
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a20 : j = 20#5
  · subst a20; simp [h20]
  by_cases a19 : j = 19#5
  · subst a19; simp [h19]
  by_cases a8 : j = 8#5
  · subst a8; simp
  by_cases a3 : j = 3#5
  · subst a3; simp
  by_cases a0 : j = 0#5
  · subst a0; simp
  by_cases a1 : j = 1#5
  · subst a1; simp
  by_cases a2 : j = 2#5
  · subst a2; simp
  simp [a30, a29, a20, a19, a8, a3, a0, a1, a2]

/-! ## `mprotect` -/

end Q812L2

end
end

section
section
/-!
# q812 level 2: the bridge between `MInv_v3` and the level-2 view (Brief K, items 1, 2, 4)

1. `minv_to_l2` / `l2_to_minv`: `MInv_v3 env L R b n t s` is exactly
   `∃ st rs, StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MBody env L st rs [] s ∧ MAcct …`.
2. The run transfer: `heapFrame_of_lowEq` (two runs agreeing outside secrets that lie in live
   bytes and `others` are a `HeapFrame` of each other), `mbody_frame`, `macct_frame`,
   `stateInv`-side facts unchanged; packaged as `mbody_lowEq`, `macct_lowEq`, `minv_lowEq`.
3. Footprints: `mfp_heapCallFp` (`MFp ⊆ HeapCallFp`), `mfp_live` (live bytes are never in
   `MFp`, so an internal call keeps their permissions and bytes), `mfp_nested` (an inner call's
   footprint inside an outer call's, given that the inner state's new regions were unmapped at the
   outer entry), and `MemFrame`/`PermKept` composition.
-/

open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812L2

/-! ## 1. `MInv_v3` and `MBody` -/

theorem flightOk_nil (st : MallocngState) : FlightOk st [] :=
  ⟨List.nodup_nil, fun m hm => by cases hm⟩

/-! ## 2. The run transfer -/

/-- Two runs agreeing outside secrets `S` whose memory lies in the live blocks and `others` are a
`HeapFrame` of each other. -/
theorem heapFrame_of_lowEq {env : HeapEnv} {L : Live} {S : Arm64Ct.Secrets} {s₁ s₂ : State}
    (hS : ∀ a, S.mem a → InLive L a ∨ env.others a) (h : Arm64Ct.LowEq S s₁ s₂) :
    HeapFrame env L s₁ s₂ := by
  obtain ⟨-, -, -, -, hp, hv, hm, -, -, htp, -, -, -, -, ho⟩ := h
  obtain ⟨hbs, hbr, -, -, -, -, -, -, -, -, hph⟩ := ho
  refine ⟨fun a => ⟨(hp a).symm, (hv a).symm⟩, fun a hl ho _ => ?_, hbr.symm, hbs.symm,
    hph.symm, htp.symm⟩
  refine (hm a fun hs => ?_).symm
  rcases hS a hs with h' | h'
  · exact hl h'
  · exact ho h'

open Q812Fr2 in
/-- `MBody` is kept by a `HeapFrame` (same pure state, reservations and `meta` slots in flight):
every conjunct reads only permissions, VM metadata, `os.brk`/`os.brkStart` and bytes outside the
live blocks and `others` (allocator regions, the allocator's statics, `libc`, and while
`initDone = 0` the `auxv` vector and seed). -/
theorem mbody_frame {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} (hsi : StateInv st) (hB : MBody env L st rs fl s)
    (hF : HeapFrame env L s s') : MBody env L st rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  obtain ⟨hpv, hbytes, hbrk, hbrkS, hphys, _⟩ := hF
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hpv _).2]; exact hanon g hg hm i hi
  have hom' : OthersMapped env s' := fun a h => by rw [(hpv a).1]; exact hom a h
  have hrm' : RegionsMapped s' st rs := fun a h => by rw [(hpv a).1]; exact hrm a h
  have hp : PV s.mem s'.mem := hpv
  have hreg : ∀ a, InMRegion st rs a → ¬ InLive L a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hl
    obtain ⟨_, _, ho, hi⟩ := hsep.1 a ha
    exact hbytes a hl ho (Or.inl hi)
  have himg : ∀ a, InImage a → (HeapStatic a ∨ FrozenStatic a) → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hsf
    refine hbytes a ?_ (fun ho => env.others_offImage a ho ha) (Or.inr hsf)
    rintro ⟨e, he, hr⟩
    exact ((hlive.2 e he).2 a hr).2.2 ha
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    himg _ (libc_image (libc_in j x h)) (Or.inr (Or.inr (Or.inl (libc_in j x h))))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a := fun a ha =>
    hreg a (Or.inr (Or.inl ha)) (meta_noLive hsi hsep habs ha)
  refine ⟨?_, hsep, habs, ?_, ?_, hanon', hom', hair, hrm', hcnt, hfl, ?_, ?_⟩
  · -- MRep
    obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨ctxRep_tr hp (fun a ha => himg a (heapStatic_image ha) (Or.inl ha)) hctx,
      fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
      fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi),
      fun g hg => ?_, fun i hi => by rw [(hpv _).1]; exact hav i hi,
      by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_tr hp F (fun y hy hn => ?_) (fun y hy => ?_) (hgroups g hg)
    · obtain ⟨hnl, htop⟩ := frame_noLive hsi hsep habs hg hy hn
      exact hreg _ (Or.inl htop) hnl
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · -- HeapLive
    refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · -- MStart
    intro h0
    obtain ⟨hL, henv, auxv, pairs, x1, x2, x3, x4, x5, x6, x7⟩ := hstart h0
    subst hL
    have x2' := x2
    simp only [List.length_append, List.length_cons, List.length_nil] at x2'
    have hne : ∀ i < pairs.length, readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
      intro i hi; rw [(x3 i hi).1]; exact (x3 i hi).2.2
    have hsame : ∀ j < 16 * (pairs.length + 1), s'.mem.read8 (auxv + BitVec.ofNat 64 j) =
        s.mem.read8 (auxv + BitVec.ofNat 64 j) := by
      intro j hj
      have hin : InRange auxv (16 * (pairs.length + 1)) (auxv + BitVec.ofNat 64 j) := by
        unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
      exact hbytes _ (fun ⟨e, he, _⟩ => by cases he)
        ((henv.1.2 auxv pairs.length 0 x1 hne).1 _ hin)
        (Or.inl ((henv.2 auxv pairs.length 0 x1 hne).1 _ hin))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add]; exact hsame _ (by omega)
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlibc 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => by rw [(hpv a).1]; exact henv.1.1 a ha, ?_⟩, ?_⟩, auxv, pairs,
      by rw [hl8]; exact x1, x2, fun i hi => ?_, by rw [hr _ (by omega)]; exact x4,
      fun j hj => isReadable_tr hp (x5 j hj), x6,
      fun rnd hrnd => ⟨(x7 rnd hrnd).1, fun j hj => isReadable_tr hp ((x7 rnd hrnd).2 j hj)⟩⟩
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ env.others a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ env.others a) auxv pairs.length
        hl8 x1 x4 hr henv.1.2
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ InImage a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ InImage a) auxv pairs.length
        hl8 x1 x4 hr henv.2
    · rw [hr _ (by omega), hr _ (by omega)]; exact x3 i hi
  · -- `need_locks`
    have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · -- `page_size`
    rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

/-- `MAcct` reads only permissions and the physical budget. -/
theorem macct_mem {L : Live} {R b n t : Nat} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {s s' : State} (h : MAcct L R b n t st rs s) (hp : ∀ a, s'.mem.perm a = s.mem.perm a)
    (hph : s'.physMemAvail = s.physMemAvail) : MAcct L R b n t st rs s' := by
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, by rw [hph]; exact a4, a5, a6, fun a ha hs => ?_,
    a8, a9⟩
  rw [hp a] at hs; exact a7 a ha hs

theorem macct_frame {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s s' : State} (h : MAcct L R b n t st rs s)
    (hF : HeapFrame env L s s') : MAcct L R b n t st rs s' :=
  macct_mem h (fun a => (hF.1 a).1) hF.2.2.2.2.1

/-! ## 4. Footprints -/

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  unfold InErrno InRange at h; unfold InImage InRange
  have e1 : errnoAddr.toNat = 0x10110ac := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

/-! ### `MemFrame` and `PermKept` composition -/

end Q812L2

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

/-- `AvailNotLazy` under a memory change that sets no byte lazily freed. -/
theorem availNotLazy_mono {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s.mem.isLazyFree a = false → s'.mem.isLazyFree a = false) :
    AvailNotLazy s' st :=
  fun i hi => hm _ (hy i hi)

/-- `AvailNotLazy` under a memory change keeping `isLazyFree`. -/
theorem availNotLazy_mem {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s'.mem.isLazyFree a = s.mem.isLazyFree a) : AvailNotLazy s' st :=
  availNotLazy_mono hy (fun a h => (hm a).trans h)

/-- `AvailNotLazy` under a memory change keeping VM metadata. -/
theorem availNotLazy_vm {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a) : AvailNotLazy s' st :=
  availNotLazy_mem hy (fun a => isLazyFree_congr (hv a))

/-- `AvailNotLazy` under a memory change keeping permissions and VM metadata. -/
theorem availNotLazy_pv {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    AvailNotLazy s' st :=
  availNotLazy_vm hy (fun a => (hpv a).2)

/-! ## `AvailNotLazy` under pure-state changes -/

end Q812X4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): stepping tools

`gst0`: one instruction at the entry stack pointer (before the prologue, and the final `ret`), not
a stop since its pc is not the return address. `stSvc2`, `svK2`, `vmwaitRun2`, `munmapRun2`: the
`L2Kern`/`L2Sub`/`L2Wrap` runs with the stack pointer strictly below the entry's in place of a
bound on the return address (free's caller `realloc` returns to `0x100cfb0`), and the `vmlock`
word off the stack window in place of a bound on the stack pointer.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd)
open Q812L2

theorem nns0 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : pcv ≠ t.regs.read 30) (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) :
    ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; exact hra h1
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction at a stack pointer at most the entry's, its pc not the return address. -/
theorem gst0 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) X o i eff (fun b _ => T b) hdec ha ho h4 hi (fun b => (hS b).good)
    (fun b => (hS b).pc)
    (fun b => nns0 (hS b).good.2.1 (hS b).pc (hra b) (by rw [(hS b).sp]; exact hle b) hpv) hx he hc h

theorem stSvc2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Q772.word o) = some (.system false 0#16)) (hg : Q772.Good S)
    (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : TR k s (fun b => wrapSvcState (S b) (k (S b))) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide) :
    TR k s S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some (.system false 0#16) := by
    intro b
    rw [hpc b, Arm64Ct.fetch_of_codeAt (kernelProgram k) (base := 0x1001000#64)
      (code := scriptElfAt) (len := 0xe000) (hg b).1 pcv o ha ho h4 (by decide) (by decide)]
    exact hdec
  have hcl' : Arm64Ct.Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_,
    Arm64Ct.ctTraceEquiv_append (Arm64Ct.ctTraceEquiv_of_clean hcl') hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) :=
    Step.exec_svc (hg b).2.1 (hf b) ⟨k (S b), rfl, rfl⟩
  have e : stepEffects (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) =
      .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [Q812Sv.instEffects_svc, he b, hpc b]
  rw [← e]
  exact .step (Q812R3S.nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hstep (hr b)


theorem vmwaitRun2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {r : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100e948#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0) (h20 : 0x20 ≤ SP.toNat)
    (hvm : ∀ i, i < 4 → ¬ Win SP 0x20 (vmlockAddr + BitVec.ofNat 64 i))
    (hW : ∀ b a, Win SP 0x20 a → IsRw (m b) a)
    (hlk : ∀ b, (m b).read32 vmlockAddr = 0#32) (hrw : ∀ b, Q772.RwN (m b) vmlockAddr 4)
    (hr : ∀ b, v b 30 = r)
    (h : ∀ (T : Bool → State) (M : Bool → Memory), (∀ b, Q772.Wrote (Win SP 0x20) (m b) (M b)) →
      (∀ b, SV (E b) (T b) r SP (M b) (vwRegs (v b)) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h20 (by decide) (by decide)
  have hA8 : (SP + 0xffffffffffffffe0#64 + 8#64).toNat = SP.toNat - 0x20 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (SP + 0xffffffffffffffe0#64 + 16#64).toNat = SP.toNat - 0x20 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hA24 : (SP + 0xffffffffffffffe0#64 + 16#64 + 8#64).toNat = SP.toNat - 0x20 + 24 := by
    rw [toNat_addc _ 8 (by omega), hA16]
  have hAl : (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (SP + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have w0 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64) 8 := fun b =>
    win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) h20
  have w8 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (hW b) hA8 (by omega) h20
  have w16 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64) 8 := fun b =>
    win_rw (o := 16) (hW b) hA16 (by omega) h20
  have w24 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64 + 8#64) 8 := fun b =>
    win_rw (o := 24) (hW b) hA24 (by omega) h20
  have i0 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h20
  have i8 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h20
  have i16 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64) 8 :=
    win_set (o := 16) hA16 (by omega) h20
  have i24 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64 + 8#64) 8 :=
    win_set (o := 24) hA24 (by omega) h20
  -- stp x29, x30, [sp, #-0x20]!
  refine stStpPre hS hlt hal 0xd948 0xffffffffffffffe0#64 0x100e94c#64 rfl w0 w8 (fun T1 h1 => ?_)
  -- mov x29, sp
  refine stR h1 hlA 0xd94c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100e950#64 29
    (fun b => (T1 b).sp) rfl
    (fun b => by rw [Q812W2.x_movsp]; rw [(h1 b).pc]; rfl) (fun T2 h2 => ?_)
    (hi := fun e => by cases e)
  -- stp x19, x20, [sp, #0x10]
  refine stStp h2 hlA hAl 0xd950 19 20 16#64 0x100e954#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b)))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w24 b))) (fun T3 h3 => ?_)
  have W3 : ∀ b, Q772.Wrote (Win SP 0x20) (m b) ((((m b).write64 (SP + 0xffffffffffffffe0#64) (v b 29)).write64
      (SP + 0xffffffffffffffe0#64 + 8#64) (v b 30)).write64 (SP + 0xffffffffffffffe0#64 + 16#64)
      (v b 19) |>.write64 (SP + 0xffffffffffffffe0#64 + 16#64 + 8#64) (v b 20)) := fun b =>
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64'
      (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b)) _ _ i16 (w16 b)) _ _ i24 (w24 b)
  -- nop
  refine stJ h3 hlA 0xd954 .nop 0x100e958#64 rfl
    (fun b => by rw [x_nop, (h3 b).pc]; rfl) (fun T4 h4 => ?_)
  -- adr x19, vmlock
  refine stR h4 hlA 0xd958 (.adr false (.gpr 19#5) 0x34c8#64) 0x100e95c#64 19 (fun _ => vmlockAddr) rfl
    (fun b => by
      rw [x_adr _ _ _ rfl, (h4 b).pc, show (0x100e958#64 : BitVec 64) + 0x34c8#64 = vmlockAddr by decide]
      rfl) (fun T5 h5 => ?_)
  -- add x20, x19, #4
  refine stR h5 hlA 0xd95c (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 19#5) 4#12 false) 0x100e960#64 20
    (fun _ => 0x1011e24#64) rfl
    (fun b => by
      rw [x_addi _ _ _ _ rfl rfl, show (T5 b).regs.read 19#5 = vmlockAddr from (h5 b).regs 19#5,
        (h5 b).pc, show vmlockAddr + BitVec.setWidth 64 4#12 = 0x1011e24#64 by decide]
      rfl) (fun T6 h6 => ?_)
  -- ldr w2, [x19]
  have hal6 : ∀ b, checkAddrSPAligned (T6 b) (.Offset (.gpr 19#5) 0#64) = true := fun b => rfl
  have hea6 : ∀ b, evalAddrMode (T6 b) (.Offset (.gpr 19#5) 0#64) = (vmlockAddr, none) := fun b => by
    show ((T6 b).readReg64 (.gpr 19#5) + 0#64, none) = _
    rw [Q812Sv.readReg64_gpr _ _ (by decide), (h6 b).regs]
    rfl
  have hr6 : ∀ b, (T6 b).mem.canRead vmlockAddr MemWidth.W32.bytes = true := fun b => by
    rw [(h6 b).mem]; exact Q772.canRead_rw ((W3 b).rwN (hrw b))
  have hm32 : ∀ b, (T6 b).mem.read32 vmlockAddr = 0#32 := fun b => by
    rw [(h6 b).mem]
    exact (Q772.read32_congr (P := fun x => ¬ Win SP 0x20 x) (fun x hx => (W3 b).rd x hx) _
      hvm).trans (hlk b)
  have hv6 : ∀ b, Q772.ldVal .W32 ((T6 b).mem.readSized .W32 false vmlockAddr) = 0#64 := fun b => by
    unfold Q772.ldVal Mem.readSized
    dsimp only
    rw [hm32 b]
    rfl
  refine stL h6 hlA 0xd960 (.ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0#64)) 0x100e964#64
    (SP + 0xffffffffffffffe0#64) (fun b => (T6 b).regs.write 2 0#64)
    (fun b => upd (upd (upd (upd (v b) 29 (T1 b).sp) 19 vmlockAddr) 20 0x1011e24#64) 2 0#64)
    [.memRead vmlockAddr MemWidth.W32.bytes] rfl
    (fun b => by
      rw [Q772.exec_ldr (T6 b) .W32 .W32 2#5 _ vmlockAddr 0#64 rfl (hal6 b) (hea6 b) (hr6 b) (hv6 b),
        (h6 b).sp, (h6 b).pc]
      rfl)
    (fun b j => by
      show ((T6 b).regs.write 2 0#64).read j = _
      rw [rd_wr, (h6 b).regs]; rfl)
    (fun b => Q772.eff_ldr _ _ .W32 .W32 _ _ vmlockAddr (h6 b).dit (hal6 b) (by rw [hea6 b]) (hr6 b))
    (Q772.clean_read _ _) (fun T7 h7 => ?_)
  -- mov x1, x20
  refine stR h7 hlA 0xd964 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) 0x100e968#64 1
    (fun _ => 0x1011e24#64) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h7 b).regs, (h7 b).pc]; rfl) (fun T8 h8 => ?_)
  -- mov x0, x19
  refine stR h8 hlA 0xd968 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) 0x100e96c#64 0
    (fun _ => vmlockAddr) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h8 b).regs, (h8 b).pc]; rfl) (fun T9 h9 => ?_)
  -- mov w3, #1
  refine stR h9 hlA 0xd96c (.moveWide .W32 .MOVZ (.gpr 3#5) 1#16 0) 0x100e970#64 3
    (fun _ => 1#64) rfl
    (fun b => by rw [x_movz32 _ _ _ rfl, (h9 b).pc]; rfl) (fun T10 h10 => ?_)
  -- cbz w2, 0x100e97c (taken)
  refine stJ h10 hlA 0xd970 (.cbz .W32 false (.gpr 2#5) 0xc#64) 0x100e97c#64 rfl
    (fun b => by rw [x_cbz32T _ _ _ (by rw [(h10 b).regs]; rfl) rfl, (h10 b).pc]; rfl)
    (fun T11 h11 => ?_)
  have F := fun b => rd_frame4 (m b) (SP + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19) (v b 20)
  -- ldp x19, x20, [sp, #0x10]
  refine stLdp h11 hlA hAl 0xd97c 19 20 16#64 0x100e980#64 rfl
    (fun b => (W3 b).rwN (w16 b)) (fun b => (W3 b).rwN (w24 b)) (fun T12 h12 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h12 hlA hAl 0xd980 0x20#64 0x100e984#64 rfl
    (fun b => (W3 b).rwN (w0 b)) (fun b => (W3 b).rwN (w8 b)) (fun T13 h13 => ?_)
  have hSP : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero SP
  have H13 := fun b => (h13 b).cast rfl hSP rfl
    (vw_restore (v b) _ _ _ _ _ (F b).2.2.1 (F b).2.2.2 (F b).1 (F b).2.1)
  -- ret
  refine stJ H13 hlt 0xd984 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H13 b).regs, show vwRegs (v b) 30 = v b 30 from rfl, hr b])
    (fun T14 h14 => h T14 _ W3 h14)


end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the inlined `get_meta` and `get_nominal_size`

From `0x100b7f8` (after the prologue, `x0 = p`) through the in-band header, the group `meta`, its
`mem` back pointer, `last_idx`, the `avail_mask`/`freed_mask` checks, the `meta_area` check word,
the size-class checks and the nominal-size checks (`0x100b934`–`0x100b9cc`, `0x100bad4`–
`0x100bb18`), reading what `Q812Re.DF` describes, to `0x100b9d0` with `x19 = meta`,
`x20 = idx`, `x9 = last_idx`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd AZ fsub64 fsub32 flog)
open Q812L2
open Q812Re (DF DN eAddr sAddr resN strN gBase)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A load of `sz` bytes at `ea` into `d`. -/
theorem sLd (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((m b).readSized sz false ea) = x b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (hd : (d == 31#5) = false := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine stL hS hlt o _ (X + 4#64) SP (fun b => (S b).regs.write d (x b))
    (fun b => upd (v b) d (x b)) [.memRead ea sz.bytes] hdec (fun b => ?_) (fun b j => ?_)
    (fun b => ?_) (Q772.clean_read _ _) h ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea (x b) hd (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, ← (hS b).sp]
  · show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact Q772.eff_ldr _ _ w sz _ addr ea (hS b).dit (hal _) (by rw [hea b]) (hrS b)

/-- A conditional branch on known flags `p`. -/
theorem sBc {p : PState} (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (some p) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (cond : CondCode) (off Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hY : (if ConditionHolds cond p = true then X + off else X + 4#64) = Y)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some p) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  refine stJ hS hlt o (.bCond cond off) Y hdec (fun b => ?_) h ha ho h4 hpv (by simp)
  have hf := (hS b).fl p rfl
  have hpc := (hS b).pc
  rw [← hY]
  cases hc : ConditionHolds cond p
  · simp only [execInstPure, CpuState.advancePC, hf, hc, hpc]; rfl
  · simp only [execInstPure, CpuState.setPC, hf, hc, hpc]; rfl

end

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory}
    {O : Bool → LinuxOsState} {P M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16}
    {F8 : BitVec 8} {AV FM : BitVec 32} {U : BitVec 16} {Rw : BitVec 32}

/-- What the decode hands on at `0x100b9d0`: `x0 = p`, `x19 = meta`, `x20 = idx`,
`x9 = last_idx`, `x21`–`x30` as at its start `v`. -/
def DecOut (k : State → State) (s E : Bool → State) (SP : BitVec 64) (m : Bool → Memory)
    (O : Bool → LinuxOsState) (Q : (Bool → State) → Prop) (P M : BitVec 64) (hb : BitVec 8)
    (F8 : BitVec 8) (v : Bool → BitVec 5 → BitVec 64) : Prop :=
  ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
    SV (E b) (T b) 0x100b9d0#64 SP (m b) w none (O b) ∧ w 0#5 = P ∧ w 19#5 = M ∧
      w 20#5 = BitVec.ofNat 64 (hb.toNat % 32) ∧ w 9#5 = BitVec.ofNat 64 (F8.toNat % 32) ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q

/-- The reserved-space checks, `0x100b98c`–`0x100b9cc`. -/
theorem decT {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b98c#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hD : ∀ b, DF (m b) P M F K hb W F16 F8 AV FM U Rw) (hN : DN P hb W F16 F8 AV FM F U Rw)
    (x3 : BitVec 64) (hx3 : gBase P W + 16#64 + x3 = eAddr P W hb F F8 U)
    (h0 : ∀ b, v b 0#5 = P) (h2 : ∀ b, v b 2#5 = BitVec.ofNat 64 (resN hb Rw))
    (h3 : ∀ b, v b 3#5 = x3) (h4 : ∀ b, v b 4#5 = eAddr P W hb F F8 U)
    (h5 : ∀ b, v b 5#5 = gBase P W + 16#64) (h19 : ∀ b, v b 19#5 = M)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 (hb.toNat % 32))
    (h9 : ∀ b, v b 9#5 = BitVec.ofNat 64 (F8.toNat % 32))
    (H : DecOut k s E SP m O Q P M hb F8 v) : TR k s S Q := by
  refine stR hS hlt 0xa98c (.addSubShift .W64 .SUB (.gpr 6#5) (.gpr 4#5) (.gpr 0#5) .LSL 0)
    0x100b990#64 6 (fun _ => eAddr P W hb F F8 U - P) rfl
    (fun b => by simp [(hS b).regs, (hS b).pc, h4, h0, Q812C.awc_sub]) (fun T hT => ?_)
  refine stF hT hlt 0xa990 (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 2#5) .LSL 0) 0x100b994#64
    (fun _ => fsub64 (eAddr P W hb F F8 U - P) (BitVec.ofNat 64 (resN hb Rw))) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h2, fsub64]) (fun T hT => ?_)
  have hr32 := Q812Re.resN_lt hb Rw
  refine sBc hT hlt 0xa994 .CS 0x10#64 0x100b9a4#64 rfl
    (by rw [Q812C.c_cs64, decide_eq_true (show (BitVec.ofNat 64 (resN hb Rw)).toNat ≤
          (eAddr P W hb F F8 U - P).toNat by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hN.res)]; rfl)
    (fun T hT => ?_)
  refine stR hT hlt 0xa9a4 (.addSubShift .W64 .SUB (.gpr 4#5) (.gpr 4#5) (.gpr 2#5) .LSL 0)
    0x100b9a8#64 4 (fun _ => eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h4, h2, Q812C.awc_sub]) (fun T hT => ?_)
  refine sLd hT hlt 0xa9a8 .W32 .B8 2 (.Offset (.gpr 4#5) 0#64)
    (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) (fun _ => 0#64) rfl
    (fun b => by simp [(hT b).regs]) (fun b => (hD b).z1.2)
    (fun b => by simp [(hD b).z1.1]) (fun T hT => ?_)
  refine stJ hT hlt 0xa9ac (.cbz .W32 false (.gpr 2#5) 0x10#64) 0x100b9bc#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine sLd hT hlt 0xa9bc .W32 .B8 2 (.RegOffset (.gpr 5#5) (.gpr 3#5) .UXTX 0)
    (eAddr P W hb F F8 U) (fun _ => 0#64) rfl
    (fun b => by simp [(hT b).regs, h5, h3, ← hx3]) (fun b => (hD b).z2.2)
    (fun b => by simp [(hD b).z2.1]) (fun T hT => ?_)
  refine stJ hT hlt 0xa9c0 (.cbz .W32 false (.gpr 2#5) 0x10#64) 0x100b9d0#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine H T (fun b => ⟨_, (hT b).weak, ?_⟩)
  have hw : ∀ j : BitVec 5, j ≠ 2 → j ≠ 4 → j ≠ 6 →
      upd (upd (upd (upd (v b) 6 (eAddr P W hb F F8 U - P)) 4
        (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw))) 2 0#64) 2 0#64 j = v b j := by
    intro j a2 a4 a6
    rw [upd_ne _ _ _ _ a2, upd_ne _ _ _ _ a2, upd_ne _ _ _ _ a4, upd_ne _ _ _ _ a6]
  refine ⟨(hw 0#5 (by decide) (by decide) (by decide)).trans (h0 b),
    (hw 19#5 (by decide) (by decide) (by decide)).trans (h19 b),
    (hw 20#5 (by decide) (by decide) (by decide)).trans (h20 b),
    (hw 9#5 (by decide) (by decide) (by decide)).trans (h9 b), fun j hj => hw j ?_ ?_ ?_⟩
  all_goals (intro e; rw [e] at hj; revert hj; decide)

theorem upd_hi (v : BitVec 5 → BitVec 64) (d j : BitVec 5) (x : BitVec 64) (hd : d.toNat < 21)
    (hj : 21 ≤ j.toNat) : upd v d x j = v j :=
  upd_ne _ _ _ _ (by rintro rfl; omega)

theorem DecOut.mono {v v' : Bool → BitVec 5 → BitVec 64}
    (hv : ∀ b j, 21 ≤ j.toNat → v' b j = v b j) (H : DecOut k s E SP m O Q P M hb F8 v) :
    DecOut k s E SP m O Q P M hb F8 v' := by
  intro T hT
  refine H T (fun b => ?_)
  obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ := hT b
  exact ⟨w, h1, h2, h3, h4, h5, fun j hj => (h6 j hj).trans (hv b j hj)⟩

theorem c_eq32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .EQ (fsub32 x y) = decide (x.toNat = y.toNat) := by
  simp only [ConditionHolds, Q812C.fsub32_z x y hx hy]

theorem eA_eq (P : BitVec 64) (W : BitVec 16) (hb : BitVec 8) (F : BitVec 64) (F8 : BitVec 8)
    (U : BitVec 16) :
    gBase P W + 16#64 + (BitVec.ofNat 64 (strN F F8 U - 4) +
      BitVec.ofNat 64 (hb.toNat % 32) * BitVec.ofNat 64 (strN F F8 U)) = eAddr P W hb F F8 U := by
  unfold eAddr sAddr; rw [BitVec.add_assoc (gBase P W + 16#64)]
  exact congrArg _ (BitVec.add_comm _ _)

/-- The slot's end and reserved space, `0x100baf0`–`0x100bb18` and `0x100b960`–`0x100b97c`. -/
theorem decS {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100baf0#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hD : ∀ b, DF (m b) P M F K hb W F16 F8 AV FM U Rw) (hN : DN P hb W F16 F8 AV FM F U Rw)
    (h0 : ∀ b, v b 0#5 = P) (h2 : ∀ b, v b 2#5 = BitVec.setWidth 64 hb)
    (h3 : ∀ b, v b 3#5 = BitVec.ofNat 64 (strN F F8 U)) (h5 : ∀ b, v b 5#5 = gBase P W)
    (h19 : ∀ b, v b 19#5 = M)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 (hb.toNat % 32))
    (h9 : ∀ b, v b 9#5 = BitVec.ofNat 64 (F8.toNat % 32))
    (H : DecOut k s E SP m O Q P M hb F8 v) : TR k s S Q := by
  have hbl := hb.isLt
  have hstr := hN.str
  have hsl : strN F F8 U < 2 ^ 64 := by
    unfold strN; split
    · have := F.isLt; omega
    · have := U.isLt; omega
  refine stR hS hlt 0xaaf0 (.logicalImm .W64 .AND (.gpr 4#5) (.gpr 20#5) 0xff#64) 0x100baf4#64 4
    (fun _ => BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by
      simp [(hS b).regs, (hS b).pc, h20]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_and]
      rw [show (255 : Nat) = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
  refine stR hT hlt 0xaaf4 (.addSubImm .W64 .SUB (.gpr 6#5) (.gpr 3#5) 0x004#12 false) 0x100baf8#64 6
    (fun _ => BitVec.ofNat 64 (strN F F8 U - 4)) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc, h3, Q812Re.awc_m4]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub]; omega) (fun T hT => ?_)
  refine stR hT hlt 0xaaf8 (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 5#5) 0x010#12 false) 0x100bafc#64 5
    (fun _ => gBase P W + 16#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h5, Q812W2.addWC_add]) (fun T hT => ?_)
  refine stF hT hlt 0xaafc (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 0x09f#12 false) 0x100bb00#64
    (fun _ => fsub32 (BitVec.setWidth 64 hb) 159#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32, h2]) (fun T hT => ?_)
  refine stR hT hlt 0xab00 (.bitfield .W32 .UBFM (.gpr 7#5) (.gpr 2#5) 5 31) 0x100bb04#64 7
    (fun _ => BitVec.ofNat 64 (hb.toNat / 32)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).regs, (hT b).pc, h2]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega) (fun T hT => ?_)
  refine stR hT hlt 0xab04 (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 5 7) 0x100bb08#64 2
    (fun _ => BitVec.ofNat 64 (hb.toNat / 32)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).regs, (hT b).pc, h2]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and]
      rw [show (7 : Nat) = 2^3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
  refine stR hT hlt 0xab08 (.dataProc3 .W64 .MADD (.gpr 3#5) (.gpr 4#5) (.gpr 3#5) (.gpr 6#5))
    0x100bb0c#64 3 (fun _ => BitVec.ofNat 64 (strN F F8 U - 4) +
      BitVec.ofNat 64 (hb.toNat % 32) * BitVec.ofNat 64 (strN F F8 U)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h3]) (fun T hT => ?_)
  refine stR hT hlt 0xab0c (.addSubShift .W64 .ADD (.gpr 4#5) (.gpr 5#5) (.gpr 3#5) .LSL 0)
    0x100bb10#64 4 (fun _ => eAddr P W hb F F8 U) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add, ← eA_eq]) (fun T hT => ?_)
  have bh : (BitVec.setWidth 64 hb).toNat < 2 ^ 31 := by simp; omega
  have b159 : (159#64 : BitVec 64).toNat < 2 ^ 31 := by decide
  have hv21 : ∀ b j, 21 ≤ j.toNat → upd (upd (upd (upd (upd (upd (upd (v b) 4
      (BitVec.ofNat 64 (hb.toNat % 32))) 6 (BitVec.ofNat 64 (strN F F8 U - 4))) 5
      (gBase P W + 16#64)) 7 (BitVec.ofNat 64 (hb.toNat / 32))) 2 (BitVec.ofNat 64 (hb.toNat / 32)))
      3 (BitVec.ofNat 64 (strN F F8 U - 4) +
      BitVec.ofNat 64 (hb.toNat % 32) * BitVec.ofNat 64 (strN F F8 U))) 4 (eAddr P W hb F F8 U) j = v b j := by
    intro b j hj
    simp (disch := decide) only [upd_hi (hj := hj)]
  by_cases hle : hb.toNat ≤ 0x9f
  · refine sBc hT hlt 0xab10 .LS 0xfffffffffffffe7c#64 0x100b98c#64 rfl
      (by rw [Q812Re.ls_hi, Q812C.c_hi32 _ _ bh b159,
            decide_eq_false (show ¬ (159#64 : BitVec 64).toNat < (BitVec.setWidth 64 hb).toNat by
              simp; omega)]; rfl) (fun T hT => ?_)
    refine decT hT hlt hD hN _ (eA_eq P W hb F F8 U) (fun b => by simp [h0])
      (fun b => by simp [resN, hle]) (fun b => by simp) (fun b => by simp)
      (fun b => by simp) (fun b => by simp [h19]) (fun b => by simp [h20]) (fun b => by simp [h9])
      (H.mono hv21)
  · obtain ⟨h5', h4'⟩ := hN.r5 (by omega)
    obtain ⟨hRw, hRc, hR5, hR5c⟩ := (hD false).rw (by omega)
    refine sBc hT hlt 0xab10 .LS 0xfffffffffffffe7c#64 0x100bb14#64 rfl
      (by rw [Q812Re.ls_hi, Q812C.c_hi32 _ _ bh b159,
            decide_eq_true (show (159#64 : BitVec 64).toNat < (BitVec.setWidth 64 hb).toNat by
              simp; omega)]; rfl) (fun T hT => ?_)
    refine stF hT hlt 0xab14 (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 0x005#12 false) 0x100bb18#64
      (fun _ => fsub32 (BitVec.ofNat 64 (hb.toNat / 32)) 5#64) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
    refine sBc hT hlt 0xab18 .EQ 0xfffffffffffffe48#64 0x100b960#64 rfl
      (by rw [c_eq32 _ _ (by simp; omega) (by decide),
            decide_eq_true (show (BitVec.ofNat 64 (hb.toNat / 32)).toNat = (5#64 : BitVec 64).toNat by
              simp; omega)]; rfl) (fun T hT => ?_)
    refine sLd hT hlt 0xa960 .W32 .W32 2 (.UnscaledOffset (.gpr 4#5) 0xfffffffffffffffc#64)
      (eAddr P W hb F F8 U + 0xfffffffffffffffc#64) (fun _ => BitVec.setWidth 64 Rw) rfl
      (fun b => by simp [(hT b).regs]) (fun b => ((hD b).rw (by omega)).2.1)
      (fun b => by simp [((hD b).rw (by omega)).1]) (fun T hT => ?_)
    refine stF hT hlt 0xa964 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x004#12 false) 0x100b968#64
      (fun _ => fsub64 (BitVec.setWidth 64 Rw) 4#64) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, fsub64]) (fun T hT => ?_)
    refine sBc hT hlt 0xa968 .HI 0x10#64 0x100b978#64 rfl
      (by unfold fsub64; rw [Q812Re.c_hi64, decide_eq_true (show (4#64 : BitVec 64).toNat <
            (BitVec.setWidth 64 Rw).toNat by simp; omega)]; rfl) (fun T hT => ?_)
    refine sLd hT hlt 0xa978 .W32 .B8 6 (.UnscaledOffset (.gpr 4#5) 0xfffffffffffffffb#64)
      (eAddr P W hb F F8 U + 0xfffffffffffffffb#64) (fun _ => 0#64) rfl
      (fun b => by simp [(hT b).regs]) (fun b => ((hD b).rw (by omega)).2.2.2)
      (fun b => by simp [((hD b).rw (by omega)).2.2.1]) (fun T hT => ?_)
    refine stJ hT hlt 0xa97c (.cbz .W32 false (.gpr 6#5) 0x10#64) 0x100b98c#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
    have hres : resN hb Rw = Rw.toNat := by unfold resN; rw [if_neg hle]
    refine decT hT hlt hD hN _ (eA_eq P W hb F F8 U) (fun b => by simp [h0])
      (fun b => by
        simp only [upd]; simp; apply BitVec.eq_of_toNat_eq; simp [hres]) (fun b => by simp) (fun b => by simp)
      (fun b => by simp) (fun b => by simp [h19]) (fun b => by simp [h20]) (fun b => by simp [h9])
      (H.mono fun b j hj => by simp (disch := decide) only [upd_hi (hj := hj)])

/-- The size-class table, `0x100bae0`–`0x100baec`, then `decS`. -/
theorem decTab {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100bae0#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hD : ∀ b, DF (m b) P M F K hb W F16 F8 AV FM U Rw) (hN : DN P hb W F16 F8 AV FM F U Rw)
    (ht : ∀ b, (m b).read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
        (m b).canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true)
    (hU : strN F F8 U = U.toNat * 16)
    (h0 : ∀ b, v b 0#5 = P) (h2 : ∀ b, v b 2#5 = BitVec.setWidth 64 hb)
    (h5 : ∀ b, v b 5#5 = gBase P W) (h8 : ∀ b, v b 8#5 = BitVec.ofNat 64 (F16.toNat / 64 % 64))
    (h19 : ∀ b, v b 19#5 = M)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 (hb.toNat % 32))
    (h9 : ∀ b, v b 9#5 = BitVec.ofNat 64 (F8.toNat % 32))
    (H : DecOut k s E SP m O Q P M hb F8 v) : TR k s S Q := by
  have hsc : F16.toNat / 64 % 64 < 2 ^ 31 := by omega
  refine stJ hS hlt 0xaae0 .nop 0x100bae4#64 rfl (fun b => by rw [x_nop, (hS b).pc]; rfl)
    (fun T hT => ?_)
  refine stR hT hlt 0xaae4 (.adr false (.gpr 3#5) 0xffffffffffff49f4#64) 0x100bae8#64 3
    (fun _ => 0x10004d8#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine sLd hT hlt 0xaae8 .W32 .H16 3 (.RegOffset (.gpr 3#5) (.gpr 8#5) .SXTW 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) (fun _ => BitVec.setWidth 64 U) rfl
    (fun b => by
      simp [(hT b).regs, h8]; rw [Q812C.se32 _ hsc]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (ht b).2)
    (fun b => by simp [(ht b).1]) (fun T hT => ?_)
  refine stR hT hlt 0xaaec (.bitfield .W64 .UBFM (.gpr 3#5) (.gpr 3#5) 60 15) 0x100baf0#64 3
    (fun _ => BitVec.ofNat 64 (strN F F8 U))  rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).regs, (hT b).pc, hU]; congr 1
      have e : U.toNat &&& 65535 = U.toNat := by
        rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt U.isLt
      have e0 : U.toNat % 18446744073709551616 = U.toNat := Nat.mod_eq_of_lt (by have := U.isLt; omega)
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq, e0, e])
    (fun T hT => ?_)
  have r : ∀ b j, j ≠ 3 → upd (upd (upd (v b) 3 0x10004d8#64) 3 (BitVec.setWidth 64 U)) 3
      (BitVec.ofNat 64 (strN F F8 U)) j = v b j := fun b j a =>
    by rw [upd_ne _ _ _ _ a, upd_ne _ _ _ _ a, upd_ne _ _ _ _ a]
  exact decS hT hlt hD hN (fun b => (r b 0#5 (by decide)).trans (h0 b))
    (fun b => (r b 2#5 (by decide)).trans (h2 b)) (fun b => by simp only [upd]; exact if_pos rfl)
    (fun b => (r b 5#5 (by decide)).trans (h5 b)) (fun b => (r b 19#5 (by decide)).trans (h19 b))
    (fun b => (r b 20#5 (by decide)).trans (h20 b)) (fun b => (r b 9#5 (by decide)).trans (h9 b))
    (H.mono fun b j hj => r b j (by rintro rfl; revert hj; decide))

/-- The `maplen` stride, `0x100b934`–`0x100b950` and `0x100bad4`–`0x100badc`, then the table or
`decS`. -/
theorem decN {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b934#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hD : ∀ b, DF (m b) P M F K hb W F16 F8 AV FM U Rw) (hN : DN P hb W F16 F8 AV FM F U Rw)
    (h0 : ∀ b, v b 0#5 = P) (h2 : ∀ b, v b 2#5 = BitVec.setWidth 64 hb)
    (h4 : ∀ b, v b 4#5 = BitVec.setWidth 64 W)
    (h5 : ∀ b, v b 5#5 = gBase P W) (h7 : ∀ b, v b 7#5 = BitVec.setWidth 64 F8)
    (h8 : ∀ b, v b 8#5 = BitVec.ofNat 64 (F16.toNat / 64 % 64))
    (h19 : ∀ b, v b 19#5 = M)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 (hb.toNat % 32))
    (h9 : ∀ b, v b 9#5 = BitVec.ofNat 64 (F8.toNat % 32))
    (H : DecOut k s E SP m O Q P M hb F8 v) : TR k s S Q := by
  refine sLd hS hlt 0xa934 .W64 .X64 3 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64) (fun _ => F) rfl
    (fun b => by simp [(hS b).regs, h19]) (fun b => (hD b).az.cF) (fun b => by simp [(hD b).az.rF])
    (fun T hT => ?_)
  refine stF hT hlt 0xa938 (.logicalImm .W64 .ANDS .xzr (.gpr 3#5) 0xfffffffffffff000#64) 0x100b93c#64
    (fun _ => flog (F &&& 0xfffffffffffff000#64)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, flog]) (fun T hT => ?_)
  have hpg := Q812C.toNat_page F
  have r1 : ∀ b j, j ≠ 3 → upd (v b) 3 F j = v b j := fun b j a => upd_ne _ _ _ _ a
  by_cases hm0 : F.toNat / 4096 = 0
  · refine sBc hT hlt 0xa93c .EQ 0x1a4#64 0x100bae0#64 rfl
      (by rw [Q812C.c_eq_log, decide_eq_true (by apply BitVec.eq_of_toNat_eq; rw [hpg]; simp [hm0])]; rfl)
      (fun T hT => ?_)
    exact decTab hT hlt hD hN (fun b => (hD b).tab (Or.inr fun h => h.1 hm0)) (by simp [strN, hm0])
      (fun b => (r1 b 0#5 (by decide)).trans (h0 b)) (fun b => (r1 b 2#5 (by decide)).trans (h2 b))
      (fun b => (r1 b 5#5 (by decide)).trans (h5 b)) (fun b => (r1 b 8#5 (by decide)).trans (h8 b))
      (fun b => (r1 b 19#5 (by decide)).trans (h19 b)) (fun b => (r1 b 20#5 (by decide)).trans (h20 b))
      (fun b => (r1 b 9#5 (by decide)).trans (h9 b))
      (H.mono fun b j hj => r1 b j (by rintro rfl; revert hj; decide))
  · refine sBc hT hlt 0xa93c .EQ 0x1a4#64 0x100b940#64 rfl
      (by
        rw [Q812C.c_eq_log, decide_eq_false (by intro h0; rw [h0] at hpg; simp at hpg; omega)]; rfl)
      (fun T hT => ?_)
    have hW1 := hN.mp hm0
    have hFl := F.isLt
    have hWl := W.isLt
    refine stR hT hlt 0xa940 (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xfffffffffffff000#64)
      0x100b944#64 3 (fun _ => F &&& 0xfffffffffffff000#64) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
    refine stR hT hlt 0xa944 (.bitfield .W64 .UBFM (.gpr 6#5) (.gpr 3#5) 4 63) 0x100b948#64 6
      (fun _ => BitVec.ofNat 64 (F.toNat / 4096 * 256)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Q812C.and_page _ F.isLt]
        omega) (fun T hT => ?_)
    refine stR hT hlt 0xa948 (.addSubImm .W64 .SUB (.gpr 6#5) (.gpr 6#5) 0x001#12 false) 0x100b94c#64 6
      (fun _ => BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, Q812C.awc_m1]
        rw [Q812C.ofNat_sub1 _ (by omega) (by omega)]) (fun T hT => ?_)
    refine stF hT hlt 0xa94c (.addSubExt .W64 .SUBS .xzr (.gpr 6#5) (.gpr 4#5) .SXTW 0) 0x100b950#64
      (fun _ => fsub64 (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) (BitVec.setWidth 64 W)) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, fsub64, Q812C.se16, h4]) (fun T hT => ?_)
    refine sBc hT hlt 0xa950 .CS 0x184#64 0x100bad4#64 rfl
      (by
        rw [Q812C.c_cs64, decide_eq_true (by
          simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]; rfl)
      (fun T hT => ?_)
    refine stR hT hlt 0xaad4 (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 0x010#12 false) 0x100bad8#64 3
      (fun _ => BitVec.ofNat 64 (F.toNat / 4096 * 4096 - 16)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, Q812C.awc_m16]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_and, Q812C.and_page _ F.isLt]; omega)
      (fun T hT => ?_)
    refine stF hT hlt 0xaad8 (.logicalImm .W64 .ANDS .xzr (.gpr 7#5) 0x1f#64) 0x100badc#64
      (fun _ => flog (BitVec.setWidth 64 F8 &&& 0x1f#64)) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, flog, h7]) (fun T hT => ?_)
    have r : ∀ b j, j ≠ 3 → j ≠ 6 → upd (upd (upd (upd (upd (v b) 3 F) 3
        (F &&& 0xfffffffffffff000#64)) 6 (BitVec.ofNat 64 (F.toNat / 4096 * 256))) 6
        (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1))) 3 (BitVec.ofNat 64 (F.toNat / 4096 * 4096 - 16))
        j = v b j := fun b j a3 a6 => by
      rw [upd_ne _ _ _ _ a3, upd_ne _ _ _ _ a6, upd_ne _ _ _ _ a6, upd_ne _ _ _ _ a3, upd_ne _ _ _ _ a3]
    have hH := H.mono fun b j hj => r b j (by rintro rfl; revert hj; decide)
      (by rintro rfl; revert hj; decide)
    by_cases h8z : F8.toNat % 32 = 0
    · refine sBc hT hlt 0xaadc .EQ 0x14#64 0x100baf0#64 rfl
        (by
          rw [Q812C.c_eq_log, decide_eq_true (by
            have := Q812C.v1 F8; rw [show (0x1f#64 : BitVec 64) = 31#64 from rfl, this, h8z])]; rfl)
        (fun T hT => ?_)
      exact decS hT hlt hD hN (fun b => (r b 0#5 (by decide) (by decide)).trans (h0 b))
        (fun b => (r b 2#5 (by decide) (by decide)).trans (h2 b))
        (fun b => by simp only [upd]; refine (if_pos rfl).trans ?_; simp [strN, hm0, h8z])
        (fun b => (r b 5#5 (by decide) (by decide)).trans (h5 b))
        (fun b => (r b 19#5 (by decide) (by decide)).trans (h19 b))
        (fun b => (r b 20#5 (by decide) (by decide)).trans (h20 b))
        (fun b => (r b 9#5 (by decide) (by decide)).trans (h9 b)) hH
    · refine sBc hT hlt 0xaadc .EQ 0x14#64 0x100bae0#64 rfl
        (by
          rw [Q812C.c_eq_log, decide_eq_false (by
            intro h0; have := Q812C.v1 F8; rw [show (0x1f#64 : BitVec 64) = 31#64 from rfl, this] at h0
            have := congrArg BitVec.toNat h0; simp at this; omega)]; rfl)
        (fun T hT => ?_)
      exact decTab hT hlt hD hN (fun b => (hD b).tab (Or.inr fun h => h8z h.2)) (by simp [strN, h8z])
        (fun b => (r b 0#5 (by decide) (by decide)).trans (h0 b))
        (fun b => (r b 2#5 (by decide) (by decide)).trans (h2 b))
        (fun b => (r b 5#5 (by decide) (by decide)).trans (h5 b))
        (fun b => (r b 8#5 (by decide) (by decide)).trans (h8 b))
        (fun b => (r b 19#5 (by decide) (by decide)).trans (h19 b))
        (fun b => (r b 20#5 (by decide) (by decide)).trans (h20 b))
        (fun b => (r b 9#5 (by decide) (by decide)).trans (h9 b)) hH

/-- `get_meta` and the class checks, `0x100b7f8`–`0x100b934`, then `decN`. -/
theorem decG {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b7f8#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hD : ∀ b, DF (m b) P M F K hb W F16 F8 AV FM U Rw) (hN : DN P hb W F16 F8 AV FM F U Rw)
    (h0 : ∀ b, v b 0#5 = P)
    (H : DecOut k s E SP m O Q P M hb F8 v) : TR k s S Q := by
  have hA := fun b => (hD b).az
  refine sLd hS hlt 0xa7f8 .W32 .B8 3 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)
    (P + 0xfffffffffffffffc#64) (fun _ => 0#64) rfl (fun b => by simp [(hS b).regs, h0])
    (fun b => (hA b).c4) (fun b => by simp [(hA b).r4]) (fun T hT => ?_)
  refine sLd hT hlt 0xa7fc .W32 .B8 2 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
    (P + 0xfffffffffffffffd#64) (fun _ => BitVec.setWidth 64 hb) rfl
    (fun b => by simp [(hT b).regs, h0])
    (fun b => (hA b).c3) (fun b => by simp [(hA b).r3]) (fun T hT => ?_)
  refine sLd hT hlt 0xa800 .W32 .H16 4 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)
    (P + 0xfffffffffffffffe#64) (fun _ => BitVec.setWidth 64 W) rfl
    (fun b => by simp [(hT b).regs, h0])
    (fun b => (hA b).c2) (fun b => by simp [(hA b).r2]) (fun T hT => ?_)
  refine stR hT hlt 0xa804 (.logicalImm .W32 .AND (.gpr 20#5) (.gpr 2#5) 0x0000001f0000001f#64)
    0x100b808#64 20 (fun _ => BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine stJ hT hlt 0xa808 (.cbz .W32 false (.gpr 3#5) 0x28#64) 0x100b830#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine stR hT hlt 0xa830 (.bitfield .W32 .UBFM (.gpr 3#5) (.gpr 4#5) 28 27) 0x100b834#64 3
    (fun _ => BitVec.ofNat 64 (16 * W.toNat)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; rw [Q812C.v2])
    (fun T hT => ?_)
  refine stR hT hlt 0xa834 (.moveWide .W64 .MOVN (.gpr 5#5) 0xf#16 0) 0x100b838#64 5
    (fun _ => 0xfffffffffffffff0#64) rfl (fun b => by simp [(hT b).regs, (hT b).pc])
    (fun T hT => ?_)
  refine stR hT hlt 0xa838 (.addSubExt .W64 .SUB (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .SXTW 0)
    0x100b83c#64 3 (fun _ => 0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]; rw [Q812C.v3]) (fun T hT => ?_)
  refine stR hT hlt 0xa83c (.addSubShift .W64 .ADD (.gpr 6#5) (.gpr 0#5) (.gpr 3#5) .LSL 0)
    0x100b840#64 6 (fun _ => gBase P W) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add, gBase, h0]) (fun T hT => ?_)
  refine sLd hT hlt 0xa840 .W64 .X64 19 (.RegOffset (.gpr 0#5) (.gpr 3#5) .UXTX 0)
    (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) (fun _ => M) rfl
    (fun b => by simp [(hT b).regs, h0]) (fun b => (hA b).cG) (fun b => by simp [(hA b).rG])
    (fun T hT => ?_)
  refine sLd hT hlt 0xa844 .W64 .X64 5 (.Offset (.gpr 19#5) 0x10#64) (M + 0x10#64)
    (fun _ => gBase P W) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cM16)
    (fun b => by simp [(hA b).rM16, gBase]) (fun T hT => ?_)
  refine stF hT hlt 0xa848 (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 5#5) .LSL 0) 0x100b84c#64
    (fun _ => fsub64 (gBase P W) (gBase P W)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine sBc hT hlt 0xa84c .EQ 0x10#64 0x100b85c#64 rfl
    (by simp only [ConditionHolds, Q812C.fsub64_z, decide_true]; rfl) (fun T hT => ?_)
  refine sLd hT hlt 0xa85c .W32 .B8 7 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 F8) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cF8)
    (fun b => by simp [(hA b).rF8]) (fun T hT => ?_)
  refine stR hT hlt 0xa860 (.logicalImm .W32 .AND (.gpr 3#5) (.gpr 7#5) 0x0000001f0000001f#64)
    0x100b864#64 3 (fun _ => BitVec.ofNat 64 (F8.toNat % 32)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine stF hT hlt 0xa864 (.addSubShift .W32 .SUBS .xzr (.gpr 20#5) (.gpr 3#5) .LSL 0) 0x100b868#64
    (fun _ => fsub32 (BitVec.ofNat 64 (hb.toNat % 32)) (BitVec.ofNat 64 (F8.toNat % 32))) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
  refine stR hT hlt 0xa868 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 7#5) 0 4) 0x100b86c#64 9
    (fun _ => BitVec.ofNat 64 (F8.toNat % 32)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; rw [Q812C.v1])
    (fun T hT => ?_)
  have bi : (BitVec.ofNat 64 (hb.toNat % 32)).toNat < 2 ^ 31 := by simp; omega
  have bl : (BitVec.ofNat 64 (F8.toNat % 32)).toNat < 2 ^ 31 := by simp; omega
  have hli := hN.li
  refine sBc hT hlt 0xa86c .LE 0x10#64 0x100b87c#64 rfl
    (by rw [Q812C.c_le32 _ _ bi bl, decide_eq_true (by simp; omega)]; rfl) (fun T hT => ?_)
  have hi32 : hb.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  refine sLd hT hlt 0xa87c .W32 .W32 3 (.Offset (.gpr 19#5) 0x18#64) (M + 0x18#64)
    (fun _ => BitVec.setWidth 64 AV) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cAV)
    (fun b => by simp [(hA b).rAV]) (fun T hT => ?_)
  refine stR hT hlt 0xa880 (.dataProc2 .W32 .LSRV (.gpr 3#5) (.gpr 3#5) (.gpr 20#5)) 0x100b884#64 3
    (fun _ => BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 AV >>> (hb.toNat % 32))))
    rfl (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  have hav := hN.av
  have hfm := hN.fm
  refine stJ hT hlt 0xa884 (.tbz .W32 false (.gpr 3#5) 0 0x10#64) 0x100b894#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.lsb_shr _ _ hi32, hav]) (fun T hT => ?_)
  refine sLd hT hlt 0xa894 .W32 .W32 3 (.Offset (.gpr 19#5) 0x1c#64) (M + 0x1c#64)
    (fun _ => BitVec.setWidth 64 FM) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cFM)
    (fun b => by simp [(hA b).rFM]) (fun T hT => ?_)
  refine stR hT hlt 0xa898 (.dataProc2 .W32 .LSRV (.gpr 3#5) (.gpr 3#5) (.gpr 20#5)) 0x100b89c#64 3
    (fun _ => BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 FM >>> (hb.toNat % 32))))
    rfl (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine stJ hT hlt 0xa89c (.tbz .W32 false (.gpr 3#5) 0 0x10#64) 0x100b8ac#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.lsb_shr _ _ hi32, hfm]) (fun T hT => ?_)
  refine stR hT hlt 0xa8ac (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 19#5) 0xfffffffffffff000#64)
    0x100b8b0#64 3 (fun _ => M &&& 0xfffffffffffff000#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine stR hT hlt 0xa8b0 (.adr true (.gpr 6#5) 0x6000#64) 0x100b8b4#64 6
    (fun _ => 0x1011000#64) rfl (fun b => by rw [x_adrp _ _ _ rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine sLd hT hlt 0xa8b4 .W64 .X64 6 (.Offset (.gpr 6#5) 0x218#64) (0x1011000#64 + 0x218#64)
    (fun _ => K) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cK1)
    (fun b => by simp only [Q772.ldVal, Mem.readSized]; exact (hA b).rK1) (fun T hT => ?_)
  refine sLd hT hlt 0xa8b8 .W64 .X64 3 (.Offset (.gpr 3#5) 0#64) ((M &&& 0xfffffffffffff000#64) + 0#64)
    (fun _ => K) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cK2)
    (fun b => by simp only [Q772.ldVal, Mem.readSized]; exact (hA b).rK2) (fun T hT => ?_)
  refine stF hT hlt 0xa8bc (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 6#5) .LSL 0) 0x100b8c0#64
    (fun _ => fsub64 K K) rfl (fun b => by simp [(hT b).regs, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine sBc hT hlt 0xa8c0 .EQ 0x10#64 0x100b8d0#64 rfl
    (by simp only [ConditionHolds, Q812C.fsub64_z, decide_true]; rfl) (fun T hT => ?_)
  refine sLd hT hlt 0xa8d0 .W32 .H16 3 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 F16) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cF16)
    (fun b => by simp [(hA b).rF16]) (fun T hT => ?_)
  refine stR hT hlt 0xa8d4 (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 3#5) 6 11) 0x100b8d8#64 8
    (fun _ => BitVec.ofNat 64 (F16.toNat / 64 % 64)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; rw [Q812C.v_sc])
    (fun T hT => ?_)
  refine stF hT hlt 0xa8d8 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x2f#12 false) 0x100b8dc#64
    (fun _ => fsub32 (BitVec.ofNat 64 (F16.toNat / 64 % 64)) 47#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
  have bsc : (BitVec.ofNat 64 (F16.toNat / 64 % 64)).toNat < 2 ^ 31 := by simp; omega
  have b47 : (47#64 : BitVec 64).toNat < 2 ^ 31 := by decide
  rcases hN.sc with hsc | hsc
  · obtain ⟨hU1, hU2, hW1, hW2⟩ := hN.cls hsc
    have hU := fun b => (hD b).tab (Or.inl hsc)
    refine sBc hT hlt 0xa8dc .HI 0x40#64 0x100b8e0#64 rfl
      (by rw [Q812C.c_hi32 _ _ bsc b47, decide_eq_false (by simp; omega)]; rfl) (fun T hT => ?_)
    have hi31 : hb.toNat % 32 ≤ 31 := by omega
    refine stJ hT hlt 0xa8e0 .nop 0x100b8e4#64 rfl (fun b => by rw [x_nop, (hT b).pc]; rfl)
      (fun T hT => ?_)
    refine stR hT hlt 0xa8e4 (.adr false (.gpr 3#5) 0xffffffffffff4bf4#64) 0x100b8e8#64 3
      (fun _ => 0x10004d8#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT b).pc]; rfl) (fun T hT => ?_)
    refine sLd hT hlt 0xa8e8 .W32 .H16 3 (.RegOffset (.gpr 3#5) (.gpr 8#5) .SXTW 1)
      (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) (fun _ => BitVec.setWidth 64 U) rfl
      (fun b => by
        simp [(hT b).regs]; rw [Q812C.se32 _ (by omega)]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (hU b).2)
      (fun b => by simp [(hU b).1]) (fun T hT => ?_)
    refine stR hT hlt 0xa8ec (.dataProc3 .W32 .MADD (.gpr 6#5) (.gpr 20#5) (.gpr 3#5) .xzr) 0x100b8f0#64 6
      (fun _ => BitVec.ofNat 64 (hb.toNat % 32 * U.toNat)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc]
        rw [Q812C.mul_small _ _ (by have := Nat.mul_le_mul hi31 hU2; omega)]) (fun T hT => ?_)
    refine stF hT hlt 0xa8f0 (.addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 6#5) .LSL 0) 0x100b8f4#64
      (fun _ => fsub32 (BitVec.setWidth 64 W) (BitVec.ofNat 64 (hb.toNat % 32 * U.toNat))) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
    have bW : (BitVec.setWidth 64 W).toNat < 2 ^ 31 := by simp; have := W.isLt; omega
    have bI : (BitVec.ofNat 64 (hb.toNat % 32 * U.toNat)).toNat < 2 ^ 31 := by
      simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have bI2 : (BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat)).toNat < 2 ^ 31 := by
      simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine sBc hT hlt 0xa8f4 .GE 0x10#64 0x100b904#64 rfl
      (by rw [Q812C.c_ge32 _ _ bW bI, decide_eq_true (by simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]; rfl)
      (fun T hT => ?_)
    refine stR hT hlt 0xa904 (.addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 6#5) .LSL 0) 0x100b908#64 3
      (fun _ => BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, Q812C.awc32_add]
        rw [Q812C.add_small _ _ (by have := Nat.mul_le_mul hi31 hU2; omega)]) (fun T hT => ?_)
    refine stF hT hlt 0xa908 (.addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0) 0x100b90c#64
      (fun _ => fsub32 (BitVec.setWidth 64 W) (BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat))) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
    refine sBc hT hlt 0xa90c .LT 0x28#64 0x100b934#64 rfl
      (by rw [Q812C.c_lt32 _ _ bW bI2, decide_eq_true (by simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]; rfl)
      (fun T hT => ?_)
    exact decN hT hlt hD hN (fun b => by simp [h0]) (fun b => by simp) (fun b => by simp)
      (fun b => by simp) (fun b => by simp) (fun b => by simp) (fun b => by simp) (fun b => by simp)
      (fun b => by simp) (H.mono fun b j hj => by simp (disch := decide) only [upd_hi (hj := hj)])
  · refine sBc hT hlt 0xa8dc .HI 0x40#64 0x100b91c#64 rfl
      (by rw [Q812C.c_hi32 _ _ bsc b47, decide_eq_true (by simp; omega)]; rfl) (fun T hT => ?_)
    refine stR hT hlt 0xa91c (.logicalImm .W32 .AND (.gpr 3#5) (.gpr 3#5) 0x00000fc000000fc0#64)
      0x100b920#64 3 (fun _ => 4032#64) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, Q812Re.and_fc0 F16 hsc]) (fun T hT => ?_)
    refine stF hT hlt 0xa920 (.addSubImm .W32 .SUBS .xzr (.gpr 3#5) 0xfc0#12 false) 0x100b924#64
      (fun _ => fsub32 4032#64 4032#64) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
    refine sBc hT hlt 0xa924 .EQ 0x10#64 0x100b934#64 rfl
      (by rw [c_eq32 _ _ (by decide) (by decide)]; rfl) (fun T hT => ?_)
    exact decN hT hlt hD hN (fun b => by simp [h0]) (fun b => by simp) (fun b => by simp)
      (fun b => by simp) (fun b => by simp) (fun b => by simp) (fun b => by simp) (fun b => by simp)
      (fun b => by simp) (H.mono fun b j hj => by simp (disch := decide) only [upd_hi (hj := hj)])

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): from the decode to the fast path's epilogue or the slow path

`0x100b9d0`–`0x100ba64`: the masks `self = 1 << idx` and `all = (2 << last) - 1`, the header
stores `p[-3] = 0xff`, `p[-2..-1] = 0` (`vMem`), the double-free check, then either the fast path
(`freed ≠ 0`, `self + (avail | freed) ≠ all`, `need_locks = 0`: `freed_mask := self + freed`, on
to the epilogue `0x100ba50`) or the slow path at `0x100ba70`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Stores through a register -/

theorem x_st (u : State) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned u addr = true) (hea : evalAddrMode u addr = (ea, none))
    (hw : Q772.RwN u.mem ea sz.bytes) :
    execInstPure (.str sz rt addr) u =
      { u with mem := u.mem.writeSized sz ea (u.readReg64 rt), pc := u.pc + 4#64 } := by
  simp only [execInstPure, execStr, hal, hea, Q772.canWrite_rw hw, Bool.not_true,
    Bool.false_eq_true, if_false, CpuState.setMem, CpuState.advancePC]

theorem e_st (u u' : State) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hd : u.dit = true) (hal : checkAddrSPAligned u addr = true) (hea : (evalAddrMode u addr).1 = ea)
    (hw : Q772.RwN u.mem ea sz.bytes) :
    instEffects u u' (.str sz rt addr) = [.memWrite ea sz.bytes] := by
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase, hal, hea,
    Q772.canWrite_rw hw, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A store of `sz` bytes of `x b` at `ea`. -/
theorem sSt (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.str sz rt addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, Q772.RwN (m b) ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = x b)
    (hcode : ∀ b, Q772.Code ((m b).writeSized sz ea (x b)))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized sz ea (x b)) (v b) (ps b) (O b)) →
        TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hwS : ∀ b, Q772.RwN (S b).mem ea sz.bytes := fun b => by rw [(hS b).mem]; exact hw b
  refine stM hS hlt o _ (X + 4#64) SP (fun b => (m b).writeSized sz ea (x b)) [.memWrite ea sz.bytes]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) hcode h ha ho h4 hpv (fun e => by cases e)
  · rw [x_st (S b) sz rt addr ea (hal _) (hea b) (hwS b), hv b, (hS b).mem, (hS b).pc, ← (hS b).sp]
  · exact e_st _ _ sz rt addr ea (hS b).dit (hal _) (by rw [hea b]) (hwS b)

end

/-! ## Values -/

theorem fsub32_z' (x y : BitVec 64) :
    (fsub32 x y).z = decide (x.setWidth 32 = y.setWidth 32) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.setWidth 32 = y.setWidth 32
  · simp [h]; bv_omega
  · simp [h]; bv_omega

theorem ea3 (P : BitVec 64) : P + 0xfffffffffffffffd#64 = P - 3#64 := by bv_omega
theorem ea2 (P : BitVec 64) : P + 0xfffffffffffffffe#64 = P - 2#64 := by bv_omega

theorem rwN1 {m : Memory} {a : BitVec 64} (h : IsRw m a) : Q772.RwN m a 1 := by
  intro i hi
  have : i = 0 := by omega
  subst this; simpa using h

theorem rwN2 {m : Memory} {P : BitVec 64} (h2 : IsRw m (P - 2#64)) (h1 : IsRw m (P - 1#64)) :
    Q772.RwN m (P - 2#64) 2 := by
  intro i hi
  rcases i with _ | _ | i
  · simpa using h2
  · rw [show P - 2#64 + BitVec.ofNat 64 (0 + 1) = P - 1#64 by bv_omega]; exact h1
  · omega

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the run `0x100b9d0`–`0x100ba64`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem upd_hi' (v : BitVec 5 → BitVec 64) (d j : BitVec 5) (x : BitVec 64) (hd : d.toNat < 19)
    (hj : 19 ≤ j.toNat) : upd v d x j = v j :=
  upd_ne _ _ _ _ (by rintro rfl; omega)

theorem awc32_m1 (x : BitVec 32) : (AddWithCarry32 x 4294967294#32 true).fst = x - 1#32 := by
  unfold AddWithCarry32; simp; bv_omega

theorem awc32_add' (x y : BitVec 32) : (AddWithCarry32 x y false).fst = x + y := by
  unfold AddWithCarry32; simp; bv_omega

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}

theorem run9d0 {S : Bool → State} {w : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b9d0#64 SP (m b) (w b) none (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    {P M : BitVec 64} {idx last : Nat} {AV FM : BitVec 32}
    (hi : idx < 32) (hl : last < 32)
    (h0 : ∀ b, w b 0#5 = P) (h19 : ∀ b, w b 19#5 = M)
    (h20 : ∀ b, w b 20#5 = BitVec.ofNat 64 idx) (h9 : ∀ b, w b 9#5 = BitVec.ofNat 64 last)
    (hw3 : ∀ b, IsRw (m b) (P - 3#64)) (hw2 : ∀ b, IsRw (m b) (P - 2#64))
    (hw1 : ∀ b, IsRw (m b) (P - 1#64))
    (hAV : ∀ b, (vMem (m b) P).read32 (M + 0x18#64) = AV ∧
      (vMem (m b) P).canRead (M + 0x18#64) 4 = true)
    (hFM : ∀ b, (vMem (m b) P).read32 (M + 0x1c#64) = FM ∧
      (vMem (m b) P).canRead (M + 0x1c#64) 4 = true)
    (hlk : ∀ b, (vMem (m b) P).read8 (0x1010f78#64 + 3#64) = 0#8 ∧
      (vMem (m b) P).canRead (0x1010f78#64 + 3#64) 1 = true)
    (hdis : (1#32 <<< idx) &&& (AV ||| FM) = 0#32)
    (hwF : ∀ b, Q772.RwN (vMem (m b) P) (M + 0x1c#64) 4)
    (Hfast : FM ≠ 0#32 → (1#32 <<< idx) + (AV ||| FM) ≠ (2#32 <<< last) - 1#32 →
      ∀ T : Bool → State, (∀ b, ∃ u : BitVec 5 → BitVec 64,
        SV (E b) (T b) 0x100ba50#64 SP
          ((vMem (m b) P).write32 (M + 0x1c#64) ((1#32 <<< idx) + FM)) u none (O b) ∧
        u 0#5 = 0#64 ∧ ∀ j : BitVec 5, 19 ≤ j.toNat → u j = w b j) → TR k s T Q)
    (Hslow : (FM = 0#32 ∨ (1#32 <<< idx) + (AV ||| FM) = (2#32 <<< last) - 1#32) →
      ∀ T : Bool → State, (∀ b, ∃ u : BitVec 5 → BitVec 64,
        SV (E b) (T b) 0x100ba70#64 SP (vMem (m b) P) u none (O b) ∧
        ∀ j : BitVec 5, 19 ≤ j.toNat → u j = w b j) → TR k s T Q) :
    TR k s S Q := by
  refine stR hS hlt 0xa9d0 (.moveWide .W32 .MOVZ (.gpr 6#5) 0x0002#16 0) 0x100b9d4#64 6
    (fun _ => 2#64) rfl (fun b => by simp [(hS b).pc]) (fun T hT => ?_)
  refine stR hT hlt 0xa9d4 (.moveWide .W32 .MOVZ (.gpr 5#5) 0x0001#16 0) 0x100b9d8#64 5
    (fun _ => 1#64) rfl (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
  have ml : last % 32 = last := Nat.mod_eq_of_lt hl
  have mi : idx % 32 = idx := Nat.mod_eq_of_lt hi
  refine stR hT hlt 0xa9d8 (.dataProc2 .W32 .LSLV (.gpr 6#5) (.gpr 6#5) (.gpr 9#5)) 0x100b9dc#64 6
    (fun _ => BitVec.setWidth 64 (2#32 <<< last)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h9, ml]) (fun T hT => ?_)
  refine stR hT hlt 0xa9dc (.adr true (.gpr 7#5) 0x5000#64) 0x100b9e0#64 7
    (fun _ => 0x1010000#64) rfl (fun b => by simp [(hT b).pc]; done) (fun T hT => ?_)
  refine stR hT hlt 0xa9e0 (.addSubImm .W32 .SUB (.gpr 6#5) (.gpr 6#5) 0x001#12 false) 0x100b9e4#64 6
    (fun _ => BitVec.setWidth 64 ((2#32 <<< last) - 1#32)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc32_m1]; done) (fun T hT => ?_)
  refine stR hT hlt 0xa9e4 (.addSubImm .W64 .ADD (.gpr 7#5) (.gpr 7#5) 0xf78#12 false) 0x100b9e8#64 7
    (fun _ => 0x1010f78#64) rfl (fun b => by simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add]) (fun T hT => ?_)
  refine stR hT hlt 0xa9e8 (.moveWide .W32 .MOVN (.gpr 2#5) 0x0000#16 0) 0x100b9ec#64 2
    (fun _ => 0xffffffff#64) rfl (fun b => by simp [(hT b).pc, execMoveWide]; done) (fun T hT => ?_)
  refine stR hT hlt 0xa9ec (.dataProc2 .W32 .LSLV (.gpr 5#5) (.gpr 5#5) (.gpr 20#5)) 0x100b9f0#64 5
    (fun _ => BitVec.setWidth 64 (1#32 <<< idx)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h20, mi]; done) (fun T hT => ?_)
  -- the header stores
  refine sSt hT hlt 0xa9f0 .B8 (.gpr 2#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
    (P + 0xfffffffffffffffd#64) (fun _ => 0xffffffff#64) rfl (fun b => by simp [(hT b).regs, h0])
    (fun b => by rw [ea3]; exact rwN1 (hw3 b)) (fun b => by simp [(hT b).regs])
    (fun b => by rw [ea3]; exact Q772.code_write8 _ (hT b).code (hw3 b)) (fun T hT => ?_)
  have hw2' : ∀ b, IsRw ((m b).writeSized .B8 (P + 0xfffffffffffffffd#64) 0xffffffff#64) (P - 2#64) :=
    fun b => Q772.isRw_write8 _ _ _ _ (hw2 b)
  have hw1' : ∀ b, IsRw ((m b).writeSized .B8 (P + 0xfffffffffffffffd#64) 0xffffffff#64) (P - 1#64) :=
    fun b => Q772.isRw_write8 _ _ _ _ (hw1 b)
  refine sSt hT hlt 0xa9f4 .H16 .xzr (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)
    (P + 0xfffffffffffffffe#64) (fun _ => 0#64) rfl (fun b => by simp [(hT b).regs, h0])
    (fun b => by rw [ea2]; exact rwN2 (hw2' b) (hw1' b)) (fun b => rfl) (fun b => ?_) (fun T hT => ?_)
  · rw [ea2]
    show Q772.Code (Mem.write16 _ _ _)
    unfold Mem.write16
    rw [p20, p21]
    exact Q772.code_write8 _ (Q772.code_write8 _ (hT b).code (hw2' b)) (Q772.isRw_write8 _ _ _ _ (hw1' b))
  have eV : ∀ b, ((m b).writeSized .B8 (P + 0xfffffffffffffffd#64) 0xffffffff#64).writeSized .H16
      (P + 0xfffffffffffffffe#64) 0#64 = vMem (m b) P := fun b => by
    rw [ea3, ea2]; rfl
  have hV : ∀ b, SV (E b) (T b) 0x100b9f8#64 SP (vMem (m b) P) _ none (O b) := fun b =>
    (hT b).cast rfl rfl (eV b) (fun _ => rfl)
  clear hT
  -- the masks
  refine sLd hV hlt 0xa9f8 .W32 .W32 4 (.Offset (.gpr 19#5) 0x1c#64) (M + 0x1c#64)
    (fun _ => BitVec.setWidth 64 FM) rfl (fun b => by simp [(hV b).regs, h19])
    (fun b => (hFM b).2) (fun b => by simp [(hFM b).1]) (fun T hT => ?_)
  refine sLd hT hlt 0xa9fc .W32 .W32 0 (.Offset (.gpr 19#5) 0x18#64) (M + 0x18#64)
    (fun _ => BitVec.setWidth 64 AV) rfl (fun b => by simp [(hT b).regs, h19])
    (fun b => (hAV b).2) (fun b => by simp [(hAV b).1]) (fun T hT => ?_)
  refine stR hT hlt 0xaa00 (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .LSL 0)
    0x100ba04#64 0 (fun _ => BitVec.setWidth 64 (AV ||| FM)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]; done) (fun T hT => ?_)
  refine stF hT hlt 0xaa04 (.logicalShift .W32 .ANDS .xzr (.gpr 5#5) (.gpr 0#5) .LSL 0) 0x100ba08#64
    (fun _ => { n := (1#32 <<< idx).msb && (AV ||| FM).msb, z := (1#32 <<< idx) &&& (AV ||| FM) == 0#32 })
    rfl (fun b => by simp [(hT b).regs, (hT b).pc]; done) (fun T hT => ?_)
  refine sBc hT hlt 0xaa08 .EQ 0x10#64 0x100ba18#64 rfl (by simp [hdis]) (fun T hT => ?_)
  by_cases hF0 : FM = 0#32
  · refine stJ hT hlt 0xaa18 (.cbz .W32 false (.gpr 4#5) 0x58#64) 0x100ba70#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, hF0]) (fun T hT => ?_)
    refine Hslow (Or.inl hF0) T (fun b => ⟨_, (hT b).weak, fun j hj => ?_⟩)
    simp (disch := decide) only [upd_hi' (hj := hj)]
  refine stJ hT hlt 0xaa18 (.cbz .W32 false (.gpr 4#5) 0x58#64) 0x100ba1c#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, hF0]; intro h; exact hF0 (by bv_omega)) (fun T hT => ?_)
  refine stR hT hlt 0xaa1c (.addSubShift .W32 .ADD (.gpr 0#5) (.gpr 5#5) (.gpr 0#5) .LSL 0)
    0x100ba20#64 0 (fun _ => BitVec.setWidth 64 ((1#32 <<< idx) + (AV ||| FM))) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc32_add']; done) (fun T hT => ?_)
  refine stF hT hlt 0xaa20 (.addSubShift .W32 .SUBS .xzr (.gpr 0#5) (.gpr 6#5) .LSL 0) 0x100ba24#64
    (fun _ => fsub32 (BitVec.setWidth 64 ((1#32 <<< idx) + (AV ||| FM)))
      (BitVec.setWidth 64 ((2#32 <<< last) - 1#32))) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]; done) (fun T hT => ?_)
  by_cases hEq : (1#32 <<< idx) + (AV ||| FM) = (2#32 <<< last) - 1#32
  · refine sBc hT hlt 0xaa24 .EQ 0x4c#64 0x100ba70#64 rfl
      (by rw [show ConditionHolds .EQ _ = _ from fsub32_z' _ _]; simp [hEq]) (fun T hT => ?_)
    refine Hslow (Or.inr hEq) T (fun b => ⟨_, (hT b).weak, fun j hj => ?_⟩)
    simp (disch := decide) only [upd_hi' (hj := hj)]
  refine sBc hT hlt 0xaa24 .EQ 0x4c#64 0x100ba28#64 rfl
    (by rw [show ConditionHolds .EQ _ = _ from fsub32_z' _ _]; simp [hEq]) (fun T hT => ?_)
  refine sLd hT hlt 0xaa28 .W32 .B8 0 (.Offset (.gpr 7#5) 3#64) (0x1010f78#64 + 3#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT b).regs]) (fun b => (hlk b).2)
    (fun b => by have := (hlk b).1; simp at this; simp [this]) (fun T hT => ?_)
  refine stR hT hlt 0xaa2c (.addSubShift .W32 .ADD (.gpr 2#5) (.gpr 5#5) (.gpr 4#5) .LSL 0)
    0x100ba30#64 2 (fun _ => BitVec.setWidth 64 ((1#32 <<< idx) + FM)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc32_add']; done) (fun T hT => ?_)
  refine stF hT hlt 0xaa30 (.logicalImm .W32 .ANDS .xzr (.gpr 0#5) 0x000000ff000000ff#64) 0x100ba34#64
    (fun _ => { n := false, z := true }) rfl (fun b => by simp [(hT b).regs, (hT b).pc]; done)
    (fun T hT => ?_)
  refine sBc hT hlt 0xaa34 .EQ 0x2c#64 0x100ba60#64 rfl (by rfl) (fun T hT => ?_)
  refine sSt hT hlt 0xaa60 .W32 (.gpr 2#5) (.Offset (.gpr 19#5) 0x1c#64) (M + 0x1c#64)
    (fun _ => BitVec.setWidth 64 ((1#32 <<< idx) + FM)) rfl (fun b => by simp [(hT b).regs, h19])
    (fun b => hwF b) (fun b => by simp [(hT b).regs])
    (fun b => Q772.code_write32 _ (hV b).code (hwF b)) (fun T hT => ?_)
  refine stJ hT hlt 0xaa64 (.b 0xffffffffffffffec#64) 0x100ba50#64 rfl
    (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
  refine Hfast hF0 hEq T (fun b => ⟨_, ((hT b).cast rfl rfl ?_ (fun _ => rfl)).weak, by simp [upd],
    fun j hj => ?_⟩)
  · show Mem.write32 _ _ _ = _
    simp
  · simp (disch := decide) only [upd_hi' (hj := hj)]

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the entry checks and the prologue, `0x100b7d0`–`0x100b7f4`

`cbz x0` (not taken: `p ≠ 0`), `ands x5, x0, #0xf; b.eq` (taken: `p` is 16-aligned), then
`stp x29, x30, [sp, #-0x30]!; mov x29, sp; stp x19, x20, [sp, #0x10]; str x21, [sp, #0x20]`.
The first four instructions run at the entry stack pointer (`gst0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A jump at a stack pointer at most the entry's. -/
theorem gJ0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (Y : BitVec 64) (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pc := Y })
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst0 hS hle hra o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-- A register write with flags at a stack pointer at most the entry's. -/
theorem gRF0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) =
      { S b with regs := (S b).regs.write d (x b), pc := Y, pstate := p b })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst0 hS hle hra o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, fun j => by
    show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr]; unfold upd; split
    · rfl
    · exact H.regs j, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp, H.fpsr,
    H.excl, H.os, H.code⟩

/-- A store at a stack pointer at most the entry's. -/
theorem gM0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst0 hS hle hra o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- `stp x29, x30, [sp, #off]!` at the entry stack pointer. -/
theorem stpPre0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine gM0 hS hle hra o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

end

/-- The frame the prologue writes: `x29, x30` at `B`, `x19, x20` at `B + 0x10`, `x21` at
`B + 0x20`. -/
def pM (u : State) (B : BitVec 64) : Memory :=
  ((((u.mem.write64 B (u.regs.read 29)).write64 (B + 8#64) (u.regs.read 30)).write64 (B + 0x10#64)
    (u.regs.read 19)).write64 (B + 0x10#64 + 8#64) (u.regs.read 20)).write64 (B + 0x20#64)
    (u.regs.read 21)

/-- The registers after the prologue. -/
def pR (u : State) (B : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (fun j => u.regs.read j) 5#5 0#64) 29#5 B

theorem pR_hi (u : State) (B : BitVec 64) (j : BitVec 5) (hj : 21 ≤ j.toNat) (h29 : j ≠ 29#5) :
    pR u B j = u.regs.read j := by
  unfold pR upd
  rw [if_neg h29, if_neg (by rintro rfl; simp at hj)]

theorem pR_0 (u : State) (B : BitVec 64) : pR u B 0#5 = u.regs.read 0 := by
  unfold pR upd; simp

theorem win_rwN {B : BitVec 64} {m : Memory} (hB : 0x30 ≤ B.toNat)
    (hW : ∀ a, Win B 0x30 a → IsRw m a) (o : Nat) (ho : o + 8 ≤ 0x30) :
    Q772.RwN m (B + 0xffffffffffffffd0#64 + BitVec.ofNat 64 o) 8 := by
  have e : (B + 0xffffffffffffffd0#64).toNat = B.toNat - 0x30 :=
    toNat_subc B 0x30 hB (by decide) (by decide)
  exact win_rw hW (o := o) (by rw [toNat_addc _ o (by rw [e]; have := B.isLt; omega), e]) ho hB

/-- The entry checks and the prologue. -/
theorem entryRun {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop} {SP P : BitVec 64}
    (hc : ∀ b, Q772.Code (s b).mem) (hr : ∀ b, (s b).status = .Running) (hd : ∀ b, (s b).dit = true)
    (hpc : ∀ b, (s b).pc = 0x100b7d0#64) (hsp : ∀ b, (s b).sp = SP)
    (hal : SP.toNat % 16 = 0) (h48 : 0x30 ≤ SP.toNat)
    (hra : ∀ b (X : BitVec 64), 0x100b7d0 ≤ X.toNat → X.toNat < 0x100bb30 → X ≠ (s b).regs.read 30)
    (h0 : ∀ b, (s b).regs.read 0#5 = P) (hP : P ≠ 0#64) (hP16 : P &&& 0xf#64 = 0#64)
    (hW : ∀ b a, Win SP 0x30 a → IsRw (s b).mem a)
    (H : ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100b7f8#64 (SP + 0xffffffffffffffd0#64)
      (pM (s b) (SP + 0xffffffffffffffd0#64)) (pR (s b) (SP + 0xffffffffffffffd0#64)) none (s b).os) →
      TR k s T Q) :
    TR k s s Q := by
  have hS : ∀ b, SV (s b) (s b) 0x100b7d0#64 SP (s b).mem (fun j => (s b).regs.read j) none (s b).os :=
    fun b => by
      have := sv_entry (s b) (hc b) (hr b) (hd b)
      rw [hpc b, hsp b] at this; exact this
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  refine gJ0 hS hle (fun b => hra b _ (by decide) (by decide)) 0xa7d0
    (.cbz .W64 false (.gpr 0#5) 0x358#64) 0x100b7d4#64 rfl
    (fun b => by simp [(hS b).regs, (hS b).pc, h0 b, hP]) (fun T hT => ?_)
  refine gRF0 hT hle (fun b => hra b _ (by decide) (by decide)) 0xa7d4
    (.logicalImm .W64 .ANDS (.gpr 5#5) (.gpr 0#5) 0xf#64) 0x100b7d8#64 5 (fun _ => 0#64)
    (fun _ => { n := P.msb && (15#64 : BitVec 64).msb, z := true }) rfl
    (fun b => by
      have e : P &&& 15#64 = 0#64 := hP16
      simp [(hT b).regs, (hT b).pc, h0 b, e]; exact fun _ => by decide) (fun T hT' => ?_)
  clear hT
  refine gJ0 hT' hle (fun b => hra b _ (by decide) (by decide)) 0xa7d8 (.bCond .EQ 0x10#64)
    0x100b7e8#64 rfl (fun b => by simp [(hT' b).pc, (hT' b).fl _ rfl]) (fun T hT => ?_)
  clear hT'
  have hw0 := fun b => win_rwN h48 (hW b) 0 (by omega)
  have hw8 := fun b => win_rwN h48 (hW b) 8 (by omega)
  refine stpPre0 hT hle (fun b => hra b _ (by decide) (by decide)) hal 0xa7e8
    0xffffffffffffffd0#64 0x100b7ec#64 rfl (fun b => by simpa using hw0 b)
    (fun b => by simpa using hw8 b) (fun T hT' => ?_)
  clear hT
  have hlt : ∀ b, (SP + 0xffffffffffffffd0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hsp b, show (0xffffffffffffffd0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x30) from rfl,
      toNat_subc SP 0x30 h48 (by decide) (by decide)]; omega
  have hal' : (SP + 0xffffffffffffffd0#64).toNat % 16 = 0 := by
    rw [show (0xffffffffffffffd0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x30) from rfl,
      toNat_subc SP 0x30 h48 (by decide) (by decide)]; omega
  refine stR hT' hlt 0xa7ec (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100b7f0#64 29
    (fun _ => SP + 0xffffffffffffffd0#64) rfl
    (fun b => by rw [Q812W2.x_movsp]; simp [(hT' b).sp, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  have r16 := fun b => win_rwN h48 (hW b) 0x10 (by omega)
  have r24 := fun b => win_rwN h48 (hW b) 0x18 (by omega)
  have r32 := fun b => win_rwN h48 (hW b) 0x20 (by omega)
  refine stStp hT hlt hal' 0xa7f0 19 20 0x10#64 0x100b7f4#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (by simpa using r16 b)))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (by
      rw [BitVec.add_assoc]; simpa [BitVec.add_assoc] using r24 b)))
    (fun T hT' => ?_)
  clear hT
  refine stStr hT' hlt hal' 0xa7f4 21 0x20#64 0x100b7f8#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
      (Q772.rwN_write64 _ _ (by simpa using r32 b))))) (fun T hT => ?_)
  clear hT'
  refine H T (fun b => ((hT b).cast rfl rfl ?_ (fun j => ?_)).weak)
  · unfold pM; simp [upd]
  · unfold pR; simp [upd]

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the decoded view of the block, tied to the pure state

`run1F`: `ReallocM.run1` for a given witness `st` of `MInv_v3`, naming the group `g` and slot `idx`
of the block: `meta = g.metaAddr`, the masks `g.availMask`, `g.freedMask`, the header byte's
`idx` and the flags byte's `last_idx`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CF4

open Q812CF

open Q812Re

theorem run1F {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s : State}
    (hv : MV env L R b n t st rs s) (hld : ImageLoaded s) {i : Nat} {e : BitVec 64 × Nat}
    (he : blockAt L i = some e) :
    ∃ g idx aid off, VS st g idx aid e.2 off ∧ g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1 ∧
      ∃ (F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (U : BitVec 16)
        (Rw : BitVec 32), DR env L s.mem e.1 e.2 g.metaAddr F K hb W F16 F8 g.availMask g.freedMask U Rw ∧
        hb.toNat % 32 = idx ∧ F8.toNat % 32 = g.lastIdx := by
  obtain ⟨hsi, -, -, hrep, hsep, habs, -⟩ := hv
  have hmem : e ∈ L := List.mem_of_getElem? he
  obtain ⟨g, hg0, idx, hidx0, aid, req, off, hs0, he'⟩ :=
    mem_userBlocks ((List.Perm.mem_iff habs).1 hmem)
  have S : Q812Re.Slot st e g idx aid off := ⟨hg0, hidx0, by rw [hs0, he'], by rw [he']⟩
  have hg := S.hg
  have hidx := S.hidx
  have hs := S.hs
  have A := Q812C.azf_of hsi hrep hg hidx hs
  have N := Q812C.azn_of hsi hrep hg hidx hs
  have hpub := Q812C.rs_pub hsi hsep habs hg hidx hs
  rw [S.hp] at N hpub
  have hAZ := A.az
  rw [S.hp] at hAZ
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, _, _, _, hli32, _, _, h9, h10, _, h12, _, _, h15, _, h17, _⟩ := hwf
  have hsm := Q812C.stride_mod g
  have hoff : 16 * off + e.2 + 4 ≤ g.stride := hsl.2.2.2.1
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  rw [S.hp] at hP
  have hfl : (Q812C.zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := A.fl
  have hscv : g.sc % 64 = g.sc := by rcases h9 with h | h <;> unfold MMAP_SC at * <;> omega
  have hmp : (Q812C.zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hF8 : (Q812C.zF8 g).toNat = (Q812C.zF g).toNat % 256 := N.hF8
  have hli8 : (Q812C.zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hsc : (Q812C.zF16 g).toNat / 64 % 64 = g.sc := N.sc
  have hU : (Q812C.zU g).toNat = sizeClassUnits g.sc := by
    unfold Q812C.zU; simp; rcases h9 with h | h
    · have := (Q812C.units_le _ h).2; omega
    · unfold MMAP_SC at h; rw [h]; decide
  -- the stride
  have hstr : strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) = g.stride := by
    unfold strN; rw [hmp, hli8, hU]
    unfold GroupDesc.stride groupStride
    rcases h9 with h | h
    · rw [if_pos h]
      by_cases hc : g.mapPages ≠ 0 ∧ g.lastIdx = 0
      · rw [if_pos hc, if_pos (by simp; omega)]
      · rw [if_neg hc, if_neg (by simp; omega)]; unfold sizeClassStride UNIT; omega
    · have := h10 h
      unfold MMAP_SC at h
      rw [if_pos (by omega), if_neg (by omega)]
  -- the header byte
  obtain ⟨r, hr⟩ : ∃ r, r = (g.stride - 4) - (16 * off + e.2) := ⟨_, rfl⟩
  have hhb : (Q812C.zHb g idx e.2 off).toNat = idx + 32 * ibHdrTag5 r := by
    rw [hr]; exact hb_toNat _ _ (by omega)
  have hhb32 : (Q812C.zHb g idx e.2 off).toNat % 32 = idx := by rw [hhb]; omega
  have hr32 : r < 2 ^ 32 := by
    rcases h9 with h | h
    · obtain ⟨_, _, _, h28⟩ := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have := h28 g hg h; omega
    · have := hsl.2.2.2.2.2 h
      have h10' := h10 h
      have hst : g.stride = g.mapPages * 4096 - 16 := by
        unfold GroupDesc.stride groupStride; unfold MMAP_SC at h; rw [if_neg (by omega)]
      omega
  have hres : resN (Q812C.zHb g idx e.2 off) (BitVec.ofNat 32 r) = r := by
    unfold resN
    by_cases h4 : r ≤ 4
    · rw [if_pos (by rw [hhb, tag_le4 h4]; omega), hhb, tag_le4 h4]; omega
    · rw [if_neg (by rw [hhb, tag_ge5 (by omega)]; omega)]; simp; omega
  -- the slot's addresses
  have hga := Q812C.ga_eq hsi hg hidx hs
  rw [S.hp] at hga
  have hsA : sAddr e.1 (Q812C.zW g idx off) (Q812C.zHb g idx e.2 off) (Q812C.zF g) (Q812C.zF8 g)
      (Q812C.zU g) = g.slotAddr idx := by
    unfold sAddr gBase
    rw [show (16 * (Q812C.zW g idx off).toNat) = 16 * (Q812C.zW g idx off).toNat from rfl, hga,
      hhb32, hstr, ← BitVec.ofNat_mul]
    unfold GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have heA : eAddr e.1 (Q812C.zW g idx off) (Q812C.zHb g idx e.2 off) (Q812C.zF g) (Q812C.zF8 g)
      (Q812C.zU g) = g.slotEndAddr idx := by
    unfold eAddr; rw [hsA, hstr]
    unfold GroupDesc.slotAddr GroupDesc.slotEndAddr
    rw [add_ofNat_add, Nat.succ_mul]
    congr 2; omega
  have hEnd : g.slotEndAddr idx = e.1 + BitVec.ofNat 64 e.2 + BitVec.ofNat 64 r := by
    rw [← S.hp, add_ofNat_add, add_ofNat_add]
    unfold GroupDesc.slotAddr GroupDesc.slotEndAddr
    rw [add_ofNat_add, Nat.succ_mul]
    congr 2; omega
  have hpE : e.1 + BitVec.ofNat 64 e.2 = g.slotAddr idx + BitVec.ofNat 64 (16 * off + e.2) := by
    rw [← S.hp, add_ofNat_add]
  have hend : g.slotEndAddr idx - BitVec.ofNat 64 r = e.1 + BitVec.ofNat 64 e.2 := by
    rw [hEnd, BitVec.add_sub_cancel]
  -- the slot's bytes
  have hgr := hrep.2.2.2.1
  have hsr := (hgr g hg).2.2.2.2.2.2.2.2.2.2.1 idx hidx
  rw [hs] at hsr
  have hsuf : SlotSuffixRep s.mem (e.1 + BitVec.ofNat 64 e.2) (g.slotEndAddr idx) r := by
    rw [hpE, hr]; exact hsr.2
  have hz2 := z2_of hsi hgr _ g hg rfl idx hidx
  have hz1 : BytesAt s.mem (e.1 + BitVec.ofNat 64 e.2) [0#8] := by
    by_cases h0 : r = 0
    · have : g.slotEndAddr idx = e.1 + BitVec.ofNat 64 e.2 := by
        rw [hEnd, h0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [← this]; exact hz2
    · exact suffix0 hsuf (by omega) hEnd
  refine ⟨g, idx, aid, off, ⟨hsi, hg, hidx, hs⟩, S.hp, Q812C.zF g, st.secret,
    Q812C.zHb g idx e.2 off, Q812C.zW g idx off,
    Q812C.zF16 g, Q812C.zF8 g, Q812C.zU g, BitVec.ofNat 32 r,
    ⟨⟨hAZ, ?_, ?_, ?_, ?_⟩, ⟨N.hli, N.hav, N.hfm, N.hsc, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hpub⟩,
    hhb32, hli8⟩
  · -- tab
    intro h
    have h48 : g.sc < 48 := by
      rcases h with h | h
      · omega
      · rcases h9 with h9 | h9
        · exact h9
        · exfalso; apply h; have := h10 h9; rw [hmp, hli8]; omega
    rw [hsc]
    exact Q812C.table_read (Q812C.roData_of_loaded hld) h48
  · -- rw
    intro h
    have h5 : 5 ≤ r := by
      by_cases h4 : r ≤ 4
      · rw [hhb, tag_le4 h4] at h; omega
      · omega
    have hb5 := suffix5 hsuf h5
    rw [heA]
    have e4 := a_m4 (g.slotEndAddr idx)
    have e5 := a_m5 (g.slotEndAddr idx)
    have hw := Q812C.u32_read (Q812C.bytesAt_drop hb5 1)
    have hz := Q812C.u8_read hb5
    rw [e4, e5]
    exact ⟨hw.1, hw.2, hz.1, hz.2⟩
  · -- z1
    rw [heA, hres, hend]
    exact Q812C.u8_read hz1
  · -- z2
    rw [heA]
    exact Q812C.u8_read hz2
  · -- cls
    intro h; have := N.hB h; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  · -- mp
    intro h
    rcases N.hsc with h' | h'
    · exact (N.hB h').2.2.2.2 (by omega)
    · exact (N.hA63 h').2
  · -- str
    rw [hstr]; omega
  · -- r5
    intro h
    have h5 : 5 ≤ r := by
      by_cases h4 : r ≤ 4
      · rw [hhb, tag_le4 h4] at h; omega
      · omega
    rw [hhb, tag_ge5 h5]
    refine ⟨by omega, ?_⟩
    simp; omega
  · -- res
    rw [hres, heA, hEnd]
    have hb48 := F.bound
    have hfp := F.fp
    have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    have e' : e.1 + BitVec.ofNat 64 e.2 + BitVec.ofNat 64 r - e.1 = BitVec.ofNat 64 (e.2 + r) := by
      rw [add_ofNat_add]; exact add_sub_left' _ _
    rw [e', BitVec.toNat_ofNat]
    omega
  · -- hend
    rw [heA, hres, hend]
  · -- rwN
    rw [hres]; simp; omega
  · -- uU
    rw [hsc]; rfl

/-! ## Both runs -/

/-! ## `MV` across frames and runs -/

theorem mv_l2 {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s : State} (h : MV env L R b n t st rs s) :
    StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MBody env L st rs [] s ∧
      MAcct L R b n t st rs s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, x1, x2, x3, x4, x5⟩ := h
  exact ⟨h1, h2, h3, ⟨h4, h5, h6, h7, h8, x1, x2, x3, x4, x5, Q812L2.flightOk_nil st, h10, h11⟩, h9⟩

theorem mv_of_l2 {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s : State} (h1 : StateInv st) (h2 : MExtraInv st)
    (h3 : NoEmptyTrimmed st) (hb : MBody env L st rs [] s) (ha : MAcct L R b n t st rs s) :
    MV env L R b n t st rs s := by
  obtain ⟨h4, h5, h6, h7, h8, x1, x2, x3, x4, x5, -, h10, h11⟩ := hb
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, ha, h10, h11, x1, x2, x3, x4, x5⟩

theorem mv_frame {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s s' : State} (h : MV env L R b n t st rs s)
    (hF : HeapFrame env L s s') : MV env L R b n t st rs s' := by
  obtain ⟨h1, h2, h3, hb, ha⟩ := mv_l2 h
  exact mv_of_l2 h1 h2 h3 (Q812L2.mbody_frame h1 hb hF) (Q812L2.macct_frame ha hF)

theorem mv_lowEq {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {S : Arm64Ct.Secrets} {s₁ s₂ : State}
    (hS : ∀ a, S.mem a → InLive L a ∨ env.others a) (hlow : Arm64Ct.LowEq S s₁ s₂)
    (h : MV env L R b n t st rs s₁) : MV env L R b n t st rs s₂ :=
  mv_frame h (Q812L2.heapFrame_of_lowEq hS hlow)

/-! ## The decode in both runs -/

theorem decBoth {env : HeapEnv} {L : Live} {R b₀ n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {u : Bool → State}
    (hv : ∀ b, MV env L R b₀ n t st rs (u b)) (hld : ∀ b, ImageLoaded (u b)) {i : Nat}
    {e : BitVec 64 × Nat} (he : blockAt L i = some e)
    (hp : ∀ a, (u true).mem.perm a = (u false).mem.perm a)
    (hvm : ∀ a, (u true).mem.vmMeta a = (u false).mem.vmMeta a)
    (hrd : ∀ a, (¬ InLive L a ∧ ¬ env.others a) ∨ InImage a →
      (u true).mem.read8 a = (u false).mem.read8 a) :
    ∃ g idx aid off, VS st g idx aid e.2 off ∧ g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1 ∧
      ∃ (F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (U : BitVec 16)
        (Rw : BitVec 32),
        (∀ b, DF (u b).mem e.1 g.metaAddr F K hb W F16 F8 g.availMask g.freedMask U Rw) ∧
        DN e.1 hb W F16 F8 g.availMask g.freedMask F U Rw ∧
        hb.toNat % 32 = idx ∧ F8.toNat % 32 = g.lastIdx := by
  obtain ⟨g, idx, aid, off, V, hP, F, K, hb, W, F16, F8, U, Rw, D, h1, h2⟩ := run1F (hv false) (hld false) he
  obtain ⟨g', idx', aid', off', -, -, F', K', hb', W', F16', F8', U', Rw', D', -, -⟩ :=
    run1F (hv true) (hld true) he
  have hAt := D.df.az.transfer (m' := (u true).mem) hp hvm (fun a ha => hrd a (D.pub a ha))
  obtain ⟨eM, eF, eK, ehb, eW, eF16, eF8, eAV, eFM⟩ := AZ.uniq_all hAt D'.df.az
  subst eF eK ehb eW eF16 eF8
  have eU : U = U' := D.uU.trans D'.uU.symm
  subst eU
  have eR : resN hb Rw = resN hb Rw' := by
    have h1 := sub_inj _ _ _ (D.hend.trans D'.hend.symm)
    have h2 := congrArg BitVec.toNat h1
    have := resN_lt hb Rw
    have := resN_lt hb Rw'
    simp only [BitVec.toNat_ofNat] at h2
    omega
  have eRw : Rw = Rw' := BitVec.eq_of_toNat_eq (by rw [D.rwN, D'.rwN, eR])
  subst eRw
  have D'' := D'.df
  rw [← eM, ← eAV, ← eFM] at D''
  refine ⟨g, idx, aid, off, V, hP, F, K, hb, W, F16, F8, U, Rw, fun b => ?_, D.dn, h1, h2⟩
  cases b
  · exact D.df
  · exact D''

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the epilogue, the frame's reads, and memories of the two runs

* `pM_rd`: the five saved registers read back from the prologue's frame;
* `ML`: two memories agree outside `A`; kept by equal writes and by any writes inside `A`;
* `epiRun`: `ldp x19, x20, [sp, #0x10]; ldr x21, [sp, #0x20]; ldp x29, x30, [sp], #0x30; ret`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## The frame -/

theorem pM_rd (u : State) (B : BitVec 64) :
    (pM u B).read64 B = u.regs.read 29 ∧ (pM u B).read64 (B + 8#64) = u.regs.read 30 ∧
    (pM u B).read64 (B + 0x10#64) = u.regs.read 19 ∧
    (pM u B).read64 (B + 0x10#64 + 8#64) = u.regs.read 20 ∧
    (pM u B).read64 (B + 0x20#64) = u.regs.read 21 := by
  unfold pM
  refine ⟨?_, ?_, ?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

/-- The prologue only writes its frame. -/
theorem pM_wrote {u : State} {B : BitVec 64} (hB : 0x30 ≤ (B + 0x30#64).toNat)
    (hW : ∀ a, Win (B + 0x30#64) 0x30 a → IsRw u.mem a) (hB' : B + 0x30#64 + 0xffffffffffffffd0#64 = B) :
    Q772.Wrote (Win (B + 0x30#64) 0x30) u.mem (pM u B) := by
  have r : ∀ o, o + 8 ≤ 0x30 → Q772.RwN u.mem (B + BitVec.ofNat 64 o) 8 := fun o ho => by
    have := win_rwN hB hW o ho; rwa [hB'] at this
  have e : (B + 0x30#64 + 0xffffffffffffffd0#64).toNat = (B + 0x30#64).toNat - 0x30 :=
    toNat_subc _ 0x30 hB (by decide) (by decide)
  rw [hB'] at e
  have st : ∀ o, o + 8 ≤ 0x30 → Q772.InSet (Win (B + 0x30#64) 0x30) (B + BitVec.ofNat 64 o) 8 :=
    fun o ho => win_set (by rw [toNat_addc _ o (by have := (B + 0x30#64).isLt; omega), e]) ho hB
  have w1 := Q772.Wrote.w64 (u.regs.read 29) (by simpa using st 0 (by omega)) (by simpa using r 0 (by omega))
  have w2 := w1.trans (Q772.Wrote.w64 (u.regs.read 30) (st 8 (by omega)) (w1.rwN (r 8 (by omega))))
  have w3 := w2.trans (Q772.Wrote.w64 (u.regs.read 19) (st 0x10 (by omega))
    (w2.rwN (r 0x10 (by omega))))
  have e18 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 0x18 := by bv_omega
  have w4 := w3.trans (Q772.Wrote.w64 (a := B + 0x10#64 + 8#64) (u.regs.read 20)
    (by rw [e18]; exact st 0x18 (by omega)) (by rw [e18]; exact w3.rwN (r 0x18 (by omega))))
  have w5 := w4.trans (Q772.Wrote.w64 (u.regs.read 21) (st 0x20 (by omega))
    (w4.rwN (r 0x20 (by omega))))
  exact w5

/-! ## Two runs' memories -/

/-- `m₁` and `m₂` agree outside `A`. -/
def ML (A : BitVec 64 → Prop) (m₁ m₂ : Memory) : Prop := ∀ a, ¬ A a → m₁.read8 a = m₂.read8 a

section
variable {A : BitVec 64 → Prop} {m₁ m₂ : Memory}

theorem ML.w8 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 8) : ML A (m₁.write8 x v) (m₂.write8 x v) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rfl
  · exact h a ha

theorem ML.w8in (h : ML A m₁ m₂) {x : BitVec 64} (hx : A x) (v₁ v₂ : BitVec 8) :
    ML A (m₁.write8 x v₁) (m₂.write8 x v₂) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rename_i e; exact absurd (e ▸ hx) ha
  · exact h a ha

theorem ML.w16 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 16) :
    ML A (m₁.write16 x v) (m₂.write16 x v) := by
  unfold Mem.write16; exact (h.w8 _ _).w8 _ _

theorem ML.w32 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 32) :
    ML A (m₁.write32 x v) (m₂.write32 x v) := by
  unfold Mem.write32; exact (((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ML.w64in (h : ML A m₁ m₂) {x : BitVec 64} (hx : Q772.InSet A x 8) (v₁ v₂ : BitVec 64) :
    ML A (m₁.write64 x v₁) (m₂.write64 x v₂) := by
  unfold Mem.write64
  exact (((((((h.w8in (hx 0 (by omega)) _ _).w8in (hx 1 (by omega)) _ _).w8in (hx 2 (by omega)) _ _).w8in
    (hx 3 (by omega)) _ _).w8in (hx 4 (by omega)) _ _).w8in (hx 5 (by omega)) _ _).w8in
    (hx 6 (by omega)) _ _).w8in (hx 7 (by omega)) _ _

end

/-- The prologues of two runs agree outside their frame. -/
theorem pM_ML {u₁ u₂ : State} {B : BitVec 64} {A : BitVec 64 → Prop}
    (h : ML A u₁.mem u₂.mem) (hA : ∀ o, o + 8 ≤ 0x30 → Q772.InSet A (B + BitVec.ofNat 64 o) 8) :
    ML A (pM u₁ B) (pM u₂ B) := by
  unfold pM
  have e18 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 0x18 := by bv_omega
  refine ((((h.w64in (by simpa using hA 0 (by omega)) _ _).w64in (hA 8 (by omega)) _ _).w64in
    (hA 0x10 (by omega)) _ _).w64in (by rw [e18]; exact hA 0x18 (by omega)) _ _).w64in
    (hA 0x20 (by omega)) _ _

/-! ## The epilogue -/

/-- `0x100ba50`–`0x100ba5c`: the restores and the return to `Y`. -/
theorem epiRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B SP Y : BitVec 64} {m : Bool → Memory} {u : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100ba50#64 B (m b) (u b) none (O b))
    (hB : B + 0x30#64 = SP) (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hsp : ∀ b, (s b).sp = SP)
    (hal : B.toNat % 16 = 0) (hra : ∀ b, 0x100ba5c#64 ≠ (s b).regs.read 30)
    (hr : ∀ b o, o + 8 ≤ 0x30 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (hY : ∀ b, (m b).read64 (B + 8#64) = Y)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b)
      (upd (upd (upd (upd (upd (u b) 19#5 ((m b).read64 (B + 0x10#64))) 20#5
        ((m b).read64 (B + 0x10#64 + 8#64))) 21#5 ((m b).read64 (B + 0x20#64))) 29#5
        ((m b).read64 B)) 30#5 Y) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have e18 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 0x18 := by bv_omega
  refine stLdp hS hlt hal 0xaa50 19 20 0x10#64 0x100ba54#64 rfl (fun b => hr b 0x10 (by omega))
    (fun b => by rw [e18]; exact hr b 0x18 (by omega)) (fun T hT => ?_)
  refine stLdrSp hT hlt hal 0xaa54 21 0x20#64 0x100ba58#64 rfl (fun b => hr b 0x20 (by omega))
    (fun T hT' => ?_)
  clear hT
  refine stLdpPost hT' hlt hal 0xaa58 0x30#64 0x100ba5c#64 rfl (fun b => by simpa using hr b 0 (by omega))
    (fun b => hr b 8 (by omega)) (fun T hT => ?_)
  clear hT'
  rw [hB] at hT
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  refine gst0 hT hle hra 0xaa5c (.ret (.gpr 30#5)) [] (fun b => { T b with pc := Y }) rfl
    (fun b => by rw [x_ret, (hT b).regs]; simp [upd, hY b])
    (fun b => Q812W2.e_nil _ _ _ (hT b).dit rfl rfl) Q772.clean_nil (H _ (fun b => ?_))
  have h := hT b
  refine ⟨rfl, h.sp, h.mem, fun j => ?_, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩
  show (T b).regs.read j = _
  rw [h.regs j]
  unfold upd
  by_cases hj : j = 30#5 <;> simp [hj, hY b]

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the call's context and its stop

* `FC`: what both runs have at the entry (`ctCallOut_of_treach`'s hypotheses, `MInv_v3`'s body and `AvailNotLazy` with the
  run-1 witnesses `st rs` in both runs (`l2_lowEq`), the block `e`);
* `QF`: the stop condition `ctCallOut_of_treach` asks;
* `finalQ`: `QF` at a return whose memory differs from the entry's only in writable, non-image
  bytes `A` of the call's footprint, with the same bytes outside the output secrets in both runs.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

/-- `MV` with `AvailNotLazy` for the same witnesses gives `MInv_v4`. -/
theorem MV.minv4 {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s : State} (h : MV env L R b n t st rs s)
    (hy : AvailNotLazy s st) : MInv_v4 env L R b n t s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hy⟩

/-- Free's postcondition. -/
def FPost (env : HeapEnv) (p : HeapArgs) (s₀ s : State) : Prop :=
  ∃ e, blockAt p.L p.idx = some e ∧
    HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
    MInv_v4 env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
      (p.t + mapByteCost e.2) s

/-- The stop condition. -/
def QF (env : HeapEnv) (p : HeapArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
    ∃ _ : Unit, Arm64Ct.LowEq (heapSecOut p (s false)) (S' false) (S' true) ∧
      ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ FPost env p (s b) (S' b)

/-- The entry context. -/
structure FC (env : HeapEnv) (p : HeapArgs) (s : Bool → State) (e : BitVec 64 × Nat)
    (st : MallocngState) (rs : List (BitVec 64 × Nat)) : Prop where
  pc : ∀ b, (s b).pc = 0x100b7d0#64
  run : ∀ b, (s b).status = .Running
  ld : ∀ b, ImageLoaded (s b)
  eok : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  al : ∀ b, (s b).sp.toNat % 16 = 0
  ra : ∀ b, (s b).regs.read 30 ∈ returnSites freeAddr ++ [0x100cfb0#64]
  mv : ∀ b, MV env p.L p.R p.b p.n p.t st rs (s b)
  anl : ∀ b, AvailNotLazy (s b) st
  secm : ∀ a, p.sec.mem a → InLive p.L a ∨ env.others a
  sec0 : ¬ p.sec.regs 0
  sec30 : ¬ p.sec.regs 30
  stk : ∀ b, StackOk p.stackLo (heapStackNeed - 256) (s b)
  oth : ∀ b a, stackBelow p.stackLo (s b).sp a → env.others a
  he : blockAt p.L p.idx = some e
  h0 : ∀ b, (s b).regs.read 0 = e.1
  nsec : ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a
  low : Arm64Ct.LowEq p.sec (s false) (s true)

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)}

theorem FC.sp (c : FC env p s e st rs) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

theorem FC.x30 (c : FC env p s e st rs) (b : Bool) : (s b).regs.read 30 = (s false).regs.read 30 := by
  cases b
  · rfl
  · exact (c.low.1 30 c.sec30).symm

/-- `QF` at a return. -/
theorem finalQ (c : FC env p s e st rs) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {A : Bool → BitVec 64 → Prop}
    (hT : ∀ b, Q812L2.SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (s b).os)
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : r false 0#5 = r true 0#5)
    (hW : ∀ b, Q772.Wrote (A b) (s b).mem (M b))
    (hA : ∀ b a, A b a → HeapCallFp env p.L p.stackLo (s b) (InRange e.1 e.2) a ∧ ¬ InImage a ∧
      IsRw (s b).mem a)
    (hML : ML (heapSecOut p (s false)).mem (M false) (M true))
    (hInv : ∀ b, MInv_v4 env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2)
      (p.n + mapCountCost e.2) (p.t + mapByteCost e.2) (T b)) :
    QF env p s T := by
  have hW' : ∀ b, Q772.Wrote (A b) (s b).mem (T b).mem := fun b => by rw [(hT b).mem]; exact hW b
  have hld : ∀ b, ImageLoaded (T b) := fun b =>
    Q812W2.imageLoaded_of (c.ld b) (hW' b) (fun x hx => ⟨(hA b x hx).2.2, (hA b x hx).2.1⟩)
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  refine ⟨fun b => Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩, hld false, hld true, (), ?_,
    fun b => ?_⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [heapSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h19 : 19 ≤ i.toNat
      · rw [hr false i h19, hr true i h19]; exact lr i hi.1
      · have : i = 0#5 := hi.2 (by omega)
        subst this; exact hr0
    · rw [(hT false).vregs, (hT true).vregs]
      simp only [heapSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      exact lvl i hi.1
    · rw [(hW' false).perm, (hW' true).perm]; exact lp a
    · rw [(hW' false).vm, (hW' true).vm]; exact lv a
    · rw [(hT false).mem, (hT true).mem]; exact hML a ha
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 c.sec30
    · rw [(hT false).tp, (hT true).tp]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact lex
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact los
  · have h := hT b
    refine ⟨⟨h.tp, fun a ha => ⟨(hW' b).perm a, (hW' b).vm a⟩, fun a ha => (hW' b).rd a
        (fun hA' => (hA b a hA').2.1 (Q812W2.img_frozen ha))⟩, by rw [h.dit, c.dit b], e, c.he,
      ⟨⟨h.status, h.pc, h.sp, fun i h1 h2 => by rw [h.regs]; exact hr b i h1,
        fun i _ _ => by rw [h.vregs]⟩, fun a ha => ⟨(hW' b).perm a, (hW' b).vm a,
          (hW' b).rd a (fun hA' => ha (hA b a hA').1)⟩, fun a _ => ⟨(hW' b).perm a, (hW' b).vm a⟩,
        by rw [h.os], by rw [h.os], by rw [h.os], by rw [h.os], by rw [h.os], by rw [h.os],
        by rw [h.os]⟩, hInv b⟩

end

end Q812CF4

end
end

section
section
/-!
# q812: `free(NULL)` over `MInv_v3` (`ChachaPolyCt.minv_free_nullOk_v3`)

`free` at `0x100b318` is `b __libc_free`; `__libc_free` starts with `cbz x0, …` to a `ret`.
Three instructions, the same in both runs, no memory access: the return state is the entry
state with `pc := x30`.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q812F3

theorem freeSites_all :
    (returnSites freeAddr).all (fun r => decide (r.toNat < 0x1007000)) = true := by
  decide +kernel

theorem freeSites_lt : ∀ r ∈ returnSites freeAddr, r.toNat < 0x1007000 := by
  intro r hr
  have := List.all_eq_true.mp freeSites_all r hr
  simpa using this

end Q812F3

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): what `run9d0` asks, from the pure state

Reads through the header stores `vMem` (the masks, `need_locks`), the `freed_mask` word writable,
the double-free test, and the new mask `self + freed = freed | self`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

/-- The `freed_mask` word is writable. -/
theorem frw {s : State} (hrep : MRep s st) (hg : g ∈ st.groups) :
    Q772.RwN s.mem (g.metaAddr + 28#64) 4 := by
  have hgr0 := hrep.2.2.2.1 g hg
  have h5 := hgr0.2.2.2.2.1
  intro i hi
  exact (h5 i (by simp [leBytes32]; omega)).1

theorem meta_nvW (X : GX env st rs L g idx aid r0 off) {y : Nat} (hy : y < 40) :
    ¬ vW (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.metaAddr + BitVec.ofNat 64 y) :=
  fun h => X.noMeta (X.vw_reg h) (metaIn X.hsi X.hg hy)

/-- A meta word read through the header stores. -/
theorem rdV32 (X : GX env st rs L g idx aid r0 off) {m : Memory} (hw : Q772.Wrote
      (vW (g.slotAddr idx + BitVec.ofNat 64 (16 * off))) m
      (vMem m (g.slotAddr idx + BitVec.ofNat 64 (16 * off))))
    (y : Nat) (hy : y + 4 ≤ 40) :
    (vMem m (g.slotAddr idx + BitVec.ofNat 64 (16 * off))).read32 (g.metaAddr + BitVec.ofNat 64 y) =
      m.read32 (g.metaAddr + BitVec.ofNat 64 y) ∧
    ∀ n, (vMem m (g.slotAddr idx + BitVec.ofNat 64 (16 * off))).canRead (g.metaAddr + BitVec.ofNat 64 y) n =
      m.canRead (g.metaAddr + BitVec.ofNat 64 y) n := by
  refine ⟨Q772.read32_congr (P := fun a => ¬ vW (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) a)
    (fun a ha => hw.rd a ha) _ (fun i hi => ?_), fun n => Q812C.canRead_congr hw.perm hw.vm n _⟩
  rw [add_ofNat_add]; exact meta_nvW X (by omega)

end

/-- The double-free test passes. -/
theorem dis_ok {AV FM : BitVec 32} {idx : Nat} (hi : idx < 32) (ha : AV.getLsbD idx = false)
    (hf : FM.getLsbD idx = false) : (1#32 <<< idx) &&& (AV ||| FM) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, bit_get j hi, BitVec.getLsbD_or]
  by_cases e : j = idx
  · subst e; simp [ha, hf]
  · simp [e]

/-- The new `freed_mask`. -/
theorem fm_new {FM : BitVec 32} {idx : Nat} (hi : idx < 32) (hf : FM.getLsbD idx = false) :
    (1#32 <<< idx) + FM = FM ||| 1#32 <<< idx := by
  have h0 : (1#32 <<< idx) &&& FM = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, bit_get j hi]
    by_cases e : j = idx
    · subst e; simp [hf]
    · simp [e]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h0, BitVec.or_comm]

theorem lk_eq : (0x1010f78#64 : BitVec 64) + 3#64 = libcAddr + 3#64 := rfl

theorem lk_w : InWritableImage (libcAddr + 3#64) := by
  unfold InWritableImage InRange libcAddr; right; decide

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the fast path's end

From `0x100ba50` with the header stores and the new `freed_mask` written: the epilogue, the
return, and `QF`: `MInv_v3` for `L.eraseIdx idx` (the slot freed, its bit set, the group still
non-empty), the footprint (the stack frame, the header bytes, the `freed_mask` word), and the two
runs' agreement.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)}

/-- Facts on the stack at the entry. -/
theorem FC.stk' (c : FC env p s e st rs) (b : Bool) :
    p.stackLo.toNat + 7936 ≤ (s false).sp.toNat ∧ (s false).sp.toNat ≤ 2 ^ 48 ∧
      ∀ a, Win (s false).sp 0x30 a → stackBelow p.stackLo (s b).sp a ∧ IsRw (s b).mem a ∧
        ¬ InImage a ∧ env.others a := by
  obtain ⟨h1, h2, h3⟩ := c.stk b
  rw [c.sp b] at h1 h2
  have h1' : p.stackLo.toNat + 7936 ≤ (s false).sp.toNat := h1
  refine ⟨h1', h2, fun a ha => ?_⟩
  have hb : stackBelow p.stackLo (s b).sp a := by
    unfold Win at ha; unfold stackBelow; rw [c.sp b]; omega
  have := h3 a hb
  exact ⟨hb, this.1, this.2, c.oth b a hb⟩

theorem FC.B (c : FC env p s e st rs) :
    ((s false).sp + 0xffffffffffffffd0#64).toNat = (s false).sp.toNat - 0x30 ∧
      (s false).sp + 0xffffffffffffffd0#64 + 0x30#64 = (s false).sp := by
  have := (c.stk' false).1
  refine ⟨toNat_subc _ 0x30 (by omega) (by decide) (by decide), by bv_omega⟩

end

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}

/-- The bytes the fast path writes. -/
def fA (s₀ : State) (P M : BitVec 64) (a : BitVec 64) : Prop :=
  Win s₀.sp 0x30 a ∨ vW P a ∨ FW M a

theorem fast_wrote2 (c : FC env p s e st rs) (X : GX env st rs p.L g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (b : Bool) (fm : BitVec 32) :
    Q772.Wrote (Win (s false).sp 0x30) (s b).mem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) ∧
    Q772.Wrote (fun a => vW e.1 a ∨ FW g.metaAddr a) (pM (s b) ((s false).sp + 0xffffffffffffffd0#64))
      ((vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1).write32 (g.metaAddr + 0x1c#64) fm) := by
  obtain ⟨hBn, hB⟩ := c.B
  have hk := c.stk' b
  have hrep := (c.mv b).2.2.2.1
  have w1 : Q772.Wrote (Win (s false).sp 0x30) (s b).mem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) :=
    by
      have := pM_wrote (u := s b) (B := (s false).sp + 0xffffffffffffffd0#64)
        (by rw [hB]; have := hk.1; omega) (by rw [hB]; exact fun a ha => (hk.2.2 a ha).2.1)
        (by rw [hB])
      rwa [hB] at this
  have hrw : ∀ a, vW e.1 a → IsRw (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) a := fun a ha =>
    w1.isRw (X.vRw hrep (by rw [hP]; exact ha))
  have w2 := vMem_wrote (hrw _ (Or.inl rfl)) (hrw _ (Or.inr (Or.inl rfl))) (hrw _ (Or.inr (Or.inr rfl)))
  have w3 := Q772.Wrote.w32 (A := FW g.metaAddr) (m := vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1)
    (a := g.metaAddr + 0x1c#64) fm (fun i hi => ⟨i, hi, rfl⟩) (w2.rwN (w1.rwN (frw hrep X.hg)))
  exact ⟨w1, (w2.mono (fun a h => Or.inl h)).trans (w3.mono (fun a h => Or.inr h))⟩

theorem fast_wrote (c : FC env p s e st rs) (X : GX env st rs p.L g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (b : Bool) (fm : BitVec 32) :
    Q772.Wrote (fA (s false) e.1 g.metaAddr) (s b).mem
      ((vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1).write32 (g.metaAddr + 0x1c#64) fm) := by
  obtain ⟨w1, w2⟩ := fast_wrote2 c X hP b fm
  exact (w1.mono (fun a h => Or.inl h)).trans (w2.mono (fun a h => Or.inr h))

/-- The fast path's bytes: writable, off the image, in the footprint, and the stack frame's are
`others`. -/
theorem fA_facts (c : FC env p s e st rs) (X : GX env st rs p.L g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (b : Bool) (a : BitVec 64)
    (ha : fA (s false) e.1 g.metaAddr a) :
    HeapCallFp env p.L p.stackLo (s b) (InRange e.1 e.2) a ∧ ¬ InImage a ∧ IsRw (s b).mem a := by
  have hrep := (c.mv b).2.2.2.1
  rcases ha with h | h | h
  · have := (c.stk' b).2.2 a h
    exact ⟨Or.inr (Or.inr (Or.inl this.1)), this.2.2.1, this.2.1⟩
  · have hr : InReg g idx a := X.vw_reg (by rw [hP]; exact h)
    have hl : ¬ InLive p.L a := by
      rcases X.live hr with h' | h'
      · exfalso
        rw [hP] at h'
        have h3 := X.hP3
        rw [hP] at h3
        rcases h with rfl | rfl | rfl <;> (unfold InRange at h'; bv_omega)
      · exact h'
    exact ⟨Or.inl ⟨hl, (X.sep hr).1, (X.sep hr).2⟩, (X.sep hr).2, X.rw hrep hr⟩
  · have hm := fw_meta X.hsi X.hg h
    have hs := X.hsep.1 a (Or.inr (Or.inl hm))
    have hrw := frw hrep X.hg
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨Or.inl ⟨meta_noLive X.hsi X.hsep X.habs hm, hs.2.2.1, hs.2.2.2⟩, hs.2.2.2, hrw i hi⟩

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the fast path from `0x100ba50` to the return
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}

/-- The fast path's `MInv_v4`. -/
theorem fast_mv (c : FC env p s e st rs) (V : VS st g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (hF0 : g.freedMask ≠ 0#32)
    (hne : (1#32 <<< idx) + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) (T : State)
    (hm : T.mem = (vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1).write32
      (g.metaAddr + 0x1c#64) ((1#32 <<< idx) + g.freedMask))
    (hos : T.os = (s b).os) :
    MInv_v4 env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
      (p.t + mapByteCost e.2) T := by
  have hv := c.mv b
  have X : GX env st rs p.L g idx aid e.2 off :=
    ⟨V.hsi, hv.2.2.2.2.1, hv.2.2.2.2.2.1, V.hg, V.hidx, V.hs⟩
  obtain ⟨w1, w2⟩ := fast_wrote2 c X hP b ((1#32 <<< idx) + g.freedMask)
  have W := fast_wrote c X hP b ((1#32 <<< idx) + g.freedMask)
  -- the prologue's state keeps the representation
  let u : State := { s b with mem := pM (s b) ((s false).sp + 0xffffffffffffffd0#64) }
  have hF : HeapFrame env p.L (s b) u := by
    refine ⟨fun a => ⟨w1.perm a, w1.vm a⟩, fun a hl ho _ => w1.rd a (fun h => ho ?_), rfl, rfl, rfl,
      rfl⟩
    exact ((c.stk' b).2.2 a h).2.2.2
  have hu := mv_frame hv hF
  have hrep1 := X.mrepV (s := u) (s' := { u with mem := vMem u.mem e.1 }) hu.2.2.2.1 (by rw [hP])
    rfl rfl
  rw [← sV_eq V.hsi V.hg] at hrep1
  have hi := V.idx32
  have hfm := fm_new hi V.bits.2.1
  have hrep2 := mrepF (N := st.nextAllocId) (fm := g.freedMask ||| 1#32 <<< idx) V.hsi hv.2.2.2.2.1 V.hg
    (by rfl) hrep1 (s2 := T) (by rw [hm, hfm]) (by rw [hos]) (by rw [hos])
  have he' : p.L[p.idx]? = some (g.slotAddr idx + BitVec.ofNat 64 (16 * off), e.2) := by
    rw [hP]; exact c.he
  have habs := mabs_free V hv.2.2.2.2.2.1 he' (some (vHdr off)) (g.freedMask ||| 1#32 <<< idx)
    st.nextAllocId
  have hL : p.L ≠ [] := by
    intro h; have := c.he; rw [h] at this; simp [blockAt] at this
  have hs1 := Q812Re.sum_erase (fun r => mallocPhysCost r) c.he
  have hs2 := Q812Re.sum_erase (fun r => mapCountCost r) c.he
  have hs3 := Q812Re.sum_erase (fun r => mapByteCost r) c.he
  refine MV.minv4 (mv_sU hv (V.uhF hF0 (vHdr off)) (V.notEmpty _ _ hne) hrep2 habs (List.eraseIdx_sublist _ _)
    hL (fun a => ?_) (fun a ha => ?_) (by rw [show T.physMemAvail = T.os.physMemAvail from rfl, hos]; rfl)
    ?_ ?_ ?_) (Q812X4.availNotLazy_pv (c.anl b) (fun a => by rw [hm]; exact ⟨W.perm a, W.vm a⟩))
  · rw [hm]; exact ⟨W.perm a, W.vm a⟩
  · rw [hm]; exact W.rd a (fun h => (fA_facts c X hP b a h).2.1 ha)
  · simp only [freePhysRefund] at *; omega
  · omega
  · omega

theorem bchoose {α : Sort _} {P : Bool → α → Prop} (h : ∀ b, ∃ x, P b x) :
    ∃ f : Bool → α, ∀ b, P b (f b) :=
  ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

/-- Bytes of the stack frame read back through the fast path's writes. -/
theorem fast_rd (c : FC env p s e st rs) (X : GX env st rs p.L g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (b : Bool) (fm : BitVec 32)
    (o : Nat) (ho : o + 8 ≤ 0x30) :
    ((vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1).write32 (g.metaAddr + 0x1c#64) fm).read64
        ((s false).sp + 0xffffffffffffffd0#64 + BitVec.ofNat 64 o) =
      (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)).read64
        ((s false).sp + 0xffffffffffffffd0#64 + BitVec.ofNat 64 o) := by
  obtain ⟨hBn, hB⟩ := c.B
  obtain ⟨-, w2⟩ := fast_wrote2 c X hP b fm
  have hk := c.stk' b
  refine Q772.read64_congr (P := Win (s false).sp 0x30) (fun a ha => w2.rd a ?_) _
    (win_set (by rw [toNat_addc _ o (by have := (s false).sp.isLt; omega), hBn]) ho
      (by have := hk.1; omega))
  have ho' := (hk.2.2 a ha).2.2.2
  rintro (h | h)
  · exact (X.sep (X.vw_reg (by rw [hP]; exact h))).1 ho'
  · exact (X.hsep.1 a (Or.inr (Or.inl (fw_meta X.hsi X.hg h)))).2.2.1 ho'

/-- The fast path from `0x100ba50`. -/
theorem fastEnd {k : State → State} (c : FC env p s e st rs) (V : VS st g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (hF0 : g.freedMask ≠ 0#32)
    (hne : (1#32 <<< idx) + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    {T : Bool → State} {w : Bool → BitVec 5 → BitVec 64}
    (hw : ∀ b (j : BitVec 5), 21 ≤ j.toNat →
      w b j = pR (s b) ((s false).sp + 0xffffffffffffffd0#64) j)
    (hS : ∀ b, ∃ u : BitVec 5 → BitVec 64, SV (s b) (T b) 0x100ba50#64
      ((s false).sp + 0xffffffffffffffd0#64)
      ((vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1).write32 (g.metaAddr + 0x1c#64)
        ((1#32 <<< idx) + g.freedMask)) u none (s b).os ∧ u 0#5 = 0#64 ∧
      ∀ j : BitVec 5, 19 ≤ j.toNat → u j = w b j) :
    TR k s T (QF env p s) := by
  obtain ⟨u, hu⟩ := bchoose hS
  have hv := c.mv false
  have X : GX env st rs p.L g idx aid e.2 off :=
    ⟨V.hsi, hv.2.2.2.2.1, hv.2.2.2.2.2.1, V.hg, V.hidx, V.hs⟩
  obtain ⟨hBn, hB⟩ := c.B
  have hk0 := (c.stk' false).1
  have hrd := fun b o ho => fast_rd c X hP b ((1#32 <<< idx) + g.freedMask) o ho
  have hpm := fun b => pM_rd (s b) ((s false).sp + 0xffffffffffffffd0#64)
  have e8 : ∀ x : BitVec 64, x + 8#64 = x + BitVec.ofNat 64 8 := fun _ => rfl
  have e0 : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 0 := fun x => by simp
  have e16 : ∀ x : BitVec 64, x + 0x10#64 = x + BitVec.ofNat 64 0x10 := fun _ => rfl
  have e24 : ∀ x : BitVec 64, x + 0x10#64 + 8#64 = x + BitVec.ofNat 64 0x18 := fun _ => by bv_omega
  have e32 : ∀ x : BitVec 64, x + 0x20#64 = x + BitVec.ofNat 64 0x20 := fun _ => rfl
  refine epiRun (fun b => (hu b).1) hB (fun b => by rw [c.sp b]; omega)
    (fun b => c.sp b) (by have := c.al false; omega) (fun b => ?_)
    (fun b o ho => (fast_wrote c X hP b _).rwN (fun i hi => ?_)) (Y := (s false).regs.read 30)
    (fun b => by rw [e8, hrd b 8 (by omega), ← e8, (hpm b).2.1, c.x30 b]) (fun T' hT' => ?_)
  · -- the return address is not in `__libc_free`
    rw [c.x30 b]
    have hra := c.ra false
    rcases List.mem_append.1 hra with h | h
    · have := Q812F3.freeSites_lt _ h
      intro e; rw [← e] at this; exact absurd this (by decide)
    · rw [List.mem_singleton.1 h]; decide
  · have hw := win_set (B := (s false).sp) (x := (s false).sp + 0xffffffffffffffd0#64 + BitVec.ofNat 64 o) (n := 0x30) (o := o)
      (by rw [toNat_addc _ o (by have := (s false).sp.isLt; omega), hBn]) ho (by omega) i hi
    exact ((c.stk' b).2.2 _ hw).2.1
  have hwin : ∀ o, o + 8 ≤ 0x30 → Q772.InSet (Win (s false).sp 0x30)
      ((s false).sp + 0xffffffffffffffd0#64 + BitVec.ofNat 64 o) 8 := fun o ho =>
    win_set (B := (s false).sp) (by rw [toNat_addc _ o (by have := (s false).sp.isLt; omega), hBn]) ho
      (by omega)
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hT' b).status,
    by rw [(hT' b).pc, c.x30 b], by rw [(hT' b).sp, c.sp b]⟩)) (finalQ c (M := fun b => (vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1).write32
      (g.metaAddr + 0x1c#64) ((1#32 <<< idx) + g.freedMask))
    (A := fun _ => fA (s false) e.1 g.metaAddr)
    (fun b => (hT' b).cast (c.x30 b).symm (c.sp b).symm rfl (fun _ => rfl)) (fun b j hj => ?_) ?_
    (fun b => fast_wrote c X hP b _) (fun b a ha => fA_facts c X hP b a ha) ?_
    (fun b => fast_mv c V hP hF0 hne b (T' b) (hT' b).mem (hT' b).os))
  · unfold upd
    by_cases j30 : j = 30#5
    · subst j30; simp; exact (c.x30 b).symm
    by_cases j29 : j = 29#5
    · subst j29; simp
      have h := hrd b 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      rw [h]; exact (hpm b).1
    by_cases j21 : j = 21#5
    · subst j21; simp
      rw [e32, hrd b 0x20 (by omega), ← e32]; exact (hpm b).2.2.2.2
    by_cases j20 : j = 20#5
    · subst j20; simp
      rw [e24, hrd b 0x18 (by omega), ← e24]; exact (hpm b).2.2.2.1
    by_cases j19 : j = 19#5
    · subst j19; simp
      rw [e16, hrd b 0x10 (by omega), ← e16]; exact (hpm b).2.2.1
    simp only [j30, j29, j21, j20, j19, if_false]
    have h21 : 21 ≤ j.toNat := by
      have h1 : j.toNat ≠ 19 := fun h => j19 (BitVec.eq_of_toNat_eq h)
      have h2 : j.toNat ≠ 20 := fun h => j20 (BitVec.eq_of_toNat_eq h)
      omega
    rw [(hu b).2.2 j hj, hw b j h21, pR_hi _ _ j h21 j29]
  · simp [upd, (hu false).2.1, (hu true).2.1]
  · have h0 : ML (heapSecOut p (s false)).mem (s false).mem (s true).mem := fun a ha =>
      c.low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
    have h1 := pM_ML (B := (s false).sp + 0xffffffffffffffd0#64) h0 (fun o ho i hi =>
      Or.inr ((c.stk' false).2.2 _ (hwin o ho i hi)).1)
    unfold vMem
    exact ((h1.w8 _ _).w16 _ _).w32 _ _

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the run from the entry, the slow path taken as given

`freeMain`: the entry checks and prologue (`entryRun`), the decode (`decG`, its facts from
`decBoth`), the masks and the header stores (`run9d0`), then the fast path (`fastEnd`) or the slow
path `SlowK` (from `0x100ba70`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

/-- The slow path, from `0x100ba70`. -/
def SlowK (k : State → State) (env : HeapEnv) (p : HeapArgs) (s : Bool → State)
    (e : BitVec 64 × Nat) (st : MallocngState) : Prop :=
  ∀ (g : GroupDesc) (idx aid off : Nat), VS st g idx aid e.2 off →
    g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1 →
    (g.freedMask = 0#32 ∨ (1#32 <<< idx) + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32) →
    ∀ (T : Bool → State) (w : Bool → BitVec 5 → BitVec 64),
      (∀ b (j : BitVec 5), 21 ≤ j.toNat → w b j = pR (s b) ((s false).sp + 0xffffffffffffffd0#64) j) →
      (∀ b, w b 19#5 = g.metaAddr ∧ w b 20#5 = BitVec.ofNat 64 idx) →
      (∀ b, ∃ u : BitVec 5 → BitVec 64, SV (s b) (T b) 0x100ba70#64
        ((s false).sp + 0xffffffffffffffd0#64) (vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1)
        u none (s b).os ∧ ∀ j : BitVec 5, 19 ≤ j.toNat → u j = w b j) →
      TR k s T (QF env p s)

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)}

theorem FC.ra_ne (c : FC env p s e st rs) (b : Bool) (X : BitVec 64) (h1 : 0x100b7d0 ≤ X.toNat)
    (h2 : X.toNat < 0x100bb30) : X ≠ (s b).regs.read 30 := by
  have hra := c.ra b
  rcases List.mem_append.1 hra with h | h
  · have := Q812F3.freeSites_lt _ h
    intro e; rw [← e] at this; omega
  · rw [List.mem_singleton.1 h]; intro e; rw [e] at h2; exact absurd h2 (by decide)

theorem freeMain {k : State → State} (c : FC env p s e st rs) (Hslow : SlowK k env p s e st) :
    TR k s s (QF env p s) := by
  obtain ⟨hBn, hB⟩ := c.B
  have hk0 := (c.stk' false).1
  have hge := Q812Re.blk_ge (Q812X3.to_v2 (c.mv false).minv) c.he
  -- the prologue's states
  have w1 : ∀ b, Q772.Wrote (Win (s false).sp 0x30) (s b).mem
      (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) := fun b => by
    have hk := c.stk' b
    have := pM_wrote (u := s b) (B := (s false).sp + 0xffffffffffffffd0#64)
      (by rw [hB]; omega) (by rw [hB]; exact fun a ha => (hk.2.2 a ha).2.1) (by rw [hB])
    rwa [hB] at this
  obtain ⟨u, hud⟩ : ∃ u : Bool → State,
      u = fun b => { s b with mem := pM (s b) ((s false).sp + 0xffffffffffffffd0#64) } := ⟨_, rfl⟩
  have hum : ∀ b, (u b).mem = pM (s b) ((s false).sp + 0xffffffffffffffd0#64) := fun b => by
    rw [hud]
  have hF : ∀ b, HeapFrame env p.L (s b) (u b) := fun b => by
    rw [hud]
    exact ⟨fun a => ⟨(w1 b).perm a, (w1 b).vm a⟩, fun a hl ho _ => (w1 b).rd a
      (fun h => ho ((c.stk' b).2.2 a h).2.2.2), rfl, rfl, rfl, rfl⟩
  have hu : ∀ b, MV env p.L p.R p.b p.n p.t st rs (u b) := fun b => mv_frame (c.mv b) (hF b)
  have hld : ∀ b, ImageLoaded (u b) := fun b => by
    rw [hud]
    exact Q812W2.imageLoaded_of (c.ld b) (w1 b) (fun x hx => ⟨((c.stk' b).2.2 x hx).2.1,
      ((c.stk' b).2.2 x hx).2.2.1⟩)
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  have hnsec : ∀ a, (¬ InLive p.L a ∧ ¬ env.others a) ∨ InImage a → ¬ p.sec.mem a := by
    intro a ha hs
    rcases c.secm a hs with h' | h'
    · rcases ha with ⟨h1, -⟩ | h2
      · exact h1 h'
      · obtain ⟨f, hf, hr⟩ := h'
        exact (((c.mv false).2.2.2.2.2.2.1.2 f hf).2 a hr).2.2 h2
    · rcases ha with ⟨-, h1⟩ | h2
      · exact h1 h'
      · exact env.others_offImage a h' h2
  have hp1 : ∀ a, (u true).mem.perm a = (u false).mem.perm a := fun a => by
    rw [hum, hum, (w1 true).perm, (w1 false).perm]; exact (lp a).symm
  have hp2 : ∀ a, (u true).mem.vmMeta a = (u false).mem.vmMeta a := fun a => by
    rw [hum, hum, (w1 true).vm, (w1 false).vm]; exact (lv a).symm
  have hp3 : ∀ a, (¬ InLive p.L a ∧ ¬ env.others a) ∨ InImage a →
      (u true).mem.read8 a = (u false).mem.read8 a := fun a ha => by
    have hnw : ¬ Win (s false).sp 0x30 a := fun hw => by
      have := (c.stk' false).2.2 a hw
      rcases ha with ⟨-, h1⟩ | h2
      · exact h1 this.2.2.2
      · exact this.2.2.1 h2
    rw [hum, hum, (w1 true).rd a hnw, (w1 false).rd a hnw]; exact (lm a (hnsec a ha)).symm
  obtain ⟨g, idx, aid, off, V, hP, F, K, hb, W, F16, F8, U, Rw, hD, hN, hhb, hF8⟩ :=
    decBoth hu hld c.he hp1 hp2 hp3
  simp only [hum] at hD
  have hv := c.mv false
  have X : GX env st rs p.L g idx aid e.2 off :=
    ⟨V.hsi, hv.2.2.2.2.1, hv.2.2.2.2.2.1, V.hg, V.hidx, V.hs⟩
  refine entryRun (fun b => Q772.code_of_loaded (c.ld b)) c.run c.dit c.pc c.sp (c.al false)
    (by omega) (fun b X h1 h2 => c.ra_ne b X h1 h2) (P := e.1) (fun b => c.h0 b)
    (fun h => by rw [h] at hge; simp at hge)
    (by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
      rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp; omega)
    (fun b a ha => ((c.stk' b).2.2 a ha).2.1) (fun T hT => ?_)
  refine decG (k := k) (s := s) (E := s) (m := fun b => pM (s b) ((s false).sp + 0xffffffffffffffd0#64))
    (O := fun b => (s b).os) (Q := QF env p s) hT (fun b => by rw [c.sp b]; omega) hD hN
    (fun b => by rw [pR_0]; exact c.h0 b) (fun T' hT' => ?_)
  clear hT
  obtain ⟨w, hw⟩ := bchoose hT'
  have hrep : ∀ b, MRep (u b) st := fun b => (hu b).2.2.2.1
  have hrep' : ∀ b, MRep { s b with mem := pM (s b) ((s false).sp + 0xffffffffffffffd0#64) } st :=
    fun b => by have := hrep b; rw [hud] at this; exact this
  have hvrw : ∀ b a, vW e.1 a → IsRw (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) a :=
    fun b a ha => X.vRw (hrep' b) (by rw [hP]; exact ha)
  have w2 : ∀ b, Q772.Wrote (vW e.1) (pM (s b) ((s false).sp + 0xffffffffffffffd0#64))
      (vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1) := fun b =>
    vMem_wrote (hvrw b _ (Or.inl rfl)) (hvrw b _ (Or.inr (Or.inl rfl))) (hvrw b _ (Or.inr (Or.inr rfl)))
  have w2' : ∀ b, Q772.Wrote (vW (g.slotAddr idx + BitVec.ofNat 64 (16 * off)))
      (pM (s b) ((s false).sp + 0xffffffffffffffd0#64))
      (vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64))
        (g.slotAddr idx + BitVec.ofNat 64 (16 * off))) := fun b => by rw [hP]; exact w2 b
  have hi := V.idx32
  refine run9d0 (E := s) (SP := (s false).sp + 0xffffffffffffffd0#64)
    (m := fun b => pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) (O := fun b => (s b).os)
    (w := w) (P := e.1) (M := g.metaAddr) (idx := idx) (last := g.lastIdx) (AV := g.availMask)
    (FM := g.freedMask) (fun b => (hw b).1) (fun b => by rw [c.sp b]; omega) hi (by omega)
    (fun b => (hw b).2.1) (fun b => (hw b).2.2.1) (fun b => by rw [(hw b).2.2.2.1, hhb])
    (fun b => by rw [(hw b).2.2.2.2.1, hF8]) (fun b => hvrw b _ (Or.inl rfl))
    (fun b => hvrw b _ (Or.inr (Or.inl rfl))) (fun b => hvrw b _ (Or.inr (Or.inr rfl)))
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (dis_ok hi V.bits.1 V.bits.2.1)
    (fun b => (w2 b).rwN ((w1 b).rwN (frw (c.mv b).2.2.2.1 V.hg)))
    (fun hF0 hEq T2 hT2 => fastEnd c V hP hF0 hEq (fun b j hj => (hw b).2.2.2.2.2 j hj) hT2)
    (fun hc T2 hT2 => Hslow g idx aid off V hP hc T2 w (fun b j hj => (hw b).2.2.2.2.2 j hj)
      (fun b => ⟨(hw b).2.2.1, by rw [(hw b).2.2.2.1, hhb]⟩) hT2)
  · have h := rdV32 X (w2' b) 0x18 (by omega)
    rw [hP] at h
    exact ⟨h.1.trans (hD b).az.rAV, (h.2 4).trans (hD b).az.cAV⟩
  · have h := rdV32 X (w2' b) 0x1c (by omega)
    rw [hP] at h
    exact ⟨h.1.trans (hD b).az.rFM, (h.2 4).trans (hD b).az.cFM⟩
  · rw [lk_eq]
    have hni : ¬ vW e.1 (libcAddr + 3#64) := fun h =>
      (X.sep (X.vw_reg (by rw [hP]; exact h))).2 image_l3
    have hnw : ¬ Win (s false).sp 0x30 (libcAddr + 3#64) := fun h =>
      ((c.stk' b).2.2 _ h).2.2.1 image_l3
    refine ⟨by rw [(w2 b).rd _ hni, (w1 b).rd _ hnw]; exact (c.mv b).2.2.2.2.2.2.2.2.2.1, ?_⟩
    exact Q772.canRead_rw (rwN1 ((w2 b).isRw ((w1 b).isRw ((c.eok b).2.1 _ lk_w))))

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): per-run tools for the slow path

`svK3`: the `munmap` `svc` (215) in both runs, the two runs agreeing on `x0`, `x1` only (the
observation of `munmap` records those and the result). `munmapRun3`: `munmapRun2` with registers
per run. `unlockRun'`: `__unlock` with the lock word zero (a copy of `Q812CI.unlockRun`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem svcArgs215 (s s' : State) :
    Q812Sv.svcArgs s s' 215#64 = [s.regs.read 0, s.regs.read 1, s'.regs.read 0] := by
  unfold Q812Sv.svcArgs; simp

theorem svK3 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = 215#64)
    (h0 : ∀ b, (S false).regs.read 0#5 = (S b).regs.read 0#5)
    (h1 : ∀ b, (S false).regs.read 1#5 = (S b).regs.read 1#5)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs 215#64 (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) 215#64)] := by
    intro b
    rw [eff_regOnly' _ _ 215#64 (by rw [(hS b).regs]; exact hnr b) (Or.inr (Or.inl rfl))
      (by rw [Q812Sv.wrap_status]; exact hrun b), svcArgs215, svcArgs215,
      show (S b).regs.read 0 = (S false).regs.read 0 from (h0 b).symm,
      show (S b).regs.read 1 = (S false).regs.read 1 from (h1 b).symm,
      show (wrapSvcState (S b) (k (S b))).regs.read 0 = x from hx b,
      show (wrapSvcState (S false) (k (S false))).regs.read 0 = x from hx false]
  refine stSvc2 X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `__unlock` with the lock word zero: back at `r` with `x3 = x0 = lock`, `x0 = 0`. -/
theorem unlockRun' {r : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100dbb8#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h0 : ∀ b, v b 0#5 = mallocLockAddr) (hr : ∀ b, v b 30#5 = r)
    (hlk : ∀ b, (m b).read32 mallocLockAddr = 0#32)
    (hrd : ∀ b, (m b).canRead mallocLockAddr 4 = true)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) r SP (m b)
      (upd (upd (v b) 3 mallocLockAddr) 0 0#64) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  refine stR hS hlt 0xcbb8 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 0#5) .LSL 0) 0x100dbbc#64 3
    (fun _ => mallocLockAddr) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hS b).regs, h0 b, (hS b).pc]; rfl)
    (fun T hT => ?_)
  refine sLd hT hlt 0xcbbc .W32 .W32 0 (.Offset (.gpr 0#5) 0#64) mallocLockAddr (fun _ => 0#64) rfl
    (fun b => by simp [(hT b).regs, h0 b]) (fun b => hrd b)
    (fun b => by simp [hlk b]) (fun T hT => ?_)
  refine stJ hT hlt 0xcbc0 (.tbz .W32 true (.gpr 0#5) 31 0x8#64) 0x100dbc4#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine stJ hT hlt 0xcbc4 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (hT b).regs]; simp [hr b]) (fun T hT => h T (fun b => ?_))
  exact (hT b).weak

end

theorem munmapRun3 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {A Ln r : BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (E b) (S b) 0x100d2a4#64 B (m b) (v b) (ps b) (O b))
    (hv0 : ∀ b, v b 0#5 = A) (hv1 : ∀ b, v b 1#5 = Ln) (hv30 : ∀ b, v b 30#5 = r)
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (h40 : 0x40 ≤ B.toNat)
    (hvm : ∀ i, i < 4 → ¬ Win B 0x40 (vmlockAddr + BitVec.ofNat 64 i))
    (hW : ∀ b a, Win B 0x40 a → IsRw (m b) a)
    (hlk : ∀ b, (m b).read32 vmlockAddr = 0#32) (hrw : ∀ b, Q772.RwN (m b) vmlockAddr 4)
    (hA0 : (untaggedAddr A).toNat % PAGE_SIZE = 0) (hL : Ln.toNat ≠ 0)
    (hF : (untaggedAddr A).toNat + pageAlignUp Ln.toNat ≤ 2 ^ 48)
    (hNF : ∀ b, (m b).allPerm (fun p => !p.frozen) (untaggedAddr A) (pageAlignUp Ln.toNat)
      = true)
    (hD : ∀ a, Win B 0x40 a → ¬ (a - untaggedAddr A).toNat < pageAlignUp Ln.toNat)
    (h : ∀ (T U : Bool → State) (M : Bool → Memory),
      (∀ b, Q772.Wrote (Win B 0x40) (m b) (U b).mem) →
      (∀ b, (U b).regs.read 0#5 = A ∧ (U b).regs.read 1#5 = Ln) → (∀ b, (U b).os = O b) →
      (∀ b, k (U b) = execMunmap (U b)) →
      (∀ b, Q772.Wrote (Win B 0x40) (wrapSvcState (U b) (k (U b))).mem (M b)) →
      (∀ b, SV (E b) (T b) r B (M b) (muRegs (v b)) none (k (U b)).os) → TR k s T Q) :
    TR k s S Q := by
  have h20 : 0x20 ≤ B.toNat := by omega
  have hAn : (B + 0xffffffffffffffe0#64).toNat = B.toNat - 0x20 :=
    toNat_subc B 0x20 h20 (by decide) (by decide)
  have hA8 : (B + 0xffffffffffffffe0#64 + 8#64).toNat = B.toNat - 0x20 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (B + 0xffffffffffffffe0#64 + 16#64).toNat = B.toNat - 0x20 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hA24 : (B + 0xffffffffffffffe0#64 + 16#64 + 8#64).toNat = B.toNat - 0x20 + 24 := by
    rw [toNat_addc _ 8 (by omega), hA16]
  have hAl : (B + 0xffffffffffffffe0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (B + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have hA20 : 0x20 ≤ (B + 0xffffffffffffffe0#64).toNat := by rw [hAn]; omega
  have sAB : ∀ a, Win (B + 0xffffffffffffffe0#64) 0x20 a → Win B 0x40 a :=
    fun a => win_mono (by rw [hAn]; omega) (by rw [hAn]; omega)
  have sBB : ∀ a, Win B 0x20 a → Win B 0x40 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have nAB : ∀ a, Win B 0x20 a → ¬ Win (B + 0xffffffffffffffe0#64) 0x20 a := by
    intro a h1 h2; unfold Win at h1 h2; rw [hAn] at h2; omega
  have w0 : ∀ b, Q772.RwN (m b) (B + 0xffffffffffffffe0#64) 8 := fun b =>
    win_rw (o := 0) (fun a ha => hW b a (sBB a ha)) (by rw [hAn]; rfl) (by omega) h20
  have w8 : ∀ b, Q772.RwN (m b) (B + 0xffffffffffffffe0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (fun a ha => hW b a (sBB a ha)) hA8 (by omega) h20
  have w16 : ∀ b, Q772.RwN (m b) (B + 0xffffffffffffffe0#64 + 16#64) 8 := fun b =>
    win_rw (o := 16) (fun a ha => hW b a (sBB a ha)) hA16 (by omega) h20
  have w24 : ∀ b, Q772.RwN (m b) (B + 0xffffffffffffffe0#64 + 16#64 + 8#64) 8 := fun b =>
    win_rw (o := 24) (fun a ha => hW b a (sBB a ha)) hA24 (by omega) h20
  have i0 : Q772.InSet (Win B 0x20) (B + 0xffffffffffffffe0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h20
  have i8 : Q772.InSet (Win B 0x20) (B + 0xffffffffffffffe0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h20
  have i16 : Q772.InSet (Win B 0x20) (B + 0xffffffffffffffe0#64 + 16#64) 8 :=
    win_set (o := 16) hA16 (by omega) h20
  have i24 : Q772.InSet (Win B 0x20) (B + 0xffffffffffffffe0#64 + 16#64 + 8#64) 8 :=
    win_set (o := 24) hA24 (by omega) h20
  -- stp x29, x30, [sp, #-0x20]!
  refine stStpPre hS hlt hal 0xc2a4 0xffffffffffffffe0#64 0x100d2a8#64 rfl w0 w8 (fun T1 h1 => ?_)
  -- mov x29, sp
  refine stR h1 hlA 0xc2a8 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100d2ac#64 29
    (fun _ => B + 0xffffffffffffffe0#64) rfl
    (fun b => by
      rw [Q812W2.x_movsp, show (T1 b).regs.write 29 (T1 b).sp =
        (T1 b).regs.write 29 (B + 0xffffffffffffffe0#64) by rw [(h1 b).sp], (h1 b).pc]
      rfl) (fun T2 h2 => ?_)
    (hi := fun e => by cases e)
  -- stp x19, x20, [sp, #0x10]
  refine stStp h2 hlA hAl 0xc2ac 19 20 16#64 0x100d2b0#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b)))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w24 b))) (fun T3 h3 => ?_)
  have W3 : ∀ b, Q772.Wrote (Win B 0x20) (m b) ((((m b).write64 (B + 0xffffffffffffffe0#64) (v b 29)).write64
      (B + 0xffffffffffffffe0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffe0#64 + 16#64)
      (v b 19) |>.write64 (B + 0xffffffffffffffe0#64 + 16#64 + 8#64) (v b 20)) := fun b =>
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64'
      (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b)) _ _ i16 (w16 b)) _ _ i24 (w24 b)
  -- mov x20, x0
  refine stR h3 hlA 0xc2b0 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100d2b4#64 20
    (fun b => v b 0) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T3 b).regs.read 0#5 = v b 0 from (h3 b).regs 0#5, (h3 b).pc]
      rfl) (fun T4 h4 => ?_)
  -- mov x19, x1
  refine stR h4 hlA 0xc2b4 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0) 0x100d2b8#64 19
    (fun b => v b 1) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T4 b).regs.read 1#5 = v b 1 from (h4 b).regs 1#5, (h4 b).pc]
      rfl) (fun T5 h5 => ?_)
  -- bl __vm_wait
  refine stR h5 hlA 0xc2b8 (.bl 0x1690#64) 0x100e948#64 30 (fun _ => 0x100d2bc#64) rfl
    (fun b => by rw [x_bl, (h5 b).pc]; rfl) (fun T6 h6 => ?_)
  refine vmwaitRun2 (r := 0x100d2bc#64) h6 hlA hAl hA20 (fun i hi hw => hvm i hi (sAB _ hw))
    (fun b a ha => (W3 b).isRw (hW b a (sAB a ha)))
    (fun b => (Q772.read32_congr (P := fun x => ¬ Win B 0x20 x) (fun x hx => (W3 b).rd x hx) _
      (fun i hi hw => hvm i hi (sBB _ hw))).trans (hlk b))
    (fun b => (W3 b).rwN (hrw b)) (fun b => rfl) (fun T7 M7 W7 h7 => ?_)
  -- mov x0, x20
  refine stR h7 hlA 0xc2bc (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) 0x100d2c0#64 0
    (fun b => v b 0) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T7 b).regs.read 20#5 = v b 0 from (h7 b).regs 20#5, (h7 b).pc]
      rfl) (fun T8 h8 => ?_)
  -- mov x1, x19
  refine stR h8 hlA 0xc2c0 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0) 0x100d2c4#64 1
    (fun b => v b 1) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T8 b).regs.read 19#5 = v b 1 from (h8 b).regs 19#5, (h8 b).pc]
      rfl) (fun T9 h9 => ?_)
  -- movz x8, #215
  refine stR h9 hlA 0xc2c4 (.moveWide .W64 .MOVZ (.gpr 8#5) 0xd7#16 0) 0x100d2c8#64 8
    (fun _ => 215#64) rfl
    (fun b => by rw [x_movz _ _ _ rfl, (h9 b).pc]; rfl) (fun T10 h10 => ?_)
  -- the kernel's munmap at the svc
  have W10 : ∀ b, Q772.Wrote (Win B 0x40) (m b) (T10 b).mem := fun b => by
    rw [(h10 b).mem]; exact ((W3 b).mono sBB).trans ((W7 b).mono sAB)
  have e0 : ∀ b, (T10 b).regs.read 0#5 = A := fun b => ((h10 b).regs 0#5).trans (hv0 b)
  have e1 : ∀ b, (T10 b).regs.read 1#5 = Ln := fun b => ((h10 b).regs 1#5).trans (hv1 b)
  have KM : ∀ b, k (T10 b) = execMunmap (T10 b) := fun b => k_munmap hk _ ((h10 b).regs 8)
  have KS : ∀ b, execMunmap (T10 b) = ((((T10 b).setMem ((T10 b).mem.unmapNonFrozen
      (untaggedAddr ((T10 b).regs.read 0#5)) (pageAlignUp ((T10 b).regs.read 1#5).toNat))).setPhysMemAvail
      ((T10 b).physMemAvail + (T10 b).mem.countRw (untaggedAddr ((T10 b).regs.read 0#5))
      (pageAlignUp ((T10 b).regs.read 1#5).toNat))).writeReg64 Reg.x0 0#64).advancePC := fun b =>
    munmap_succ _ (by rw [e0]; exact hA0) (by rw [e1]; exact hL) (by rw [e0, e1]; exact hF)
      (by rw [e0, e1, allPerm_congr (fun a => (W10 b).perm a)]; exact hNF b)
  -- svc #0
  refine svK3 h10 hlA 0xc2c8 0#64 rfl
    (fun b => rfl) (fun b => (e0 false).trans (e0 b).symm) (fun b => (e1 false).trans (e1 b).symm)
    (fun b => by rw [KM b, KS b]; exact kret_mp _ _ _ _)
    (fun b => by rw [KM b, KS b]; rfl)
    (fun b => by rw [KM b, KS b]; exact (h10 b).status)
    (fun T11 hT11 h11 => ?_)
  -- the kernel's memory on the stack
  have CK : ∀ b a, Win B 0x40 a → (wrapSvcState (T10 b) (k (T10 b))).mem.cells a = (T10 b).mem.cells a :=
    fun b a ha => by
      rw [KM b, KS b]
      exact munmap_cells_out _ _ _ _ _ a (by rw [e0, e1]; exact hD a ha)
  have WK : ∀ b a, Win B 0x40 a → IsRw (wrapSvcState (T10 b) (k (T10 b))).mem a := fun b a ha =>
    cells_isRw (CK b a ha) ((W10 b).isRw (hW b a ha))
  -- bl __syscall_ret
  refine stR h11 hlA 0xc2cc (.bl 0xffffffffffffdf30#64) 0x100b1fc#64 30 (fun _ => 0x100d2d0#64) rfl
    (fun b => by rw [x_bl, (h11 b).pc]; rfl) (fun T12 h12 => ?_)
  refine sysretRun (r := 0x100d2d0#64) (x := 0#64) h12 hlA hAl hA20 (fun b a ha => WK b a (sAB a ha)) (fun b => rfl) (fun b => rfl)
    (by decide) (fun T13 M13 W13 h13 => ?_)
  -- the frame's bytes at the end
  have R13 : ∀ b a, Win B 0x20 a → (M13 b).read8 a = ((((m b).write64 (B + 0xffffffffffffffe0#64) (v b 29)).write64
      (B + 0xffffffffffffffe0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffe0#64 + 16#64)
      (v b 19) |>.write64 (B + 0xffffffffffffffe0#64 + 16#64 + 8#64) (v b 20)).read8 a := fun b a ha => by
    rw [(W13 b).rd a (nAB a ha), cells_read8 (CK b a (sBB a ha)), (h10 b).mem, (W7 b).rd a (nAB a ha)]
    rfl
  have F' := fun b => rd_frame4 (m b) (B + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19) (v b 20)
  have rd : ∀ b (x : BitVec 64), Q772.InSet (Win B 0x20) x 8 → (M13 b).read64 x =
      ((((m b).write64 (B + 0xffffffffffffffe0#64) (v b 29)).write64
      (B + 0xffffffffffffffe0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffe0#64 + 16#64)
      (v b 19) |>.write64 (B + 0xffffffffffffffe0#64 + 16#64 + 8#64) (v b 20)).read64 x := fun b x hx =>
    Q772.read64_congr (P := Win B 0x20) (fun a ha => R13 b a ha) x hx
  have WM : ∀ b a, Win B 0x40 a → IsRw (M13 b) a := fun b a ha => (W13 b).isRw (WK b a ha)
  have rw8 : ∀ b x, Q772.InSet (Win B 0x20) x 8 → Q772.RwN (M13 b) x 8 :=
    fun b x hx i hi => WM b _ (sBB _ (hx i hi))
  -- ldp x19, x20, [sp, #0x10]
  refine stLdp h13 hlA hAl 0xc2d0 19 20 16#64 0x100d2d4#64 rfl
    (fun b => rw8 b _ i16) (fun b => rw8 b _ i24) (fun T14 h14 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h14 hlA hAl 0xc2d4 0x20#64 0x100d2d8#64 rfl
    (fun b => rw8 b _ i0) (fun b => rw8 b _ i8) (fun T15 h15 => ?_)
  have hSP : B + 0xffffffffffffffe0#64 + 0x20#64 = B := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero B
  have H15 := fun b => (h15 b).cast rfl hSP rfl
    (mu_restore (v b) _ _ _ _ _ ((rd b _ i16).trans (F' b).2.2.1) ((rd b _ i24).trans (F' b).2.2.2)
      ((rd b _ i0).trans (F' b).1) ((rd b _ i8).trans (F' b).2.1))
  -- ret
  refine stJ H15 hlt 0xc2d8 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H15 b).regs, show muRegs (v b) 30 = r from hv30 b])
    (fun T16 h16 => h T16 T10 M13 W10 (fun b => ⟨e0 b, e1 b⟩) (fun b => (h10 b).os) KM
      (fun b => (W13 b).mono sAB) (fun b => (h16 b).weak))


end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the slow path's run to `nontrivial_free`, `0x100ba70`–`0x100ba90`

`need_locks` is zero (`b.ne` not taken), `x0 = meta`, `x1 = idx`, `x21 = 0x1011000`, then
`bl nontrivial_free` (`x30 = 0x100ba94`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem idx_w32o {idx : Nat} (hi : idx < 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem idx_w32 {idx : Nat} (hi : idx < 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx := by
  apply BitVec.eq_of_toNat_eq; simp; omega

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}

theorem runA70 {S : Bool → State} {w : Bool → BitVec 5 → BitVec 64} {M : BitVec 64} {idx : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100ba70#64 SP (m b) (w b) none (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hi : idx < 32)
    (h19 : ∀ b, w b 19#5 = M) (h20 : ∀ b, w b 20#5 = BitVec.ofNat 64 idx)
    (hlk : ∀ b, (m b).read8 (0x1010f78#64 + 3#64) = 0#8 ∧ (m b).canRead (0x1010f78#64 + 3#64) 1 = true)
    (H : ∀ T : Bool → State, (∀ b, ∃ u : BitVec 5 → BitVec 64,
        SV (E b) (T b) 0x100b320#64 SP (m b) u none (O b) ∧ u 0#5 = M ∧
        u 1#5 = BitVec.ofNat 64 idx ∧ u 30#5 = 0x100ba94#64 ∧ u 21#5 = 0x1011000#64 ∧
        ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 21#5 → j ≠ 30#5 → u j = w b j) → TR k s T Q) :
    TR k s S Q := by
  refine stJ hS hlt 0xaa70 .nop 0x100ba74#64 rfl (fun b => by rw [x_nop, (hS b).pc]; rfl)
    (fun T hT => ?_)
  refine stR hT hlt 0xaa74 (.adr false (.gpr 0#5) 0x5504#64) 0x100ba78#64 0
    (fun _ => 0x1010f78#64) rfl (fun b => by simp [(hT b).pc]; done) (fun T hT => ?_)
  refine stR hT hlt 0xaa78 (.adr true (.gpr 21#5) 0x6000#64) 0x100ba7c#64 21
    (fun _ => 0x1011000#64) rfl (fun b => by simp [(hT b).pc]; done) (fun T hT => ?_)
  refine sLd hT hlt 0xaa7c .W32 .B8 0 (.Offset (.gpr 0#5) 3#64) (0x1010f78#64 + 3#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT b).regs]) (fun b => (hlk b).2)
    (fun b => by have := (hlk b).1; simp at this; simp [this]) (fun T hT => ?_)
  refine stF hT hlt 0xaa80 (.logicalImm .W32 .ANDS .xzr (.gpr 0#5) 0x000000ff000000ff#64) 0x100ba84#64
    (fun _ => { n := false, z := true }) rfl (fun b => by simp [(hT b).regs, (hT b).pc]; done)
    (fun T hT => ?_)
  refine sBc hT hlt 0xaa84 .NE 0x44#64 0x100ba88#64 rfl (by rfl) (fun T hT => ?_)
  refine stR hT hlt 0xaa88 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) 0x100ba8c#64 1
    (fun _ => BitVec.ofNat 64 idx) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h20 b, idx_w32 hi, idx_w32o hi]; done) (fun T hT => ?_)
  refine stR hT hlt 0xaa8c (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) 0x100ba90#64 0
    (fun _ => M) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [h19 b]; done)
    (fun T hT => ?_)
  refine stR hT hlt 0xaa90 (.bl 0xfffffffffffff890#64) 0x100b320#64 30 (fun _ => 0x100ba94#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine H T (fun b => ⟨_, (hT b).weak, by simp, by simp, by simp, by simp, fun j h1 h2 h3 => ?_⟩)
  have : j ≠ 0#5 := by rintro rfl; simp at h1
  have : j ≠ 1#5 := by rintro rfl; simp at h1
  simp [*]

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): `nontrivial_free`'s representation precondition

`MBody` of the vacated pure state `sV st g idx (vHdr off)` for `L.eraseIdx idx` at the state
entering `nontrivial_free` (memory: the prologue's frame and the header stores).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat}

theorem sameL (hsi : StateInv st) (hg : g ∈ st.groups) {x : GroupDesc} (hx : x ∈ st.groups) :
    Same x (uG g.groupId (gU g idx ns fm) x) := by
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, nodup_map_inj (si_ids hsi) hx hg h]; exact same_gU
  · rw [uG_ne h]; exact same_refl x

theorem topL (hsi : StateInv st) (hg : g ∈ st.groups) {a : BitVec 64} :
    InTopGroup (sU st g idx ns fm N) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := sameL (idx := idx) (ns := ns) (fm := fm) hsi hg hx
    exact ⟨x, hx, Sx.mp ▸ h1, by rw [← Sx.ga, ← Sx.mp]; exact h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    have Sx := sameL (idx := idx) (ns := ns) (fm := fm) hsi hg hx
    exact ⟨_, sU_mem hx, by rw [Sx.mp]; exact h1, by rw [Sx.ga, Sx.mp]; exact h2⟩

theorem regL (hsi : StateInv st) (hg : g ∈ st.groups) {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (sU st g idx ns fm N) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [topL hsi hg]; exact Iff.rfl

theorem msepL (hsi : StateInv st) (hg : g ∈ st.groups) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (h : MSep env st rs) : MSep env (sU st g idx ns fm N) rs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a ha => h1 a ((regL hsi hg).1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
    fun a ha => h3 a ((topL hsi hg).1 ha), h4, h5, h6, h7, h8⟩
  obtain ⟨x1, hx1, rfl⟩ := mem_sU hy1
  obtain ⟨x2, hx2, rfl⟩ := mem_sU hy2
  have S1 := sameL (idx := idx) (ns := ns) (fm := fm) hsi hg hx1
  have S2 := sameL (idx := idx) (ns := ns) (fm := fm) hsi hg hx2
  rw [S1.mp, S1.gid] at *; rw [S2.mp, S2.gid] at *; rw [S1.ga] at r1; rw [S2.ga]
  exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem physL (hsi : StateInv st) (hg : g ∈ st.groups) :
    mPhys (sU st g idx ns fm N) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length +
    ((st.groups.map (uG g.groupId (gU g idx ns fm))).map GroupDesc.physBytes).sum = _
  rw [map_uG _ rfl (fun x hx h => nodup_map_inj (si_ids hsi) hx hg h)]

end

theorem inLive_erase {L : Live} {i : Nat} {e : BitVec 64 × Nat} (he : blockAt L i = some e)
    {a : BitVec 64} (h1 : InLive L a) (h2 : ¬ InRange e.1 e.2 a) : InLive (L.eraseIdx i) a := by
  obtain ⟨f, hf, hr⟩ := h1
  have hi : i < L.length := by
    unfold blockAt at he
    exact (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
  have hje : j ≠ i := by
    rintro rfl
    unfold blockAt at he
    rw [List.getElem?_eq_getElem hj] at he
    cases he; exact h2 hr
  refine ⟨L[j], ?_, hr⟩
  rw [List.mem_iff_getElem]
  rcases Nat.lt_or_gt_of_ne hje with h | h
  · exact ⟨j, by rw [List.length_eraseIdx_of_lt hi]; omega,
      by rw [List.getElem_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hi]; omega) h]⟩
  · refine ⟨j - 1, by rw [List.length_eraseIdx_of_lt hi]; omega, ?_⟩
    rw [List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx_of_lt hi]; omega) (by omega)]
    congr 1; omega

theorem inLive_of_erase {L : Live} {i : Nat} {a : BitVec 64} (h : InLive (L.eraseIdx i) a) :
    InLive L a := by
  obtain ⟨f, hf, hr⟩ := h
  exact ⟨f, (List.eraseIdx_sublist _ _).subset hf, hr⟩

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}

/-- The memory at `nontrivial_free`'s entry: the prologue's frame and the header stores. -/
theorem slow_wrote (c : FC env p s e st rs) (X : GX env st rs p.L g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (b : Bool) :
    Q772.Wrote (fun a => Win (s false).sp 0x30 a ∨ vW e.1 a) (s b).mem
      (vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1) := by
  obtain ⟨w1, -⟩ := fast_wrote2 c X hP b 0#32
  have hrep := (c.mv b).2.2.2.1
  have hrw : ∀ a, vW e.1 a → IsRw (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) a := fun a ha =>
    w1.isRw (X.vRw hrep (by rw [hP]; exact ha))
  have w2 := vMem_wrote (hrw _ (Or.inl rfl)) (hrw _ (Or.inr (Or.inl rfl))) (hrw _ (Or.inr (Or.inr rfl)))
  exact (w1.mono (fun a h => Or.inl h)).trans (w2.mono (fun a h => Or.inr h))


/-- Bytes of the image are not written. -/
theorem slow_img (c : FC env p s e st rs) (X : GX env st rs p.L g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (b : Bool) (a : BitVec 64)
    (ha : Win (s false).sp 0x30 a ∨ vW e.1 a) : ¬ InImage a := by
  rcases ha with h | h
  · exact ((c.stk' b).2.2 a h).2.2.1
  · exact (X.sep (X.vw_reg (by rw [hP]; exact h))).2

/-- `MBody` of the vacated state at `nontrivial_free`'s entry. -/
theorem mbodyV (c : FC env p s e st rs) (V : VS st g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (b : Bool) (T : State)
    (hm : T.mem = vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1)
    (hos : T.os = (s b).os) :
    MBody env (p.L.eraseIdx p.idx) (sV st g idx (vHdr off)) rs [] T := by
  have hv := c.mv b
  have X : GX env st rs p.L g idx aid e.2 off :=
    ⟨V.hsi, hv.2.2.2.2.1, hv.2.2.2.2.2.1, V.hg, V.hidx, V.hs⟩
  have W := slow_wrote c X hP b
  obtain ⟨w1, -⟩ := fast_wrote2 c X hP b 0#32
  let u : State := { s b with mem := pM (s b) ((s false).sp + 0xffffffffffffffd0#64) }
  have hF : HeapFrame env p.L (s b) u := by
    refine ⟨fun a => ⟨w1.perm a, w1.vm a⟩, fun a hl ho _ => w1.rd a (fun h => ho ?_), rfl, rfl, rfl,
      rfl⟩
    exact ((c.stk' b).2.2 a h).2.2.2
  have hu := mv_frame hv hF
  have hrep1 := X.mrepV (s := u) (s' := T) hu.2.2.2.1 (by rw [hm, hP]) (by rw [hos]) (by rw [hos])
  rw [← sV_eq V.hsi V.hg] at hrep1
  have hpv : ∀ a, T.mem.perm a = (s b).mem.perm a ∧ T.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => by rw [hm]; exact ⟨W.perm a, W.vm a⟩
  have himg : ∀ a, InImage a → T.mem.read8 a = (s b).mem.read8 a := fun a ha => by
    rw [hm]; exact W.rd a (fun h => slow_img c X hP b a h ha)
  obtain ⟨hsi, hext, hnet, hrep, hsep, habs, hlive, hstart, hacct, hl3, hl48, hx3⟩ := hv
  have he' : p.L[p.idx]? = some (g.slotAddr idx + BitVec.ofNat 64 (16 * off), e.2) := by
    rw [hP]; exact c.he
  have hL : p.L ≠ [] := by
    intro h; have := c.he; rw [h] at this; simp [blockAt] at this
  obtain ⟨x1, x2, x3, x4, x5⟩ := Q812X3.mextra3_pure (st' := sV st g idx (vHdr off))
    (Q812X3.mextra3_pv hx3 hpv)
    (map_uG Q812X3.gkey rfl (fun x hx h => nodup_map_inj (si_ids V.hsi) hx V.hg h)) rfl rfl rfl rfl rfl
    rfl rfl
  refine ⟨hrep1, msepL V.hsi V.hg hsep, mabs_free V habs he' _ _ _, ?_, ?_, x1, x2, x3, x4, x5,
    ⟨List.nodup_nil, fun m hm => absurd hm List.not_mem_nil⟩, ?_, ?_⟩
  · refine ⟨hlive.1.sublist (List.eraseIdx_sublist _ _), fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := hlive.2 f ((List.eraseIdx_sublist _ _).subset hf)
    exact ⟨h1, fun a ha => ⟨Q772.isRw_congr (hpv a) (h2 a ha).1, (h2 a ha).2⟩⟩
  · intro h0
    exact absurd (hstart h0).1 hL
  · rw [himg _ image_l3]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => himg _ (libc_image (libc_in j 48 (by omega))))]
    exact hl48

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the call to `nontrivial_free`

`callNF`: at `0x100b320` with `x0 = meta`, `x1 = idx`, `x30 = 0x100ba94`, the memory the prologue
and the header stores left, `ml2_nontrivialFreeOk_v2` applied to the vacated state
`sV st g idx (vHdr off)`, `L.eraseIdx idx`, no `meta` in flight; the caller's secrets with every
register but `x0`, `x1`, `x30` (and `x31` unless the caller's) and the flags secret, and the frame's bytes secret.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

/-- The secrets at the call. -/
def secNF (p : HeapArgs) (s₀ : State) : Arm64Ct.Secrets :=
  { regs := fun i => i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 30#5 ∧ (i = 31#5 → p.sec.regs i), vlo := p.sec.vlo, vhi := p.sec.vhi, flags := True,
    mem := fun a => p.sec.mem a ∨ Win s₀.sp 0x30 a }

/-- The call's parameter. -/
def pNF (p : HeapArgs) (s₀ : State) (st' : MallocngState) (rs : List (BitVec 64 × Nat))
    (gPos idx : Nat) : MArgs :=
  { sec := secNF p s₀, L := p.L.eraseIdx p.idx, st := st', rs := rs, fl := [], stackLo := p.stackLo,
    sc := 0, req := 0, gPos := gPos, idx := idx, B := 0 }

/-- The contract's postcondition without `AvailNotLazy` (carried separately). -/
def PostNF (env : HeapEnv) (q : MArgs) (w : MOut) (s₀ s : State) : Prop :=
  MCallPost env q.L q.st q.rs q.fl q.stackLo s₀ s ∧
    (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
    s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
    w.rs = q.rs ∧
    Mng.StateInv w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
    MBody env q.L w.st q.rs q.fl s ∧
    FreedMap env q.L q.st w.st q.rs (s.regs.read 0) (s.regs.read 1)

theorem vmlock_img {a : BitVec 64} (h : InVmlock a) : InImage a := by
  unfold InVmlock InRange vmlockAddr at h; unfold InImage InRange
  have : (0x1011e20#64 : BitVec 64).toNat = 0x1011e20 := rfl
  have : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  omega

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}

theorem slow_rw (c : FC env p s e st rs) (X : GX env st rs p.L g idx aid e.2 off)
    (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1) (b : Bool) (a : BitVec 64)
    (ha : Win (s false).sp 0x30 a ∨ vW e.1 a) : IsRw (s b).mem a ∧ ¬ InImage a := by
  refine ⟨?_, slow_img c X hP b a ha⟩
  rcases ha with h | h
  · exact ((c.stk' b).2.2 a h).2.1
  · exact X.vRw (c.mv b).2.2.2.1 (by rw [hP]; exact h)

theorem callNF {k : State → State} (hk : KernelOk k) (c : FC env p s e st rs)
    (V : VS st g idx aid e.2 off) (hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1)
    {T : Bool → State} {u : Bool → BitVec 5 → BitVec 64} {Q : (Bool → State) → Prop}
    (hT : ∀ b, SV (s b) (T b) 0x100b320#64 ((s false).sp + 0xffffffffffffffd0#64)
      (vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1) (u b) none (s b).os)
    (h0 : ∀ b, u b 0#5 = g.metaAddr) (h1 : ∀ b, u b 1#5 = BitVec.ofNat 64 idx)
    (h30 : ∀ b, u b 30#5 = 0x100ba94#64) (h31 : ¬ p.sec.regs 31#5 → u false 31#5 = u true 31#5)
    (H : ∀ (gPos : Nat) (w : MOut) (U : Bool → State),
      (sV st g idx (vHdr off)).groups[gPos]? = some (gU g idx (.free (some (vHdr off))) g.freedMask) →
      (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut (pNF p (s false) (sV st g idx (vHdr off)) rs gPos idx)
        (fun i => i = 0#5 ∨ i = 1#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧
        PostNF env (pNF p (s false) (sV st g idx (vHdr off)) rs gPos idx) w (T b) (U b)) →
      (∀ b, AvailNotLazy (U b) w.st) →
      TR k s U Q) :
    TR k s T Q := by
  have hv := c.mv false
  have X : GX env st rs p.L g idx aid e.2 off :=
    ⟨V.hsi, hv.2.2.2.2.1, hv.2.2.2.2.2.1, V.hg, V.hidx, V.hs⟩
  obtain ⟨gPos, hgp⟩ := List.mem_iff_getElem?.1 V.hg
  have hgp' : (sV st g idx (vHdr off)).groups[gPos]? =
      some (gU g idx (.free (some (vHdr off))) g.freedMask) := by
    show (st.groups.map _)[gPos]? = _
    rw [List.getElem?_map, hgp]; simp [uG_eq]
  obtain ⟨hBn, hB⟩ := c.B
  have hk0 := (c.stk' false).1
  have hal := c.al false
  have W : ∀ b, Q772.Wrote (fun a => Win (s false).sp 0x30 a ∨ vW e.1 a) (s b).mem (T b).mem :=
    fun b => by rw [(hT b).mem]; exact slow_wrote c X hP b
  have hcN := ChachaPolyCt.ml2_nontrivialFreeOk_v2 k hk env
  refine Arm64Ct.treach_call hcN (pNF p (s false) (sV st g idx (vHdr off)) rs gPos idx)
    (fun b => (hT b).pc) (fun b => (hT b).status)
    (fun b => Q812W2.imageLoaded_of (c.ld b) (W b) (fun x hx => slow_rw c X hP b x hx))
    (fun b => ?_) (fun b => ?_) ?_ (fun b => ?_)
    (fun w U _ hil hlow hpost => H gPos w U hgp' hil hlow
      (fun b => by
        obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13⟩ := hpost b
        exact ⟨y1, y2, y3, y4, y5, y6, y7, y8, y10, y11, y12, y13⟩)
      (fun b => (hpost b).2.2.2.2.2.2.2.2.1))
  · -- not stopped at the entry
    rintro (⟨-, h, -⟩ | ⟨c', h⟩ | ⟨c', h⟩)
    · rw [(hT b).pc, show (T b).regs.read 30 = 0x100ba94#64 from ((hT b).regs 30).trans (h30 b)] at h
      exact absurd h (by decide)
    · rw [(hT b).status] at h; cases h
    · rw [(hT b).status] at h; cases h
  · refine ⟨⟨by rw [(hT b).tp]; exact (c.eok b).1, fun a ha => (W b).isRw ((c.eok b).2.1 a ha),
      fun a ha => ?_⟩, (hT b).dit, by rw [(hT b).sp, hBn]; omega,
      by rw [show (T b).regs.read 30 = 0x100ba94#64 from ((hT b).regs 30).trans (h30 b)]; simp, ?_⟩
    · rw [(W b).rd a (fun h => slow_img c X hP b a h (vmlock_img ha))]; exact (c.eok b).2.2 a ha
    have hv' := c.mv b
    refine ⟨V.vacated hv'.2.1 hv'.2.2.1 hgp (vHdr off),
      Q812X4.availNotLazy_pv (c.anl b) (fun a => ⟨(W b).perm a, (W b).vm a⟩),
      mbodyV c V hP b (T b) (hT b).mem (hT b).os,
      ⟨fun a ha => ?_, by simp [pNF, secNF], fun a ha => ?_⟩, by simp [pNF, secNF],
      by simp [pNF, secNF], _, hgp', by rw [(hT b).regs]; exact h0 b, by rw [(hT b).regs]; exact h1 b,
      ?_, ?_, fun a ha => ?_⟩
    · rcases ha with h | h
      · rcases c.secm a h with h' | h'
        · exact Or.inl (inLive_erase c.he h' (fun hr => c.nsec a hr h))
        · exact Or.inr h'
      · exact Or.inr ((c.stk' b).2.2 a h).2.2.2
    · refine c.oth b a ?_
      unfold stackBelow at *; rw [(hT b).sp, hBn] at ha; rw [c.sp b]
      simp only [pNF] at ha; omega
    · show p.stackLo.toNat + (32 + 32 * (48 - _)) ≤ (T b).sp.toNat
      rw [(hT b).sp, hBn]; have := (c.stk' false).1; omega
    · rw [(hT b).sp, hBn]; have := (c.stk' false).2.1; omega
    · have hb : stackBelow p.stackLo (s b).sp a := by
        unfold stackBelow at *; rw [(hT b).sp, hBn] at ha; rw [c.sp b]; simp only [pNF] at ha; omega
      have := (c.stk b).2.2 a hb
      exact ⟨(W b).isRw this.1, this.2⟩
  · -- the two runs agree on the public part
    obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
    have hml : ML (secNF p (s false)).mem (T false).mem (T true).mem := by
      rw [(hT false).mem, (hT true).mem]
      have h0 : ML (secNF p (s false)).mem (s false).mem (s true).mem := fun a ha =>
        lm a (fun h => ha (Or.inl h))
      have h1 := pM_ML (B := (s false).sp + 0xffffffffffffffd0#64) h0 (fun o ho i hi =>
        Or.inr (win_set (B := (s false).sp) (by rw [toNat_addc _ o (by have := (s false).sp.isLt; omega), hBn])
          ho (by omega) i hi))
      unfold vMem
      exact (h1.w8 _ _).w16 _ _
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => hml a ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [pNF, secNF, not_and, Decidable.not_not] at hi
      by_cases e0 : i = 0#5
      · subst e0; rw [h0, h0]
      by_cases e1 : i = 1#5
      · subst e1; rw [h1, h1]
      by_cases e30 : i = 30#5
      · subst e30; rw [h30, h30]
      obtain ⟨rfl, h'⟩ := Classical.not_imp.1 (hi e0 e1 e30)
      exact h31 h'
    · rw [(hT false).vregs, (hT true).vregs]; exact lvl i hi
    · rw [(hT false).vregs, (hT true).vregs]; exact lvh i hi
    · rw [(W false).perm, (W true).perm]; exact lp a
    · rw [(W false).vm, (W true).vm]; exact lv a
    · rw [(hT false).sp, (hT true).sp]
    · rw [(hT false).pc, (hT true).pc]
    · rw [(hT false).tp, (hT true).tp]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact lex
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact los
  · -- no state of the nested run stops `free`'s
    intro v hv' hr
    rw [(hT b).sp]
    rcases hv' with ((⟨-, -, h1⟩ | ⟨c', h1⟩ | ⟨c', h1⟩) | h | h)
    · right; rw [h1, c.sp b, hBn]; omega
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
    · right; rw [hBn]; rw [c.sp b] at h; omega
    · left; exact h

end

end Q812CF4

end
end

section
section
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

open Q812CF

/-- The byte `a` agrees in `m` and `m'`. -/
def Ag (m m' : Memory) (a : BitVec 64) : Prop :=
  m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a ∧ m'.read8 a = m.read8 a

theorem Ag.of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) : Ag m m' a := by
  unfold Ag Mem.perm Mem.vmMeta Mem.read8; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem Ag.trans {m m' m'' : Memory} {a : BitVec 64} (h : Ag m m' a) (h' : Ag m' m'' a) :
    Ag m m'' a :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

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

theorem ctxRep_ag {m m' : Memory} {st : MallocngState}
    (hs : ∀ a, HeapStatic a → Ag m m' a) (h : CtxRep m st) : CtxRep m' st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_ag hs ?_ c1, bytesAt_ag hs ?_ c2, bytesAt_ag hs ?_ c3,
    bytesAt_ag hs ?_ c4, bytesAt_ag hs ?_ c5, bytesAt_ag hs ?_ c6, bytesAt_ag hs ?_ c7,
    bytesAt_ag hs ?_ c8, bytesAt_ag hs ?_ c9, bytesAt_ag hs ?_ c10,
    bytesAt_ag hs ?_ c11, fun sc hsc => bytesAt_ag hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_ag hs ?_ (c13 sc hsc), fun sc hsc => bytesAt_ag hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_ag hs ?_ (c15 sc hsc), bytesAt_ag hs ?_ c16,
    bytesAt_ag hs ?_ c17, bytesAt_ag hs ?_ c18, bytesAt_ag hs ?_ c19,
    bytesAt_ag hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem metaAreaRep_ag {m m' : Memory} {st : MallocngState} (hsi : StateInv st)
    {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas)
    (hpv : ∀ y, y < 4096 → (m'.perm (ma.base + BitVec.ofNat 64 y) = m.perm (ma.base + BitVec.ofNat 64 y) ∧
      m'.vmMeta (ma.base + BitVec.ofNat 64 y) = m.vmMeta (ma.base + BitVec.ofNat 64 y)))
    (hag : ∀ y, y < 24 → Ag m m' (ma.base + BitVec.ofNat 64 y))
    (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i hi => Q772.isRw_congr (hpv i hi) (h1 i hi),
    bytesAt_agO0 _ hag (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    fun hn => bytesAt_agO _ hag 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
    bytesAt_agO _ hag 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩

theorem freeMetaRep_ag {m m' : Memory} {ring : List (BitVec 64)} {i : Nat} {x : BitVec 64}
    (hag : ∀ y, y < 16 → Ag m m' (x + BitVec.ofNat 64 y))
    (h : FreeMetaRep m ring i x) : FreeMetaRep m' ring i x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨bytesAt_agO0 _ hag (fun i hi => by rw [len_leBytes64] at hi; omega) h1, ?_⟩
  have h2' : BytesAt m (x + BitVec.ofNat 64 8) (leBytes64 (ringNext ring i)) := h2
  exact bytesAt_agO _ hag 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2'


/-! ## `MRep` and `MBody` byte by byte -/

theorem avail_res {st : MallocngState} {rs : List (BitVec 64 × Nat)} (hsi : StateInv st)
    (har : AvailInReserve st rs) {i : Nat} (hi : i < 4096 * st.availMetaAreas) :
    InReserve rs (st.availMetaAreaBrk + BitVec.ofNat 64 i) := by
  have h0 : 0 < st.availMetaAreas := by omega
  obtain ⟨r, hr, h1, h2⟩ := har h0
  have h8 := (hsi.2.2.2.2.2.2.2.2.1 h0).2.2
  unfold PURE_USER_VA_LIMIT at h8
  refine ⟨r, List.mem_of_getLast? hr, ?_⟩
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem mrep_ag {st : MallocngState} {rs : List (BitVec 64 × Nat)} {s s' : State}
    (hsi : StateInv st) (har : AvailInReserve st rs)
    (hag : ∀ a, (InMRegion st rs a ∨ HeapStatic a) → Ag s.mem s'.mem a)
    (hb1 : s'.os.brk = s.os.brk) (hb2 : s'.os.brkStart = s.os.brkStart)
    (h : MRep s st) : MRep s' st := by
  obtain ⟨hctx, hmas, hfree, hgroups, hav, h6, h7⟩ := h
  have hmeta : ∀ a, InMetaArea st a → Ag s.mem s'.mem a := fun a ha => hag a (Or.inl (Or.inr (Or.inl ha)))
  refine ⟨ctxRep_ag (fun a ha => hag a (Or.inr ha)) hctx, fun ma hma => ?_, fun i hi => ?_,
    fun g hg => ?_, fun i hi => ?_, by rw [hb1]; exact h6, by rw [hb2]; exact h7⟩
  · have hQ : ∀ y, y < 4096 → Ag s.mem s'.mem (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => hmeta _ (inMeta_of hsi hma hy)
    exact metaAreaRep_ag hsi hma (fun y hy => ⟨(hQ y hy).1, (hQ y hy).2.1⟩)
      (fun y hy => hQ y (by omega)) (hmas ma hma)
  · have hx := List.getElem_mem hi
    obtain ⟨_, ma, hma, k, hk, e⟩ := si_freeMeta hsi _ hx
    have hc := (si_metaAreas hsi ma hma).2.2.2.2
    unfold META_AREA_NSLOTS at hc
    refine freeMetaRep_ag (fun y hy => ?_) (hfree i hi)
    rw [e, add_ofNat_add]
    exact hmeta _ (inMeta_of hsi hma (by omega))
  · have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_ag F (fun y hy => ?_) (fun y hy => ?_) (hgroups g hg)
    · have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
        toNat_add_ofNat _ _ (by have := F.bound; omega)
      have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
        unfold InFp InRange; rw [hyN]; omega
      exact hag _ (Or.inl (Or.inl (fp_top hsi _ g hg (Nat.lt_succ_self _) hfp)))
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · rw [(hag _ (Or.inl (Or.inr (Or.inr (Or.inl (avail_res hsi har hi)))))).1]; exact hav i hi

theorem mbody_ag {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} (hsi : StateInv st) (hinit : st.initDone ≠ 0)
    (hag : ∀ a, (InMRegion st rs a ∨ InImage a ∨ InLive L a) → Ag s.mem s'.mem a)
    (hoth : ∀ a, env.others a → s'.mem.perm a = s.mem.perm a)
    (hb1 : s'.os.brk = s.os.brk) (hb2 : s'.os.brkStart = s.os.brkStart)
    (h : MBody env L st rs fl s) : MBody env L st rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩ := h
  refine ⟨mrep_ag hsi x3 (fun a ha => hag a (ha.imp_right (fun h => Or.inl (heapStatic_image h))))
    hb1 hb2 hrep, hsep, habs, ⟨hlive.1, fun f hf => ?_⟩, fun h0 => absurd h0 hinit,
    fun g hg hm i hi => ?_, fun a ha => ?_, x3, fun a ha => ?_, x5, x6, ?_, ?_⟩
  · refine ⟨(hlive.2 f hf).1, fun a ha => ?_⟩
    obtain ⟨y1, y2, y3⟩ := (hlive.2 f hf).2 a ha
    exact ⟨(hag a (Or.inr (Or.inr ⟨f, hf, ha⟩))).isRw y1, y2, y3⟩
  · have hwf := si_wf hsi g hg
    have F := gfacts hwf
    have hin : InTopGroup st (g.groupAddr + BitVec.ofNat 64 i) := by
      refine ⟨g, hg, hm, ?_⟩
      have := F.bound
      have hfl : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [hm]
      unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
    rw [Q812X3.isAnon_congr (hag _ (Or.inl (Or.inl hin))).2.1]; exact x1 g hg hm i hi
  · rw [hoth a ha]; exact x2 a ha
  · rw [(hag a (Or.inl (by
      rcases ha with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))))).1]
    exact x4 a ha
  · rw [(hag _ (Or.inr (Or.inl image_l3))).2.2]; exact l3
  · rw [readLe_congr 8 _ (fun j hj => (hag _ (Or.inr (Or.inl (libc_image (libc_in j 48 (by omega)))))).2.2)]
    exact l48

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): memory facts for the slow path's tail

`UZ`: what the tail after `nontrivial_free` (`__unlock`, and when the returned length is nonzero
`__errno_location`, `munmap` of `[base, base + n)`, `errno` stored back) does to the memory and the
OS state: the range unmapped, permissions and VM metadata kept elsewhere, bytes kept outside the
64 bytes below `B`, the physical budget credited with the range's read-write bytes.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

theorem awc0' (x : BitVec 64) : (AddWithCarry64 x 0#64 false).fst = x := by
  unfold AddWithCarry64; simp

theorem read8_write32_in' (m : Memory) (a : BitVec 64) (v : BitVec 32) (i : Nat) (hi : i < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases h with h | h | h | h <;> subst h <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true, if_false]

theorem ext_read32' (m : Memory) (a : BitVec 64) (i : Nat) (hi : i < 4) :
    (m.read32 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.read32
  rcases h with h | h | h | h <;> subst h <;>
    (simp (disch := omega) only [BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le]) <;>
    simp only [Nat.reduceMul, Nat.reduceSub, BitVec.extractLsb'_eq_self] <;> rfl

/-- Storing back a word read earlier, the bytes unchanged in between. -/
theorem write32_back (m m' : Memory) (a : BitVec 64)
    (h : ∀ i, i < 4 → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i))
    (x : BitVec 64) : (m.write32 a (m'.read32 a)).read8 x = m.read8 x := by
  by_cases hx : (x - a).toNat < 4
  · have e : x = a + BitVec.ofNat 64 (x - a).toNat := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e, read8_write32_in' _ _ _ _ hx, ext_read32' _ _ _ hx, h _ hx]
  · exact Q772.read8_write32_off _ _ _ _ (by unfold Q772.Off; omega)

theorem countPerm_all {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, (∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true) →
      m.countPerm p a n = n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold Mem.countPerm
    rw [show p (m.perm a) = true by simpa using h 0 (by omega), if_pos rfl]
    rw [countPerm_all (fun i hi => ?_)]
    · omega
    have := h (i + 1) (by omega)
    rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem inRange_sub {base a : BitVec 64} {n : Nat} (hb : base.toNat + n ≤ 2 ^ 48) :
    InRange base n a ↔ (a - base).toNat < n := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := a.isLt
  constructor
  · intro h; omega
  · intro h
    by_cases h1 : base.toNat ≤ a.toNat
    · omega
    · exfalso
      have : (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - base.toNat + a.toNat := by
        apply Nat.mod_eq_of_lt; omega
      omega

/-- The tail's effect on memory and the OS state, from the state `U` back from `nontrivial_free`
to the memory `M` and OS state `O` at `0x100ba50`. -/
def UZ (U : State) (M : Memory) (O : LinuxOsState) (base : BitVec 64) (n : Nat) (B : BitVec 64) :
    Prop :=
  (∀ a, ¬ InRange base n a → M.perm a = U.mem.perm a ∧ M.vmMeta a = U.mem.vmMeta a ∧
    (¬ Win B 0x40 a → M.read8 a = U.mem.read8 a)) ∧
  (∀ a, InRange base n a → M.perm a = none ∧ M.vmMeta a = none ∧ M.read8 a = 0#8) ∧
  O = { U.os with physMemAvail := U.os.physMemAvail + U.mem.countRw base n }

theorem uz_zero (U : State) (base B : BitVec 64) : UZ U U.mem U.os base 0 B := by
  refine ⟨fun a _ => ⟨rfl, rfl, fun _ => rfl⟩, fun a h => by unfold InRange at h; omega, ?_⟩
  show U.os = { U.os with physMemAvail := U.os.physMemAvail + 0 }
  rfl

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the slow path's tail, `0x100ba94`–`0x100bac4`

Back from `nontrivial_free` with `(base, len)` in `x0`, `x1`: `__unlock`, then when `len ≠ 0`
`__errno_location`, the saved `errno`, `munmap(base, len)`, `errno` stored back; at `0x100ba50`
(the epilogue) with `x0 = 0` and the memory and OS state as `UZ` says.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem munmap_cells_in (u : State) (base : BitVec 64) (size n : Nat) (x : BitVec 64)
    (a : BitVec 64) (ha : (a - base).toNat < size) (hf : (u.mem.perm a).frozen = false) :
    (wrapSvcState u (((u.setMem (u.mem.unmapNonFrozen base size)).setPhysMemAvail n).writeReg64
      Reg.x0 x).advancePC).mem.cells a = none := by
  rw [Q812Sv.wrap_cells, if_neg (by rw [hf]; decide)]
  show (if (a - base).toNat < size && !(u.mem.perm a).frozen then none else u.mem.cells a) = _
  rw [if_pos (by rw [hf, Bool.not_false, Bool.and_true]; exact decide_eq_true ha)]

theorem none_cells {m : Memory} {a : BitVec 64} (h : m.cells a = none) :
    m.perm a = none ∧ m.vmMeta a = none ∧ m.read8 a = 0#8 := by
  unfold Mem.perm Mem.vmMeta Mem.read8; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem pau {n : Nat} (h : n % 4096 = 0) : pageAlignUp n = n := by
  unfold pageAlignUp PAGE_SIZE; omega

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}

theorem afterNF (hk : KernelOk k) {U : Bool → State} {v : Bool → BitVec 5 → BitVec 64}
    {B base len : BitVec 64}
    (hU : ∀ b, SV (U b) (U b) 0x100ba94#64 B (U b).mem (v b) none (U b).os)
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (h40 : 0x40 ≤ B.toNat)
    (h0 : ∀ b, v b 0#5 = base) (h1 : ∀ b, v b 1#5 = len) (h21 : ∀ b, v b 21#5 = mallocLockAddr)
    (hlk : ∀ b, (U b).mem.read32 mallocLockAddr = 0#32)
    (hlkr : ∀ b, (U b).mem.canRead mallocLockAddr 4 = true)
    (htp : ∀ b, (U b).tpidrEl0 = tpAddr)
    (herr : ∀ b, Q772.RwN (U b).mem errnoAddr 4)
    (hW : ∀ b a, Win B 0x40 a → IsRw (U b).mem a)
    (hvm : ∀ i, i < 4 → ¬ Win B 0x40 (vmlockAddr + BitVec.ofNat 64 i))
    (hvz : ∀ b, (U b).mem.read32 vmlockAddr = 0#32) (hvrw : ∀ b, Q772.RwN (U b).mem vmlockAddr 4)
    (hF : len ≠ 0#64 → base.toNat + len.toNat ≤ 2 ^ 48) (hLa : len.toNat % 4096 = 0)
    (hA0 : len ≠ 0#64 → base.toNat % 4096 = 0)
    (hRw : ∀ b a, InRange base len.toNat a → IsRw (U b).mem a)
    (hD : ∀ a, Win B 0x40 a → ¬ InRange base len.toNat a)
    (hE : ∀ i, i < 4 → ¬ InRange base len.toNat (errnoAddr + BitVec.ofNat 64 i) ∧
      ¬ Win B 0x40 (errnoAddr + BitVec.ofNat 64 i))
    (H : ∀ (Z : Bool → State) (M : Bool → Memory) (O : Bool → LinuxOsState)
      (r : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (U b) (Z b) 0x100ba50#64 B (M b) (r b) none (O b)) → (∀ b, r b 0#5 = 0#64) →
      (∀ b (j : BitVec 5), 22 ≤ j.toNat → j ≠ 30#5 → r b j = v b j) →
      (∀ b, UZ (U b) (M b) (O b) base len.toNat B) → TR k s Z Q) :
    TR k s U Q := by
  refine stR hU hlt 0xaa94 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100ba98#64 20
    (fun _ => base) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hU b).regs, (hU b).pc, h0 b]; rfl) (fun T hT => ?_)
  refine stR hT hlt 0xaa98 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0) 0x100ba9c#64 19
    (fun _ => len) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [h1 b]; done)
    (fun T hT => ?_)
  refine stR hT hlt 0xaa9c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 21#5) 0#12 false) 0x100baa0#64 0
    (fun _ => mallocLockAddr) rfl (fun b => by simp [(hT b).regs, (hT b).pc, h21 b, awc0']; done)
    (fun T hT => ?_)
  refine stR hT hlt 0xaaa0 (.bl 0x2118#64) 0x100dbb8#64 30 (fun _ => 0x100baa4#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine unlockRun' (r := 0x100baa4#64) hT hlt (fun b => by simp) (fun b => by simp) hlk hlkr
    (fun T hT => ?_)
  by_cases hz : len = 0#64
  · refine stJ hT hlt 0xaaa4 (.cbz .W64 false (.gpr 19#5) 0xffffffffffffffac#64) 0x100ba50#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, hz]) (fun T hT => ?_)
    refine H T (fun b => (U b).mem) (fun b => (U b).os) _ hT (fun b => by simp)
      (fun b j h1 h2 => ?_) (fun b => ?_)
    · have : j ≠ 0#5 := by rintro rfl; simp at h1
      have : j ≠ 3#5 := by rintro rfl; simp at h1
      have : j ≠ 19#5 := by rintro rfl; simp at h1
      have : j ≠ 20#5 := by rintro rfl; simp at h1
      have : j ≠ 30#5 := h2
      simp [*]
    · rw [hz]; exact uz_zero _ _ _
  have hL' : len.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
  have hF := hF hz
  have ut : untaggedAddr base = base := Q812R3S.untag_lt (by omega)
  have hA0' := hA0 hz
  refine stJ hT hlt 0xaaa4 (.cbz .W64 false (.gpr 19#5) 0xffffffffffffffac#64) 0x100baa8#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, hz]) (fun T hT => ?_)
  refine stR hT hlt 0xaaa8 (.bl 0xfffffffffffff648#64) 0x100b0f0#64 30 (fun _ => 0x100baac#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine errnoRun (r := 0x100baac#64) hT hlt htp (fun b => by simp) (fun T hT => ?_)
  refine stR hT hlt 0xaaac (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0) 0x100bab0#64 21
    (fun _ => errnoAddr) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp; done)
    (fun T hT => ?_)
  refine stR hT hlt 0xaab0 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0) 0x100bab4#64 1
    (fun _ => len) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp; done)
    (fun T hT => ?_)
  refine stR hT hlt 0xaab4 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) 0x100bab8#64 0
    (fun _ => base) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp; done)
    (fun T hT => ?_)
  refine sLd hT hlt 0xaab8 .W32 .W32 19 (.Offset (.gpr 21#5) 0#64) errnoAddr
    (fun b => BitVec.setWidth 64 ((U b).mem.read32 errnoAddr)) rfl (fun b => by simp [(hT b).regs])
    (fun b => Q772.canRead_rw (herr b)) (fun b => by simp) (fun T hT => ?_)
  refine stR hT hlt 0xaabc (.bl 0x17e8#64) 0x100d2a4#64 30 (fun _ => 0x100bac0#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine munmapRun3 (A := base) (Ln := len) (r := 0x100bac0#64) hk hT (fun b => by simp)
    (fun b => by simp) (fun b => by simp) hlt hal h40 hvm hW hvz hvrw
    (by rw [ut]; exact hA0') hL' (by rw [ut, pau hLa]; exact hF)
    (fun b => by
      rw [ut, pau hLa]
      refine Q812R3S.allPerm_of (fun i hi => ?_)
      have hin : InRange base len.toNat (base + BitVec.ofNat 64 i) := by
        unfold InRange; rw [toNat_addc _ i (by omega)]; omega
      rw [(hRw b _ hin).1]; rfl)
    (fun a ha => by rw [ut, pau hLa, ← inRange_sub hF]; exact hD a ha)
    (fun T U' M W1 hrg hos KM W2 hT => ?_)
  -- the kernel's `munmap`
  have KS : ∀ b, execMunmap (U' b) = ((((U' b).setMem ((U' b).mem.unmapNonFrozen base len.toNat)).setPhysMemAvail
      ((U' b).physMemAvail + (U' b).mem.countRw base len.toNat)).writeReg64 Reg.x0 0#64).advancePC := by
    intro b
    have hNF : (U' b).mem.allPerm (fun p => !p.frozen) base len.toNat = true := by
      refine Q812R3S.allPerm_of (fun i hi => ?_)
      have hin : InRange base len.toNat (base + BitVec.ofNat 64 i) := by
        unfold InRange; rw [toNat_addc _ i (by omega)]; omega
      rw [(W1 b).perm, (hRw b _ hin).1]; rfl
    have := munmap_succ (U' b) (by rw [(hrg b).1, ut]; exact hA0') (by rw [(hrg b).2]; exact hL')
      (by rw [(hrg b).1, (hrg b).2, ut, pau hLa]; exact hF)
      (by rw [(hrg b).1, (hrg b).2, ut, pau hLa]; exact hNF)
    rw [(hrg b).1, (hrg b).2, ut, pau hLa] at this
    exact this
  have CK : ∀ b a, ¬ InRange base len.toNat a →
      (wrapSvcState (U' b) (k (U' b))).mem.cells a = (U' b).mem.cells a := fun b a ha => by
    rw [KM b, KS b]
    exact munmap_cells_out _ _ _ _ _ a (by rw [← inRange_sub hF]; exact ha)
  have CI : ∀ b a, InRange base len.toNat a → (wrapSvcState (U' b) (k (U' b))).mem.cells a = none :=
    fun b a ha => by
      rw [KM b, KS b]
      exact munmap_cells_in _ _ _ _ _ a ((inRange_sub hF).1 ha)
        (by rw [(W1 b).perm, (hRw b a ha).1]; rfl)
  have hwE : ∀ b, Q772.RwN (M b) errnoAddr 4 := fun b i hi =>
    (W2 b).isRw (cells_isRw (CK b _ (hE i hi).1) ((W1 b).isRw (herr b i hi)))
  refine sSt hT hlt 0xaac0 .W32 (.gpr 19#5) (.Offset (.gpr 21#5) 0#64) errnoAddr
    (fun b => BitVec.setWidth 64 ((U b).mem.read32 errnoAddr)) rfl
    (fun b => by simp [(hT b).regs, muRegs]) (fun b => hwE b) (fun b => by simp [(hT b).regs, muRegs])
    (fun b => Q772.code_write32 _ (hT b).code (hwE b)) (fun T hT => ?_)
  refine stJ hT hlt 0xaac4 (.b 0xffffffffffffff8c#64) 0x100ba50#64 rfl
    (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
  have hT' : ∀ b, SV (U b) (T b) 0x100ba50#64 B ((M b).write32 errnoAddr ((U b).mem.read32 errnoAddr))
      _ none (k (U' b)).os := fun b => (hT b).cast rfl rfl (by show Mem.write32 _ _ _ = _; simp)
        (fun _ => rfl)
  refine H T _ _ _ hT' (fun b => by simp [muRegs]) (fun b j h1 h2 => ?_) (fun b => ?_)
  · have : j ≠ 0#5 := by rintro rfl; simp at h1
    have : j ≠ 1#5 := by rintro rfl; simp at h1
    have : j ≠ 2#5 := by rintro rfl; simp at h1
    have : j ≠ 3#5 := by rintro rfl; simp at h1
    have : j ≠ 8#5 := by rintro rfl; simp at h1
    have : j ≠ 19#5 := by rintro rfl; simp at h1
    have : j ≠ 20#5 := by rintro rfl; simp at h1
    have : j ≠ 21#5 := by rintro rfl; simp at h1
    have : j ≠ 30#5 := h2
    simp [muRegs, *]
  -- the memory and the OS state
  have WF := Q772.Wrote.w32 (A := fun a => ∃ i < 4, a = errnoAddr + BitVec.ofNat 64 i)
    (m := M b) (a := errnoAddr) ((U b).mem.read32 errnoAddr) (fun i hi => ⟨i, hi, rfl⟩) (hwE b)
  have RB : ∀ x, ((M b).write32 errnoAddr ((U b).mem.read32 errnoAddr)).read8 x = (M b).read8 x :=
    write32_back (M b) (U b).mem errnoAddr (fun i hi => by
      rw [(W2 b).rd _ (hE i hi).2, cells_read8 (CK b _ (hE i hi).1), (W1 b).rd _ (hE i hi).2])
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have A1 := Ag.of_cells (CK b a ha)
    refine ⟨by rw [WF.perm, (W2 b).perm, A1.1, (W1 b).perm],
      by rw [WF.vm, (W2 b).vm, A1.2.1, (W1 b).vm], fun hw => ?_⟩
    rw [RB, (W2 b).rd _ hw, A1.2.2, (W1 b).rd _ hw]
  · have N := none_cells (CI b a ha)
    have hw : ¬ Win B 0x40 a := fun h => hD a h ha
    exact ⟨by rw [WF.perm, (W2 b).perm, N.1], by rw [WF.vm, (W2 b).vm, N.2.1],
      by rw [RB, (W2 b).rd _ hw, N.2.2]⟩
  · rw [KM b, KS b]
    show { (U' b).os with physMemAvail := (U' b).os.physMemAvail + (U' b).mem.countRw base len.toNat } = _
    unfold Mem.countRw
    rw [hos b, countPerm_congr (fun a => (W1 b).perm a)]

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the state after `nontrivial_free`

`SC`: what the slow path has after `nontrivial_free` returned (the call's state `T1`, its return
`U`, the contract's output `wo`); the freed mapping's facts (`fm_rng`); bytes outside the slow
path's footprint agree with the entry's.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

theorem imageLoaded_ag {s s' : State} (h : ImageLoaded s)
    (hA : ∀ x, ¬ Ag s.mem s'.mem x → IsRw s.mem x ∧ ¬ InImage x) : ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    by_cases hg : Ag s.mem s'.mem (r.start + BitVec.ofNat 64 i)
    · exact ⟨hg.1.trans a, Q812W2.mr_of hg.1 hg.2.1 b, hg.2.2.trans c⟩
    · exfalso
      have hp := (hA _ hg).1.1
      rw [a] at hp
      have e : r.perm = Perm.rw := Option.some.inj hp
      rw [e] at hfr; exact absurd hfr (by decide)
  · obtain ⟨a, b, c⟩ := h.2 i hi
    by_cases hg : Ag s.mem s'.mem (gotAddr + BitVec.ofNat 64 i)
    · exact ⟨hg.1.trans a, Q812W2.mr_of hg.1 hg.2.1 b, hg.2.2.trans c⟩
    · exfalso
      refine (hA _ hg).2 (Q812W2.img_got ?_)
      have hi' : i < 0x68 := hi
      unfold InGot
      rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
      exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}

/-- The stack below the frame lies below the entry `sp`. -/
theorem FC.winB (c : FC env p s e st rs) (b : Bool) (a : BitVec 64)
    (ha : Win ((s false).sp + 0xffffffffffffffd0#64) 0x40 a) :
    stackBelow p.stackLo (s b).sp a ∧ IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
  obtain ⟨hBn, -⟩ := c.B
  have hk := c.stk' b
  have hb : stackBelow p.stackLo (s b).sp a := by
    unfold Win at ha; unfold stackBelow; rw [c.sp b]; rw [hBn] at ha; omega
  have := (c.stk b).2.2 a hb
  exact ⟨hb, this.1, this.2, c.oth b a hb⟩

theorem FC.winS (c : FC env p s e st rs) (b : Bool) (a : BitVec 64) (ha : Win (s false).sp 0x30 a) :
    stackBelow p.stackLo (s b).sp a := ((c.stk' b).2.2 a ha).1

/-- The freed mapping: aligned, below `2^48`, read-write at the entry, off the live blocks left,
`others`, the image and the regions left. -/
theorem fm_rng (c : FC env p s e st rs) (V : VS st g idx aid e.2 off) {st' : MallocngState}
    {base len : BitVec 64}
    (hfm : FreedMap env (p.L.eraseIdx p.idx) (sV st g idx (vHdr off)) st' rs base len) :
    len.toNat % 4096 = 0 ∧ (len ≠ 0#64 → base.toNat + len.toNat ≤ 2 ^ 48 ∧ base.toNat % 4096 = 0) ∧
    (∀ b a, InRange base len.toNat a → IsRw (s b).mem a) ∧
    ∀ a, InRange base len.toNat a → ¬ InLive (p.L.eraseIdx p.idx) a ∧ ¬ env.others a ∧
      ¬ InImage a ∧ ¬ InMRegion st' rs a := by
  obtain ⟨-, -, -, -, -, -, hc⟩ := hfm
  rcases hc with hz | ⟨g0, hg0, hmp, hb, hl, -, hr⟩
  · subst hz
    refine ⟨by simp, fun h => absurd rfl h, fun b a ha => ?_, fun a ha => ?_⟩ <;>
      (unfold InRange at ha; simp at ha; omega)
  · obtain ⟨x, hx, rfl⟩ := mem_sU hg0
    have Sx := sameL (idx := idx) (ns := .free (some (vHdr off))) (fm := g.freedMask) V.hsi V.hg hx
    rw [Sx.mp] at hmp hl; rw [Sx.ga] at hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, _⟩ := si_wf V.hsi x hx
    obtain ⟨_, _, h3, _, h5⟩ := h12 hmp
    unfold PURE_USER_VA_LIMIT at h5
    have hF : base.toNat + len.toNat ≤ 2 ^ 48 := by rw [hb, hl]; exact h5
    refine ⟨by rw [hl]; omega, fun _ => ⟨hF, by rw [hb]; exact h3⟩, fun b a ha => ?_, hr⟩
    have hrw := (((c.mv b).2.2.2.1.2.2.2.1 x hx).2.2.2.2.2.2.2.2.2.2.2.1 hmp).2
    have h1 := (inRange_sub hF).1 ha
    have e : a = x.groupAddr + BitVec.ofNat 64 (a - base).toNat := by
      rw [← hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [e]; exact hrw _ (by rw [← hl]; exact h1)

end

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}
  {T1 U : Bool → State} {u1 : Bool → BitVec 5 → BitVec 64} {gPos : Nat} {wo : MOut}

/-- The slow path after `nontrivial_free` returned: `T1` the call's state, `U` its return, `wo`
the contract's output. -/
structure SC (env : HeapEnv) (p : HeapArgs) (s : Bool → State) (e : BitVec 64 × Nat)
    (st : MallocngState) (rs : List (BitVec 64 × Nat)) (g : GroupDesc) (idx aid off : Nat)
    (T1 U : Bool → State) (u1 : Bool → BitVec 5 → BitVec 64) (gPos : Nat) (wo : MOut) : Prop where
  c : FC env p s e st rs
  V : VS st g idx aid e.2 off
  hP : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1
  hT1 : ∀ b, SV (s b) (T1 b) 0x100b320#64 ((s false).sp + 0xffffffffffffffd0#64)
    (vMem (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) e.1) (u1 b) none (s b).os
  hu1 : ∀ b (j : BitVec 5), 22 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → u1 b j = (s b).regs.read j
  il : ∀ b, ImageLoaded (U b)
  low : Arm64Ct.LowEq (mSecOut (pNF p (s false) (sV st g idx (vHdr off)) rs gPos idx)
    (fun i => i = 0#5 ∨ i = 1#5) (T1 false)) (U false) (U true)
  post : ∀ b, EnvKept (T1 b) (U b) ∧ (U b).dit = (T1 b).dit ∧
    PostNF env (pNF p (s false) (sV st g idx (vHdr off)) rs gPos idx) wo (T1 b) (U b)
  anl : ∀ b, AvailNotLazy (U b) wo.st

theorem SC.X (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) :
    GX env st rs p.L g idx aid e.2 off :=
  ⟨h.V.hsi, (h.c.mv false).2.2.2.2.1, (h.c.mv false).2.2.2.2.2.1, h.V.hg, h.V.hidx, h.V.hs⟩

theorem SC.W1 (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) (b : Bool) :
    Q772.Wrote (fun a => Win (s false).sp 0x30 a ∨ vW e.1 a) (s b).mem (T1 b).mem := by
  rw [(h.hT1 b).mem]; exact slow_wrote h.c h.X h.hP b

theorem SC.pnf (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) (b : Bool) :
    PostNF env (pNF p (s false) (sV st g idx (vHdr off)) rs gPos idx) wo (T1 b) (U b) :=
  (h.post b).2.2

theorem SC.pv (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) (b : Bool) (a : BitVec 64) :
    (U b).mem.perm a = (s b).mem.perm a ∧ (U b).mem.vmMeta a = (s b).mem.vmMeta a :=
  ⟨((h.pnf b).2.1 a).1.trans ((h.W1 b).perm a), ((h.pnf b).2.1 a).2.trans ((h.W1 b).vm a)⟩

theorem SC.reg (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) (b : Bool) (i : BitVec 5)
    (hi : i = 0#5 ∨ i = 1#5) : (U b).regs.read i = (U false).regs.read i := by
  cases b
  · rfl
  · refine (h.low.1 i ?_).symm
    rcases hi with rfl | rfl <;> simp [mSecOut, Arm64Ct.Secrets.afterCall, pNF, secNF]

theorem SC.fm (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) (b : Bool) :
    FreedMap env (p.L.eraseIdx p.idx) (sV st g idx (vHdr off)) wo.st rs
      ((U false).regs.read 0#5) ((U false).regs.read 1#5) := by
  have h1 : FreedMap env (p.L.eraseIdx p.idx) (sV st g idx (vHdr off)) wo.st rs
      ((U b).regs.read 0#5) ((U b).regs.read 1#5) := (h.pnf b).2.2.2.2.2.2.2.2.2
  rwa [h.reg b 0#5 (Or.inl rfl), h.reg b 1#5 (Or.inr rfl)] at h1

/-- Bytes off `nontrivial_free`'s footprint. -/
theorem SC.nmfp (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) (b : Bool) (a : BitVec 64)
    (h1 : (InLive p.L a ∧ ¬ InRange e.1 e.2 a) ∨ env.others a ∨ InImage a) (h2 : ¬ HeapStatic a)
    (h3 : ¬ stackBelow p.stackLo ((s false).sp + 0xffffffffffffffd0#64) a) (h4 : ¬ InErrno a) :
    ¬ MFp (p.L.eraseIdx p.idx) (sV st g idx (vHdr off)) rs [] p.stackLo (T1 b) a := by
  have hv := h.c.mv b
  have hsep := msepL (idx := idx) (ns := .free (some (vHdr off))) (fm := g.freedMask)
    (N := st.nextAllocId) h.V.hsi h.V.hg hv.2.2.2.2.1
  rintro (⟨hr, hl, -⟩ | hs | ⟨hn, hi⟩ | hb | he)
  · obtain ⟨-, -, ho, himg⟩ := hsep.1 a hr
    rcases h1 with ⟨l, ne⟩ | o | im
    · exact hl (inLive_erase h.c.he l ne)
    · exact ho o
    · exact himg im
  · exact h2 hs
  · rw [(h.W1 b).perm] at hn
    rcases h1 with ⟨⟨f, hf, hfr⟩, -⟩ | o | im
    · have := ((hv.2.2.2.2.2.2.1.2 f hf).2 a hfr).1.1
      rw [this] at hn; cases hn
    · have := hv.2.2.2.2.2.2.2.2.2.2.2.2.1 a o
      rw [hn] at this; cases this
    · exact hi im
  · exact h3 (by rw [(h.hT1 b).sp] at hb; exact hb)
  · exact h4 he

theorem SC.agU (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) (b : Bool) (a : BitVec 64)
    (hm : ¬ MFp (p.L.eraseIdx p.idx) (sV st g idx (vHdr off)) rs [] p.stackLo (T1 b) a)
    (hw : ¬ (Win (s false).sp 0x30 a ∨ vW e.1 a)) : Ag (s b).mem (U b).mem a := by
  obtain ⟨y1, y2, y3⟩ := (h.pnf b).1.2.1 a hm
  exact ⟨y1.trans ((h.W1 b).perm a), y2.trans ((h.W1 b).vm a), y3.trans ((h.W1 b).rd a hw)⟩

/-- The frame's bytes survive `nontrivial_free`. -/
theorem SC.frU (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) (b : Bool) (a : BitVec 64)
    (ha : Win (s false).sp 0x30 a) : (U b).mem.read8 a = (T1 b).mem.read8 a := by
  have hk := (h.c.stk' b).2.2 a ha
  obtain ⟨hBn, -⟩ := h.c.B
  refine ((h.pnf b).1.2.1 a (h.nmfp b a (Or.inr (Or.inl hk.2.2.2))
    (fun hs => hk.2.2.1 (heapStatic_image hs)) ?_ (fun he => hk.2.2.1 (errno_image he)))).2.2
  unfold stackBelow; unfold Win at ha; rw [hBn]; omega

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the slow path's stop

`finalS`: `QF` at the return after `nontrivial_free`, the `munmap` of the mapping it handed back
(`UZ`), and the epilogue.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}
  {T1 U : Bool → State} {u1 : Bool → BitVec 5 → BitVec 64} {gPos : Nat} {wo : MOut}

/-- The level-2 view with no `meta` in flight and `AvailNotLazy` gives `MInv_v4`. -/
theorem l2_to_minv4 {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (h1 : StateInv st) (h2 : MExtraInv st) (h3 : NoEmptyTrimmed st)
    (hb : MBody env L st rs [] s) (ha : MAcct L R b n t st rs s) (hy : AvailNotLazy s st) :
    MInv_v4 env L R b n t s := by
  obtain ⟨h4, h5, h6, h7, h8, x1, x2, x3, x4, x5, -, h10, h11⟩ := hb
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, ha, h10, h11, ⟨x1, x2, x3, x4, x5⟩, hy⟩

theorem finalS (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo)
    {M : Bool → Memory} {O : Bool → LinuxOsState} {T : Bool → State}
    {R : Bool → BitVec 5 → BitVec 64}
    (hZ : ∀ b, UZ (U b) (M b) (O b) ((U false).regs.read 0#5) ((U false).regs.read 1#5).toNat
      ((s false).sp + 0xffffffffffffffd0#64))
    (hT : ∀ b, SV (U b) (T b) ((s b).regs.read 30) (s b).sp (M b) (R b) none (O b))
    (hR : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 30 → R b j = (s b).regs.read j)
    (hR31 : ∀ b, R b 31#5 = (U b).regs.read 31#5) (hR0 : ∀ b, R b 0#5 = 0#64) :
    QF env p s T := by
  have c := h.c
  obtain ⟨hBn, hB⟩ := c.B
  have FM := h.fm false
  obtain ⟨F1, F2, F3, F4⟩ := fm_rng c h.V FM
  generalize (U false).regs.read 0#5 = base at hZ FM F1 F2 F3 F4
  generalize (U false).regs.read 1#5 = len at hZ FM F1 F2 F3 F4
  -- perms off the range
  have AM : ∀ b a, ¬ InRange base len.toNat a →
      (M b).perm a = (s b).mem.perm a ∧ (M b).vmMeta a = (s b).mem.vmMeta a := fun b a ha =>
    ⟨((hZ b).1 a ha).1.trans (h.pv b a).1, ((hZ b).1 a ha).2.1.trans (h.pv b a).2⟩
  have NR : ∀ a, (InLive p.L a ∧ ¬ InRange e.1 e.2 a) ∨ env.others a ∨ InImage a →
      ¬ InRange base len.toNat a := by
    intro a h1 hr
    obtain ⟨l, o, i, -⟩ := F4 a hr
    rcases h1 with ⟨x, y⟩ | x | x
    · exact l (inLive_erase c.he x y)
    · exact o x
    · exact i x
  -- bytes off the call's footprint
  have AgSM : ∀ b a, ¬ HeapCallFp env p.L p.stackLo (s b) (InRange e.1 e.2) a →
      Ag (s b).mem (M b) a := by
    intro b a ha
    have hx : ¬ InRange e.1 e.2 a := fun hh => ha (Or.inr (Or.inr (Or.inr (Or.inr hh))))
    have h1 : (InLive p.L a ∧ ¬ InRange e.1 e.2 a) ∨ env.others a ∨ InImage a := by
      by_cases l : InLive p.L a
      · exact Or.inl ⟨l, hx⟩
      by_cases o : env.others a
      · exact Or.inr (Or.inl o)
      by_cases i : InImage a
      · exact Or.inr (Or.inr i)
      exact absurd (Or.inl ⟨l, o, i⟩) ha
    have h2 : ¬ HeapStatic a := fun hh => ha (Or.inr (Or.inl hh))
    have h3 : ¬ stackBelow p.stackLo (s b).sp a := fun hh => ha (Or.inr (Or.inr (Or.inl hh)))
    have h4 : ¬ InErrno a := fun hh => ha (Or.inr (Or.inr (Or.inr (Or.inl hh))))
    have h3' : ¬ stackBelow p.stackLo ((s false).sp + 0xffffffffffffffd0#64) a := by
      unfold stackBelow at *; rw [hBn]; rw [c.sp b] at h3; omega
    have hw : ¬ (Win (s false).sp 0x30 a ∨ vW e.1 a) := by
      rintro (w | w)
      · exact h3 (c.winS b a w)
      · exact ha (fA_facts c h.X h.hP b a (Or.inr (Or.inl w))).1
    have A1 := h.agU b a (h.nmfp b a h1 h2 h3' h4) hw
    have hr := NR a h1
    have hwb : ¬ Win ((s false).sp + 0xffffffffffffffd0#64) 0x40 a := fun w => h3 (c.winB b a w).1
    exact A1.trans ⟨((hZ b).1 a hr).1, ((hZ b).1 a hr).2.1, ((hZ b).1 a hr).2.2 hwb⟩
  -- the image
  have hld : ∀ b, ImageLoaded (T b) := fun b => by
    refine imageLoaded_ag (h.il b) (fun x hx => ?_)
    rw [(hT b).mem] at hx
    by_cases hr : InRange base len.toNat x
    · exact ⟨Q772.isRw_congr (h.pv b x) (F3 b x hr), (F4 x hr).2.2.1⟩
    · by_cases hw : Win ((s false).sp + 0xffffffffffffffd0#64) 0x40 x
      · have := c.winB b x hw
        exact ⟨Q772.isRw_congr (h.pv b x) this.2.1, this.2.2.1⟩
      · exact absurd ⟨((hZ b).1 x hr).1, ((hZ b).1 x hr).2.1, ((hZ b).1 x hr).2.2 hw⟩ hx
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  obtain ⟨nr, nvl, nvh, nf, np, nv, nm, nsp, npc, ntp, nfp, ndit, nex, nst, nos⟩ := h.low
  refine ⟨fun b => Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩, hld false, hld true, (), ?_,
    fun b => ?_⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [heapSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h31 : i = 31#5
      · subst h31
        rw [hR31, hR31]
        exact nr 31#5 (by simp [mSecOut, Arm64Ct.Secrets.afterCall, pNF, secNF]; exact hi.1)
      by_cases h19 : 19 ≤ i.toNat
      · have : i.toNat ≤ 30 := by
          have := i.isLt
          have : i.toNat ≠ 31 := fun e => h31 (BitVec.eq_of_toNat_eq e)
          omega
        rw [hR false i h19 this, hR true i h19 this]; exact lr i hi.1
      · have : i = 0#5 := hi.2 (by omega)
        subst this; rw [hR0, hR0]
    · rw [(hT false).vregs, (hT true).vregs]; exact nvl i hi
    · rw [(hT false).mem, (hT true).mem]
      by_cases hr : InRange base len.toNat a
      · rw [((hZ false).2.1 a hr).1, ((hZ true).2.1 a hr).1]
      · rw [((hZ false).1 a hr).1, ((hZ true).1 a hr).1]; exact np a
    · rw [(hT false).mem, (hT true).mem]
      by_cases hr : InRange base len.toNat a
      · rw [((hZ false).2.1 a hr).2.1, ((hZ true).2.1 a hr).2.1]
      · rw [((hZ false).1 a hr).2.1, ((hZ true).1 a hr).2.1]; exact nv a
    · rw [(hT false).mem, (hT true).mem]
      have ha' : ¬ p.sec.mem a ∧ ¬ stackBelow p.stackLo (s false).sp a := by
        simp only [heapSecOut, Arm64Ct.Secrets.afterCall, not_or] at ha; exact ha
      by_cases hr : InRange base len.toNat a
      · rw [((hZ false).2.1 a hr).2.2, ((hZ true).2.1 a hr).2.2]
      have hw : ¬ Win ((s false).sp + 0xffffffffffffffd0#64) 0x40 a := fun w =>
        ha'.2 (c.winB false a w).1
      rw [((hZ false).1 a hr).2.2 hw, ((hZ true).1 a hr).2.2 hw]
      refine nm a ?_
      rintro ((hs | hs) | hs)
      · exact ha'.1 hs
      · exact ha'.2 (c.winS false a hs)
      · apply ha'.2
        simp only [pNF] at hs
        rw [(h.hT1 false).sp] at hs
        unfold stackBelow at *; rw [hBn] at hs; omega
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 c.sec30
    · rw [(hT false).tp, (hT true).tp]; exact ntp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact nfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact nex
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os, (hZ false).2.2, (hZ true).2.2]
      obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := nos
      refine ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, ?_⟩
      show (U false).os.physMemAvail + (U false).mem.countRw base len.toNat =
        (U true).os.physMemAvail + (U true).mem.countRw base len.toNat
      unfold Mem.countRw
      rw [o11, countPerm_congr np]
  · have hTb := hT b
    have hpn := h.pnf b
    obtain ⟨⟨ar1, ar2, ar3, ar4, ar5⟩, mf, pk, ob1, ob2, ob3, ob4, ob5, ob6, ob7⟩ := hpn.1
    obtain ⟨-, -, hph, hbrk, hrs, hsi', hme', hnet', hmb, -⟩ := hpn
    have hos1 := (h.hT1 b).os
    refine ⟨⟨?_, fun a ha => ?_, fun a ha => ?_⟩, by rw [hTb.dit, c.dit b], e, c.he,
      ⟨⟨hTb.status, hTb.pc, hTb.sp, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩, fun a ha => ?_,
        fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hTb.tp, (h.post b).1.1, (h.hT1 b).tp]
    · rw [hTb.mem]; exact AM b a (NR a (Or.inr (Or.inr ha)))
    · have hi := Q812W2.img_frozen ha
      have hr := NR a (Or.inr (Or.inr hi))
      have hw : ¬ Win ((s false).sp + 0xffffffffffffffd0#64) 0x40 a := fun w => (c.winB b a w).2.2.1 hi
      rw [hTb.mem, ((hZ b).1 a hr).2.2 hw, (h.post b).1.2.2 a ha,
        (h.W1 b).rd a (fun w => slow_img c h.X h.hP b a w hi)]
    · rw [hTb.regs]; exact hR b i h1 (by omega)
    · rw [hTb.vregs, ar5 i h1 h2, (h.hT1 b).vregs]
    · have A := AgSM b a ha
      rw [hTb.mem]; exact ⟨A.1, A.2.1, A.2.2⟩
    · rw [hTb.mem]
      refine AM b a (NR a ?_)
      rcases ha with o | ⟨l, n⟩
      · exact Or.inr (Or.inl o)
      · exact Or.inl ⟨l, n⟩
    · rw [hTb.os, (hZ b).2.2]; exact ob1.trans (by rw [hos1])
    · rw [hTb.os, (hZ b).2.2]; exact ob2.trans (by rw [hos1])
    · rw [hTb.os, (hZ b).2.2]; exact ob3.trans (by rw [hos1])
    · rw [hTb.os, (hZ b).2.2]; exact ob4.trans (by rw [hos1])
    · rw [hTb.os, (hZ b).2.2]; exact ob5.trans (by rw [hos1])
    · rw [hTb.os, (hZ b).2.2]; exact ob6.trans (by rw [hos1])
    · rw [hTb.os, (hZ b).2.2]; exact ob7.trans (by rw [hos1])
    -- the representation
    have hmb' : MBody env (p.L.eraseIdx p.idx) wo.st rs [] (U b) := hmb
    have hv := c.mv b
    have hinit : wo.st.initDone ≠ 0 := by
      rw [FM.2.2.1]
      show st.initDone ≠ 0
      intro h0
      have hL := (hv.2.2.2.2.2.2.2.1 h0).1
      have := c.he; rw [hL] at this; simp [blockAt] at this
    have hmbT : MBody env (p.L.eraseIdx p.idx) wo.st rs [] (T b) := by
      refine mbody_ag hsi' hinit (fun a ha => ?_) (fun a o => ?_) (by rw [hTb.os, (hZ b).2.2])
        (by rw [hTb.os, (hZ b).2.2]) hmb'
      · have hsepw := hmb'.2.1
        have hr : ¬ InRange base len.toNat a := fun hr => by
          obtain ⟨l, o, i, r⟩ := F4 a hr
          rcases ha with x | x | x
          · exact r x
          · exact i x
          · exact l x
        have hw : ¬ Win ((s false).sp + 0xffffffffffffffd0#64) 0x40 a := fun w => by
          have := c.winB b a w
          rcases ha with x | x | x
          · exact (hsepw.1 a x).2.2.1 this.2.2.2
          · exact this.2.2.1 x
          · obtain ⟨f, hf, hfr⟩ := inLive_of_erase x
            exact (((hv.2.2.2.2.2.2.1.2 f hf).2 a hfr).2.1) this.2.2.2
        rw [hTb.mem]; exact ⟨((hZ b).1 a hr).1, ((hZ b).1 a hr).2.1, ((hZ b).1 a hr).2.2 hw⟩
      · rw [hTb.mem]; exact ((hZ b).1 a (NR a (Or.inr (Or.inl o)))).1
    obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hv.2.2.2.2.2.2.2.2.1
    have s1 : p.b + freePhysRefund e.2 + ((p.L.eraseIdx p.idx).map fun e => mallocPhysCost e.2).sum ≤ Bh := by
      have hs1 := Q812Re.sum_erase (fun r => mallocPhysCost r) c.he
      simp only [freePhysRefund] at hs1 ⊢; omega
    have s2 : p.n + mapCountCost e.2 + ((p.L.eraseIdx p.idx).map fun e => mapCountCost e.2).sum ≤ Nh := by
      have hs2 := Q812Re.sum_erase (fun r => mapCountCost r) c.he
      omega
    have s3 : p.t + mapByteCost e.2 + ((p.L.eraseIdx p.idx).map fun e => mapByteCost e.2).sum ≤ Th := by
      have hs3 := Q812Re.sum_erase (fun r => mapByteCost r) c.he
      omega
    have hcnt : (U b).mem.countRw base len.toNat = len.toNat := by
      unfold Mem.countRw
      refine countPerm_all (fun i hi => ?_)
      have hL0 : len ≠ 0#64 := by rintro rfl; simp at hi
      have hF := (F2 hL0).1
      have hin : InRange base len.toNat (base + BitVec.ofNat 64 i) := by
        unfold InRange; rw [toNat_addc _ i (by omega)]; omega
      rw [(Q772.isRw_congr (h.pv b _) (F3 b _ hin)).1]; rfl
    have e1 : (U b).os.physMemAvail = (s b).os.physMemAvail := by
      have := hph
      rw [show (U b).physMemAvail = (U b).os.physMemAvail from rfl,
        show (T1 b).physMemAvail = (T1 b).os.physMemAvail from rfl, hos1] at this
      exact this
    have e2 := FM.1
    have e3 : mPhys (sV st g idx (vHdr off)) = mPhys st := physL h.V.hsi h.V.hg
    -- the uncarved `meta_area` pages lie in the last reservation, off the unmapped range
    have hanlT : AvailNotLazy (T b) wo.st := by
      intro i hi
      have hpos : 0 < wo.st.availMetaAreas := by
        rcases Nat.eq_zero_or_pos wo.st.availMetaAreas with h0 | h0
        · rw [h0] at hi; omega
        · exact h0
      obtain ⟨r, hr, r1, r2⟩ := hmb'.2.2.2.2.2.2.2.1 hpos
      have hb := (hsi'.2.2.2.2.2.2.2.2.1 hpos).2.2
      unfold PURE_USER_VA_LIMIT at hb
      have hres : InReserve rs (wo.st.availMetaAreaBrk + BitVec.ofNat 64 i) := by
        refine ⟨r, List.mem_of_getLast? hr, ?_⟩
        unfold InRange
        rw [Q812Fr2.toNat_add_ofNat _ _ (by omega)]
        omega
      have hr' : ¬ InRange base len.toNat (wo.st.availMetaAreaBrk + BitVec.ofNat 64 i) := fun hr' =>
        (F4 _ hr').2.2.2 (Or.inr (Or.inr (Or.inl hres)))
      show (T b).mem.isLazyFree _ = false
      rw [hTb.mem, Q812X4.isLazyFree_congr ((hZ b).1 _ hr').2.1]
      exact h.anl b i hi
    refine l2_to_minv4 hsi' hme' hnet' hmbT ⟨Bh, Nh, Th, I0, T0, ivs, s1, s2, s3, ?_, a5, a6, ?_, a8, ?_⟩ hanlT
    · show _ ≤ (T b).os.physMemAvail + _
      rw [hTb.os, (hZ b).2.2]
      show _ ≤ (U b).os.physMemAvail + (U b).mem.countRw base len.toNat + _
      rw [hcnt, e1]
      have : Bh + heapInitReserve + vaReserveBytes Nh ≤ (s b).os.physMemAvail + mPhys st := a4
      omega
    · intro a ha hs
      rw [hTb.mem] at hs
      by_cases hr : InRange base len.toNat a
      · rw [((hZ b).2.1 a hr).1] at hs; simp at hs
      · rw [(AM b a hr).1] at hs
        rcases a7 a ha hs with hiv | hreg
        · exact Or.inl hiv
        · rcases FM.2.2.2.2.2.1 a ((regL h.V.hsi h.V.hg).2 hreg) with h' | h'
          · exact Or.inr h'
          · exact absurd h' hr
    · rw [FM.2.1]; exact a9

end

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): the slow path

`slowK'`: from `0x100ba70`, `__lock`'s check and the call to `nontrivial_free` (`runA70`,
`callNF`), the `__unlock` and the `munmap` of the mapping it returns (`afterNF`), the epilogue
(`epiRun`) and the stop (`finalS`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

theorem errno_wi2 {a : BitVec 64} (h : InErrno a) : InWritableImage a := by
  unfold InErrno InRange at h; unfold InWritableImage InRange
  have e : errnoAddr.toNat = 0x10110ac := rfl
  rw [e] at h; right
  have : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  rw [this]; omega

theorem errno_in {i : Nat} (hi : i < 4) : InErrno (errnoAddr + BitVec.ofNat 64 i) := by
  unfold InErrno InRange
  rw [Q772.toNat_add_of errnoAddr i (by show 0x10110ac + i < 2 ^ 64; omega)]
  have : errnoAddr.toNat = 0x10110ac := rfl
  omega

theorem vm_in {i : Nat} (hi : i < 8) : InVmlock (vmlockAddr + BitVec.ofNat 64 i) := by
  unfold InVmlock InRange
  rw [Q772.toNat_add_of vmlockAddr i (by show 0x1011e20 + i < 2 ^ 64; omega)]
  have : vmlockAddr.toNat = 0x1011e20 := rfl
  omega

theorem vm_wi {i : Nat} (hi : i < 8) : InWritableImage (vmlockAddr + BitVec.ofNat 64 i) := by
  unfold InWritableImage InRange; right
  rw [Q772.toNat_add_of vmlockAddr i (by show 0x1011e20 + i < 2 ^ 64; omega)]
  have : vmlockAddr.toNat = 0x1011e20 := rfl
  have : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  omega

theorem rd32_zero {m : Memory} {a : BitVec 64}
    (h : ∀ i, i < 4 → m.read8 (a + BitVec.ofNat 64 i) = 0#8) : m.read32 a = 0#32 := by
  unfold Mem.read32
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  rfl

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}
  {T1 U : Bool → State} {u1 : Bool → BitVec 5 → BitVec 64} {gPos : Nat} {wo : MOut}

/-- The frame's bytes at the epilogue. -/
theorem SC.frM (h : SC env p s e st rs g idx aid off T1 U u1 gPos wo) {M : Bool → Memory}
    {O : Bool → LinuxOsState} {base : BitVec 64} {n : Nat}
    (hZ : ∀ b, UZ (U b) (M b) (O b) base n ((s false).sp + 0xffffffffffffffd0#64))
    (hD : ∀ a, Win (s false).sp 0x30 a → ¬ InRange base n a) (b : Bool) (a : BitVec 64)
    (ha : Win (s false).sp 0x30 a) :
    (M b).read8 a = (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)).read8 a ∧ IsRw (M b) a := by
  obtain ⟨hBn, -⟩ := h.c.B
  have hk := (h.c.stk' b).2.2 a ha
  have hr := hD a ha
  have hw : ¬ Win ((s false).sp + 0xffffffffffffffd0#64) 0x40 a := by
    unfold Win at *; rw [hBn]; omega
  have hz := (hZ b).1 a hr
  refine ⟨?_, Q772.isRw_congr ⟨hz.1.trans (h.pv b a).1, hz.2.1.trans (h.pv b a).2⟩ hk.2.1⟩
  rw [hz.2.2 hw, h.frU b a ha, (h.hT1 b).mem]
  have hnv : ¬ vW e.1 a := fun hv => (h.X.sep (h.X.vw_reg (by rw [h.hP]; exact hv))).1 hk.2.2.2
  have hrep := (h.c.mv b).2.2.2.1
  obtain ⟨w1, -⟩ := fast_wrote2 h.c h.X h.hP b 0#32
  have hrw : ∀ a, vW e.1 a → IsRw (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)) a := fun a ha =>
    w1.isRw (h.X.vRw hrep (by rw [h.hP]; exact ha))
  have w2 := vMem_wrote (hrw _ (Or.inl rfl)) (hrw _ (Or.inr (Or.inl rfl))) (hrw _ (Or.inr (Or.inr rfl)))
  exact w2.rd a hnv

end

theorem slowK' {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} {e : BitVec 64 × Nat} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (c : FC env p s e st rs) : SlowK k env p s e st := by
  intro g idx aid off V hP hfull T w hw hw1920 hS
  obtain ⟨u, hu⟩ := bchoose hS
  obtain ⟨hBn, hB⟩ := c.B
  have hk0 := (c.stk' false).1
  have hk1 := (c.stk' false).2.1
  have hal0 := c.al false
  have hlt : ∀ b, ((s false).sp + 0xffffffffffffffd0#64).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, hBn]; omega
  have hv := c.mv false
  have X : GX env st rs p.L g idx aid e.2 off :=
    ⟨V.hsi, hv.2.2.2.2.1, hv.2.2.2.2.2.1, V.hg, V.hidx, V.hs⟩
  have W := fun b => slow_wrote c X hP b
  refine runA70 (E := s) (S := T) (w := u) (M := g.metaAddr) (idx := idx) (fun b => (hu b).1) hlt
    V.idx32 (fun b => by rw [(hu b).2 19#5 (by decide)]; exact (hw1920 b).1)
    (fun b => by rw [(hu b).2 20#5 (by decide)]; exact (hw1920 b).2)
    (fun b => ?_) (fun T1 hT1 => ?_)
  · rw [lk_eq]
    have hn : ¬ (Win (s false).sp 0x30 (libcAddr + 3#64) ∨ vW e.1 (libcAddr + 3#64)) := fun h =>
      slow_img c X hP b _ h image_l3
    exact ⟨by rw [(W b).rd _ hn]; exact (c.mv b).2.2.2.2.2.2.2.2.2.1,
      Q772.canRead_rw (rwN1 ((W b).isRw ((c.eok b).2.1 _ lk_w)))⟩
  obtain ⟨u1, hu1⟩ := bchoose hT1
  have hu1s : ∀ b (j : BitVec 5), 22 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
      u1 b j = (s b).regs.read j := by
    intro b j h1 h2 h3
    have h21 : j ≠ 21#5 := by rintro rfl; simp at h1
    rw [(hu1 b).2.2.2.2.2 j (by omega) h21 h3, (hu b).2 j (by omega), hw b j (by omega),
      pR_hi _ _ j (by omega) h2]
  refine callNF hk c V hP (T := T1) (u := u1) (fun b => (hu1 b).1) (fun b => (hu1 b).2.1)
    (fun b => (hu1 b).2.2.1) (fun b => (hu1 b).2.2.2.1)
    (fun h31 => by
      rw [hu1s false 31#5 (by decide) (by decide) (by decide),
        hu1s true 31#5 (by decide) (by decide) (by decide)]
      exact c.low.1 31#5 h31)
    (fun gPos wo U hgp hil hlow hpost hanl => ?_)
  have h : SC env p s e st rs g idx aid off T1 U u1 gPos wo :=
    ⟨c, V, hP, fun b => (hu1 b).1, hu1s, hil, hlow, hpost, hanl⟩
  have FM := h.fm false
  obtain ⟨F1, F2, F3, F4⟩ := fm_rng c V FM
  have hAR := fun b => (h.pnf b).1.1
  have hmb : ∀ b, MBody env (p.L.eraseIdx p.idx) wo.st rs [] (U b) := fun b =>
    (h.pnf b).2.2.2.2.2.2.2.2.1
  have hlk : ∀ b, U32At (U b).mem mallocLockAddr 0#32 := fun b => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _⟩ := (hmb b).1.1
    exact hl
  have hU : ∀ b, SV (U b) (U b) 0x100ba94#64 ((s false).sp + 0xffffffffffffffd0#64) (U b).mem
      (fun j => (U b).regs.read j) none (U b).os := fun b =>
    { pc := by rw [(hAR b).2.1]; exact ((hu1 b).1.regs 30).trans (hu1 b).2.2.2.1
      sp := by rw [(hAR b).2.2.1, (hu1 b).1.sp]
      mem := rfl
      regs := fun j => rfl
      fl := fun _ hp => by cases hp
      vregs := rfl
      status := (hAR b).1
      dit := by rw [(hpost b).2.1, (hu1 b).1.dit]
      tp := rfl
      fpsr := rfl
      excl := rfl
      os := rfl
      code := Q772.code_of_loaded (hil b) }
  have hDf : ∀ a, Win (s false).sp 0x30 a →
      ¬ InRange ((U false).regs.read 0#5) ((U false).regs.read 1#5).toNat a := fun a ha hr =>
    (F4 a hr).2.1 ((c.stk' false).2.2 a ha).2.2.2
  refine afterNF (s := s) (Q := QF env p s) hk (U := U) (v := fun b j => (U b).regs.read j)
    (B := (s false).sp + 0xffffffffffffffd0#64) (base := (U false).regs.read 0#5)
    (len := (U false).regs.read 1#5)
    hU hlt (by rw [hBn]; omega) (by rw [hBn]; omega)
    (fun b => h.reg b 0#5 (Or.inl rfl)) (fun b => h.reg b 1#5 (Or.inr rfl))
    (fun b => ?_) (fun b => (Q812C.u32_read (hlk b)).1) (fun b => (Q812C.u32_read (hlk b)).2)
    (fun b => ?_) (fun b i hi => ?_) (fun b a ha => Q772.isRw_congr (h.pv b a) (c.winB b a ha).2.1)
    (fun i hi w => (c.winB false _ w).2.2.1 (vmlock_img (vm_in (by omega)))) (fun b => ?_)
    (fun b i hi => Q772.isRw_congr (h.pv b _) ((c.eok b).2.1 _ (vm_wi (by omega))))
    (fun hz => (F2 hz).1) F1 (fun hz => (F2 hz).2)
    (fun b a ha => Q772.isRw_congr (h.pv b a) (F3 b a ha))
    (fun a ha hr => (F4 a hr).2.1 (c.winB false a ha).2.2.2)
    (fun i hi => ⟨fun hr => (F4 _ hr).2.2.1 (errno_image (errno_in hi)),
      fun w => (c.winB false _ w).2.2.1 (errno_image (errno_in hi))⟩)
    (fun Z M O r hZ hr0 hr hUZ => ?_)
  · show (U b).regs.read 21#5 = mallocLockAddr
    rw [(hAR b).2.2.2.1 21#5 (by decide) (by decide)]
    exact ((hu1 b).1.regs 21#5).trans (hu1 b).2.2.2.2.1
  · rw [(hpost b).1.1, (hu1 b).1.tp]; exact (c.eok b).1
  · exact Q772.isRw_congr (h.pv b _) ((c.eok b).2.1 _ (errno_wi2 (errno_in hi)))
  · refine rd32_zero (fun i hi => ?_)
    have hvi := vm_in (i := i) (by omega)
    rw [(hpost b).1.2.2 _ (Or.inr (Or.inr (Or.inl hvi))),
      (h.W1 b).rd _ (fun w => slow_img c X hP b _ w (vmlock_img hvi))]
    exact (c.eok b).2.2 _ hvi
  -- the epilogue
  have hwin : ∀ o, o + 8 ≤ 0x30 → Q772.InSet (Win (s false).sp 0x30)
      ((s false).sp + 0xffffffffffffffd0#64 + BitVec.ofNat 64 o) 8 := fun o ho =>
    win_set (B := (s false).sp) (by rw [toNat_addc _ o (by have := (s false).sp.isLt; omega), hBn]) ho
      (by omega)
  have hrd : ∀ b o, o + 8 ≤ 0x30 →
      (M b).read64 ((s false).sp + 0xffffffffffffffd0#64 + BitVec.ofNat 64 o) =
        (pM (s b) ((s false).sp + 0xffffffffffffffd0#64)).read64
          ((s false).sp + 0xffffffffffffffd0#64 + BitVec.ofNat 64 o) := fun b o ho =>
    Q772.read64_congr (P := Win (s false).sp 0x30) (fun a ha => (h.frM hUZ hDf b a ha).1) _
      (hwin o ho)
  have hpm := fun b => pM_rd (s b) ((s false).sp + 0xffffffffffffffd0#64)
  have e8 : ∀ x : BitVec 64, x + 8#64 = x + BitVec.ofNat 64 8 := fun _ => rfl
  have e16 : ∀ x : BitVec 64, x + 0x10#64 = x + BitVec.ofNat 64 0x10 := fun _ => rfl
  have e24 : ∀ x : BitVec 64, x + 0x10#64 + 8#64 = x + BitVec.ofNat 64 0x18 := fun _ => by bv_omega
  have e32 : ∀ x : BitVec 64, x + 0x20#64 = x + BitVec.ofNat 64 0x20 := fun _ => rfl
  refine epiRun (E := U) hZ hB hlt (fun b => c.sp b) (by rw [hBn]; omega)
    (fun b => c.ra_ne b 0x100ba5c#64 (by decide) (by decide))
    (fun b o ho i hi => (h.frM hUZ hDf b _ (hwin o ho i hi)).2) (Y := (s false).regs.read 30)
    (fun b => by rw [e8, hrd b 8 (by omega), ← e8, (hpm b).2.1, c.x30 b]) (fun T' hT' => ?_)
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hT' b).status,
    by rw [(hT' b).pc, c.x30 b], by rw [(hT' b).sp, c.sp b]⟩))
    (finalS h hUZ (fun b => (hT' b).cast (c.x30 b).symm (c.sp b).symm rfl (fun _ => rfl))
    (fun b j h1 h2 => ?_) (fun b => ?_) (fun b => ?_))
  · unfold upd
    by_cases j30 : j = 30#5
    · subst j30; simp; exact (c.x30 b).symm
    by_cases j29 : j = 29#5
    · subst j29; simp
      have h := hrd b 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      rw [h]; exact (hpm b).1
    by_cases j21 : j = 21#5
    · subst j21; simp
      rw [e32, hrd b 0x20 (by omega), ← e32]; exact (hpm b).2.2.2.2
    by_cases j20 : j = 20#5
    · subst j20; simp
      rw [e24, hrd b 0x18 (by omega), ← e24]; exact (hpm b).2.2.2.1
    by_cases j19 : j = 19#5
    · subst j19; simp
      rw [e16, hrd b 0x10 (by omega), ← e16]; exact (hpm b).2.2.1
    simp only [j30, j29, j21, j20, j19, if_false]
    have h22 : 22 ≤ j.toNat := by
      have h1' : j.toNat ≠ 19 := fun h => j19 (BitVec.eq_of_toNat_eq h)
      have h2' : j.toNat ≠ 20 := fun h => j20 (BitVec.eq_of_toNat_eq h)
      have h3' : j.toNat ≠ 21 := fun h => j21 (BitVec.eq_of_toNat_eq h)
      omega
    have h29 : j.toNat ≤ 29 := by
      have : j.toNat ≠ 30 := fun h => j30 (BitVec.eq_of_toNat_eq h)
      omega
    rw [hr b j h22 j30]
    show (U b).regs.read j = _
    rw [(hAR b).2.2.2.1 j (by omega) h29, (hu1 b).1.regs j, hu1s b j h22 j29 j30]
  · unfold upd; simp; exact hr b 31#5 (by decide) (by decide)
  · unfold upd; simp; exact hr0 b

end Q812CF4

end
end

section
section
/-!
# q812 `__libc_free` (Brief M): `ChachaPolyCt.minv_libcFreeOk_nested_v4_dev`
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)

theorem slowK {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} {e : BitVec 64 × Nat} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (c : FC env p s e st rs) : SlowK k env p s e st :=
  slowK' hk c

theorem free_treach (k : State → State) (hk : KernelOk k) (env : HeapEnv) :
    ∀ (p : HeapArgs) (s : Bool → State), (∀ b, (s b).pc = 0x100b7d0#64) →
      (∀ b, (s b).status = .Running) → (∀ b, ImageLoaded (s b)) →
      (∀ b, ¬ Arm64Ct.CallStop (s b) (s b)) →
      (∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ returnSites freeAddr ++ [0x100cfb0#64] ∧
        ((MInv_v4 env p.L p.R p.b p.n p.t (s b) ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) (s b) ∧
          ∀ a, stackBelow p.stackLo (s b).sp a → env.others a) ∧
          ∃ e, blockAt p.L p.idx = some e ∧ (s b).regs.read 0 = e.1 ∧
            ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)) →
      Arm64Ct.LowEq p.sec (s false) (s true) →
      Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) s (QF env p s) := by
  intro p s hpc hrun hld _ hpre hlow
  obtain ⟨⟨hmi, hsecm, hs0, hs30, -, -⟩, e, he, -, hnsec⟩ := (hpre false).2.2.2.2
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hy⟩ := hmi
  have hmv' : MV env p.L p.R p.b p.n p.t st rs (s false) :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have h0 : ∀ b, (s b).regs.read 0 = e.1 := fun b => by
    obtain ⟨-, e', he', h0', -⟩ := (hpre b).2.2.2.2
    rw [he] at he'; cases he'; exact h0'
  have c : FC env p s e st rs :=
    { pc := hpc, run := hrun, ld := hld, eok := fun b => (hpre b).1, dit := fun b => (hpre b).2.1,
      al := fun b => (hpre b).2.2.1, ra := fun b => (hpre b).2.2.2.1,
      mv := fun b => by
        cases b
        · exact hmv'
        · exact mv_lowEq hsecm hlow hmv',
      anl := fun b => by
        cases b
        · exact hy
        · exact Q812X4.availNotLazy_vm hy (fun a => (hlow.2.2.2.2.2.1 a).symm),
      secm := hsecm, sec0 := hs0, sec30 := hs30, stk := fun b => (hpre b).2.2.2.2.1.2.2.2.2.1,
      oth := fun b => (hpre b).2.2.2.2.1.2.2.2.2.2, he := he, h0 := h0, nsec := hnsec, low := hlow }
  exact freeMain c (slowK hk c)

end Q812CF4

theorem ChachaPolyCt.minv_libcFreeOk_nested_v4_dev :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites freeAddr ++ [0x100cfb0#64]) InMain
        (kernelProgram k) 0x100b7d0#64
        (fun (p : HeapArgs) s => (MInv_v4 env p.L p.R p.b p.n p.t s ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a) ∧
          ∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
            ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
          HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
          MInv_v4 env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
            (p.t + mapByteCost e.2) s) := by
  intro k hk env
  unfold Arm64Ct.CtCall
  exact Arm64Ct.ctCallOut_of_treach k (Q812CF4.free_treach k hk env)

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites freeAddr ++ [0x100cfb0#64]) InMain
        (kernelProgram k) 0x100b7d0#64
        (fun (p : HeapArgs) s => (MInv_v4 env p.L p.R p.b p.n p.t s ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a) ∧
          ∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
            ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
          HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
          MInv_v4 env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
            (p.t + mapByteCost e.2) s) := by
  apply ChachaPolyCt.minv_libcFreeOk_nested_v4_dev <;> assumption

end
