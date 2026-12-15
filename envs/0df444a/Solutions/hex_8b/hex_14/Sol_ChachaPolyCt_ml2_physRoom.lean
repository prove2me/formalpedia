-- Prove2me | solution 1 for ChachaPolyCt.ml2_physRoom
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T23:01:22.003283+00:00
-- url     : https://prove2.me/submissions/14610b7b-9822-42e2-bee5-7531d4c93c49

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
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

/-! ## Geometry of groups -/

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


/-! ## User blocks -/


/-! ## Memory transfer -/

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2

end
end

section
section
/-!
# q812 level 2, pure statements: the injection of busy groups into user blocks

Every non-empty group `x` has a user slot (allocation id `aid`, request `req`) in its subtree
(`Q812My.sub_blk`); we pick one, `kf st x = (aid, req)`. Allocation ids are distinct across the
state (`StateInv`), so two groups with the same `aid` are ancestors-or-self of one group `y`, and the
ancestors of `y` form a chain (a group has one parent). So two distinct groups with the same `aid`
are comparable: they differ in nesting depth, and at most one of them has its own mapping. This
replaces `MSep`'s disjointness in `Q812My.mPhys_le`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812L2P

/-! ## From `Realloc3Y2` (copied: that file imports unfinished work) -/

theorem sum_inj {α β : Type} [DecidableEq β] (P : α → Prop) [DecidablePred P] (f : α → β)
    (c : β → Nat) : ∀ (l : List α) (M : List β),
    l.Pairwise (fun x y => P x → P y → f x ≠ f y) → (∀ x ∈ l, P x → f x ∈ M) →
    (l.map fun x => if P x then c (f x) else 0).sum ≤ (M.map c).sum
  | [], M, _, _ => by simp
  | x :: l, M, hp, hm => by
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : P x
    · rw [if_pos hx]
      have hxm := hm x (List.mem_cons_self) hx
      have hperm := (List.perm_cons_erase hxm).map c
      rw [hperm.sum_nat]
      simp only [List.map_cons, List.sum_cons]
      have := sum_inj P f c l (M.erase (f x)) hp.2 (fun y hy hPy =>
        (List.mem_erase_of_ne (fun e => hp.1 y hy hx hPy e.symm)).2 (hm y (List.mem_cons_of_mem _ hy) hPy))
      omega
    · rw [if_neg hx]
      have := sum_inj P f c l M hp.2 (fun y hy hPy => hm y (List.mem_cons_of_mem _ hy) hPy)
      omega

theorem sum_le3 {α : Type} (w a b : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, w x ≤ a x + b x) →
    (l.map w).sum ≤ (l.map a).sum + (l.map b).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self)
    have h2 := sum_le3 w a b l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sum_const_range (c : Nat) : ∀ n, ((List.range n).map fun _ => c).sum = n * c
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_const_range c n]
    simp [Nat.succ_mul]

/-! ## A user block in the subtree of a non-empty group -/

theorem not_empty {g : GroupDesc} (h : ¬ GroupEmpty g) :
    ∃ j, ∃ hj : j < g.slots.length, ∀ hd, g.slots[j] ≠ .free hd := by
  refine Classical.byContradiction fun hc => h fun sl hsl => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hsl
  refine Classical.byContradiction fun hn => hc ⟨j, hj, fun hd e => hn ⟨hd, e⟩⟩

theorem sub_blk {st : MallocngState} (hsi : StateInv st) (hx : MExtraInv st) :
    ∀ n, ∀ x ∈ st.groups, x.sc < n → ¬ GroupEmpty x →
      ∃ y ∈ st.groups, ∃ j, ∃ hj : j < y.slots.length, ∃ aid req off,
        y.slots[j] = .userAlloc aid req off ∧ (y = x ∨ Anc st x y) := by
  intro n
  induction n with
  | zero => intro x _ h; omega
  | succ n ih =>
    intro x hxg hlt hne
    obtain ⟨j, hj, hnf⟩ := not_empty hne
    have hw := wf_slot (si_wf hsi x hxg) j hj
    revert hnf hw
    cases hs : x.slots[j] with
    | free hd => intro hnf; exact absurd rfl (hnf hd)
    | userAlloc aid req off => intro _ _; exact ⟨x, hxg, j, hj, aid, req, off, hs, Or.inl rfl⟩
    | nestedGroup cid preq off =>
      intro _ hw
      obtain ⟨_, _, _, hb, cg, hcg, hid, hcsc, hmp, _, hdep, haddr, hpreq⟩ := hw
      have hch : IsChild st x cg := by
        subst hpreq; subst hid
        exact ⟨hxg, hcg, hmp, hdep, j, hj, off, hs, hb, haddr⟩
      have hcne : ¬ GroupEmpty cg := fun he => by have := (hx.1 cg hcg he).2; omega
      obtain ⟨y, hy, k, hk, aid, req, o, hsk, hyc⟩ := ih cg hcg (by omega) hcne
      refine ⟨y, hy, k, hk, aid, req, o, hsk, Or.inr ?_⟩
      rcases hyc with rfl | hyc
      · exact .child hch
      · exact .step hch hyc

theorem child_sc {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    c.sc < p.sc ∧ p.sc < 48 := by
  obtain ⟨hp, hcm, _, _, idx, hidx, off, hs, _, _⟩ := hc
  have hw := wf_slot (si_wf hsi p hp) idx hidx
  rw [hs] at hw
  obtain ⟨_, h48, _, _, cg, hcg, hid, hcsc, _⟩ := hw
  have : cg = c := nodup_map_inj (si_ids hsi) hcg hcm hid
  subst this
  exact ⟨hcsc, h48⟩

theorem anc_sc {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (h : Anc st p c) :
    c.sc < p.sc ∧ p.sc < 48 := by
  induction h with
  | child hc => exact child_sc hsi hc
  | step hc _ ih => have := child_sc hsi hc; omega

theorem pa_ge (n : Nat) : n ≤ Arm64.pageAlignUp n := by
  simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]; omega


/-! ## User slots as (allocation id, request) -/

def uaF (sl : SlotStatus) : Option (Nat × Nat) :=
  match sl with
  | .userAlloc aid req _ => some (aid, req)
  | _ => none

def uaR (g : GroupDesc) : List (Nat × Nat) := g.slots.filterMap uaF

def UA (st : MallocngState) : List (Nat × Nat) := st.groups.flatMap uaR

theorem fm_snd {β : Type} (F : SlotStatus × Nat → Option (β × Nat))
    (hF : ∀ s i, (F (s, i)).map Prod.snd = (uaF s).map Prod.snd) :
    ∀ (l : List SlotStatus) (i : Nat),
      ((l.zipIdx i).filterMap F).map Prod.snd = (l.filterMap uaF).map Prod.snd
  | [], _ => rfl
  | a :: l, i => by
    rw [List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons]
    have ih := fm_snd F hF l (i + 1)
    have h := hF a i
    rcases hFa : F (a, i) with _ | ⟨b, r⟩ <;> rcases hua : uaF a with _ | ⟨c, r'⟩ <;>
      simp only [hFa, hua, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h <;> simp [ih, h]

theorem ub_snd (st : MallocngState) : (userBlocks st).map Prod.snd = (UA st).map Prod.snd := by
  unfold userBlocks UA
  generalize st.groups = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_append, ih]
    congr 1
    refine fm_snd _ ?_ g.slots 0
    intro s i
    cases s <;> rfl

theorem L_sum {st : MallocngState} {L : Live} (habs : MAbs st L) (c : Nat → Nat) :
    (L.map fun e => c e.2).sum = ((UA st).map fun e => c e.2).sum := by
  have h1 : ((L.map Prod.snd).map c).sum = (((userBlocks st).map Prod.snd).map c).sum :=
    ((habs.map Prod.snd).map c).sum_nat
  rw [ub_snd] at h1
  simpa [List.map_map, Function.comp_def] using h1

theorem mem_UA {st : MallocngState} {y : GroupDesc} (hy : y ∈ st.groups) {j : Nat}
    (hj : j < y.slots.length) {aid req off : Nat} (hs : y.slots[j] = .userAlloc aid req off) :
    (aid, req) ∈ UA st ∧ aid ∈ userAllocIds y := by
  constructor
  · unfold UA uaR
    exact List.mem_flatMap.2 ⟨y, hy, List.mem_filterMap.2 ⟨y.slots[j], List.getElem_mem hj,
      by rw [hs]; rfl⟩⟩
  · unfold userAllocIds
    exact List.mem_filterMap.2 ⟨y.slots[j], List.getElem_mem hj, by rw [hs]⟩

theorem flatMap_eq {α β : Type} (f : α → List β) : ∀ (l : List α), (l.flatMap f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, ∀ x, x ∈ f a → x ∈ f b → a = b
  | [], _, a, ha, _, _, _, _, _ => by cases ha
  | c :: l, hn, a, ha, b, hb, x, hxa, hxb => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨_, hn2, hd⟩ := hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd rfl (hd x hxa x (List.mem_flatMap.2 ⟨b, hb', hxb⟩))
    · exact absurd rfl (hd x hxb x (List.mem_flatMap.2 ⟨a, ha', hxa⟩))
    · exact flatMap_eq f l hn2 a ha' b hb' x hxa hxb

theorem si_uaids {st : MallocngState} (hsi : StateInv st) :
    (st.groups.flatMap userAllocIds).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨h, _⟩, _⟩ :=
    hsi
  exact h

/-! ## Ancestors form a chain -/

theorem child_parent {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc}
    (hc : IsChild st p c) : ∃ idx, c.parentSlot = some (p.groupId, idx) := by
  obtain ⟨hp, hcm, _, _, idx, hidx, off, hs, _, _⟩ := hc
  have hw := wf_slot (si_wf hsi p hp) idx hidx
  rw [hs] at hw
  obtain ⟨_, _, _, _, cg, hcg, hid, _, _, hps, _⟩ := hw
  have : cg = c := nodup_map_inj (si_ids hsi) hcg hcm hid
  subst this
  exact ⟨idx, hps⟩

theorem parent_uniq {st : MallocngState} (hsi : StateInv st) {p p' c : GroupDesc}
    (h1 : IsChild st p c) (h2 : IsChild st p' c) : p = p' := by
  obtain ⟨i, hi⟩ := child_parent hsi h1
  obtain ⟨i', hi'⟩ := child_parent hsi h2
  rw [hi] at hi'
  simp only [Option.some.injEq, Prod.mk.injEq] at hi'
  exact nodup_map_inj (si_ids hsi) h1.1 h2.1 hi'.1

theorem anc_depth {st : MallocngState} {p h : GroupDesc} (ha : Anc st p h) :
    p.nestingDepth < h.nestingDepth := by
  induction ha with
  | child hc => have := hc.2.2.2.1; omega
  | step hc _ ih => have := hc.2.2.2.1; omega

theorem anc_mp {st : MallocngState} {p h : GroupDesc} (ha : Anc st p h) : h.mapPages = 0 := by
  induction ha with
  | child hc => exact hc.2.2.1
  | step _ _ ih => exact ih

theorem anc_last {st : MallocngState} {p h : GroupDesc} (ha : Anc st p h) :
    ∃ c, IsChild st c h ∧ (c = p ∨ Anc st p c) := by
  induction ha with
  | child hc => exact ⟨_, hc, Or.inl rfl⟩
  | step hc _ ih =>
    obtain ⟨c', hc', hor⟩ := ih
    refine ⟨c', hc', Or.inr ?_⟩
    rcases hor with rfl | h'
    · exact .child hc
    · exact .step hc h'

/-- `x` is `h` or an ancestor of `h`. -/
def Fib (st : MallocngState) (x h : GroupDesc) : Prop := x = h ∨ Anc st x h

theorem fib_cmp {st : MallocngState} (hsi : StateInv st) : ∀ (n : Nat) (h : GroupDesc),
    h.nestingDepth ≤ n → ∀ x1 x2, Fib st x1 h → Fib st x2 h →
      x1 = x2 ∨ Anc st x1 x2 ∨ Anc st x2 x1 := by
  intro n
  induction n with
  | zero =>
    intro h hd x1 x2 f1 f2
    rcases f1 with rfl | a1
    · rcases f2 with rfl | a2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr a2)
    · rcases f2 with rfl | a2
      · exact Or.inr (Or.inl a1)
      · have := anc_depth a1; omega
  | succ n ih =>
    intro h hd x1 x2 f1 f2
    rcases f1 with rfl | a1
    · rcases f2 with rfl | a2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr a2)
    · rcases f2 with rfl | a2
      · exact Or.inr (Or.inl a1)
      · obtain ⟨c1, i1, o1⟩ := anc_last a1
        obtain ⟨c2, i2, o2⟩ := anc_last a2
        have := parent_uniq hsi i1 i2
        subst this
        have hdc := i1.2.2.2.1
        exact ih c1 (by omega) x1 x2 (by rcases o1 with rfl | o1; exact Or.inl rfl; exact Or.inr o1)
          (by rcases o2 with rfl | o2; exact Or.inl rfl; exact Or.inr o2)

/-! ## The key of a busy group -/

/-- `p = (aid, req)` is a user slot in the subtree of `x` that pays for `x`'s mapping. -/
def KeySpec (st : MallocngState) (x : GroupDesc) (p : Nat × Nat) : Prop :=
  p ∈ UA st ∧ (∃ y ∈ st.groups, p.1 ∈ userAllocIds y ∧ Fib st x y) ∧
    x.mapPages * 4096 ≤ mallocPhysCost p.2

open Classical in
noncomputable def kf (st : MallocngState) (x : GroupDesc) : Nat × Nat :=
  if h : ∃ p, KeySpec st x p then Classical.choose h else (0, 0)

theorem key_ex {st : MallocngState} (hsi : StateInv st) (hx : MExtraInv st) {x : GroupDesc}
    (hxg : x ∈ st.groups) (hne : ¬ GroupEmpty x) : ∃ p, KeySpec st x p := by
  obtain ⟨y, hy, j, hj, aid, req, off, hs, hyx⟩ := sub_blk hsi hx _ x hxg (Nat.lt_succ_self _) hne
  obtain ⟨m1, m2⟩ := mem_UA hy hj hs
  refine ⟨(aid, req), m1, ⟨y, hy, m2, ?_⟩, ?_⟩
  · rcases hyx with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h
  · have hw := wf_slot (si_wf hsi y hy) j hj
    rw [hs] at hw
    obtain ⟨_, _, hoff, hfit, hth, h63⟩ := hw
    have h9 : x.sc < 48 ∨ x.sc = MMAP_SC := (si_wf hsi x hxg).2.2.2.2.2.2.2.2.1
    show x.mapPages * 4096 ≤ mallocPhysCost req
    unfold mallocPhysCost mmapThreshold
    rcases h9 with h9 | h9
    · have h264 := hx.2.2 x hxg h9
      have hysc : y.sc < 48 := by
        rcases hyx with rfl | hyx
        · exact h9
        · have := anc_sc hsi hyx; omega
      have : req < 131052 := by
        refine Nat.lt_of_not_le fun h => ?_
        have := hth (by unfold MMAP_THRESHOLD; omega)
        unfold MMAP_SC at this; omega
      rw [if_pos this]; omega
    · rcases hyx with rfl | hyx
      · have := h63 h9
        have := pa_ge (req + 20)
        split <;> omega
      · have := anc_sc hsi hyx; unfold MMAP_SC at h9; omega

theorem kf_spec {st : MallocngState} (hsi : StateInv st) (hx : MExtraInv st) {x : GroupDesc}
    (hxg : x ∈ st.groups) (hne : ¬ GroupEmpty x) : KeySpec st x (kf st x) := by
  have h := key_ex hsi hx hxg hne
  unfold kf
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem kf_cmp {st : MallocngState} (hsi : StateInv st) {x1 x2 : GroupDesc} {p1 p2 : Nat × Nat}
    (h1 : KeySpec st x1 p1) (h2 : KeySpec st x2 p2) (he : p1.1 = p2.1) :
    x1 = x2 ∨ Anc st x1 x2 ∨ Anc st x2 x1 := by
  obtain ⟨_, ⟨y1, hy1, m1, f1⟩, _⟩ := h1
  obtain ⟨_, ⟨y2, hy2, m2, f2⟩, _⟩ := h2
  rw [he] at m1
  have := flatMap_eq userAllocIds st.groups (si_uaids hsi) y1 hy1 y2 hy2 _ m1 m2
  subst this
  exact fib_cmp hsi _ y1 (Nat.le_refl _) x1 x2 f1 f2

/-! ## Sums over the groups -/

theorem gid_pw {st : MallocngState} (hsi : StateInv st) :
    st.groups.Pairwise (fun x y => x.groupId ≠ y.groupId) :=
  List.Pairwise.of_map _ (fun _ _ h => h) (si_ids hsi)

/-- A busy group with its own mapping. -/
def PT (st : MallocngState) (x : GroupDesc) : Prop :=
  x ∈ st.groups ∧ 0 < x.mapPages ∧ ¬ GroupEmpty x

open Classical in
/-- The busy groups with their own mappings of a sublist of the groups, charged to their keys,
weigh at most the live blocks. -/
theorem top_sum {st : MallocngState} {L : Live} (hsi : StateInv st) (hx : MExtraInv st)
    (habs : MAbs st L) (c : Nat → Nat) (l : List GroupDesc) (hl : l.Sublist st.groups) :
    (l.map fun x => if PT st x then c (kf st x).2 else 0).sum ≤ (L.map fun e => c e.2).sum := by
  rw [L_sum habs]
  refine sum_inj (PT st) (kf st) (fun e => c e.2) l (UA st) ?_ ?_
  · refine ((gid_pw hsi).sublist hl).imp_of_mem (fun {x y} hx' hy' hne hPx hPy he => ?_)
    have s1 := kf_spec hsi hx hPx.1 hPx.2.2
    have s2 := kf_spec hsi hx hPy.1 hPy.2.2
    rcases kf_cmp hsi s1 s2 (by rw [he]) with h | h | h
    · exact hne (by rw [h])
    · have := anc_mp h; have := hPy.2.1; omega
    · have := anc_mp h; have := hPx.2.1; omega
  · intro x _ hP
    exact (kf_spec hsi hx hP.1 hP.2.2).1

open Classical in
/-- Empty groups: at most one per class, classes below 48. -/
theorem empty_sum {st : MallocngState} (hsi : StateInv st) (hx : MExtraInv st) (c : Nat)
    (l : List GroupDesc) (hl : l.Sublist st.groups) :
    (l.map fun x => if GroupEmpty x then c else 0).sum ≤ 48 * c := by
  have := sum_inj GroupEmpty GroupDesc.sc (fun _ => c) l (List.range 48) ?_ ?_
  · rw [sum_const_range] at this; exact this
  · refine ((gid_pw hsi).sublist hl).imp_of_mem (fun {x y} hx' hy' hne he1 he2 hsc => ?_)
    exact hne (hx.2.1 x (hl.subset hx') y (hl.subset hy') he1 he2 hsc)
  · intro x hxg he
    exact List.mem_range.2 (hx.1 x (hl.subset hxg) he).1

end Q812L2P

end
end

section
section
/-!
# q812 level 2: `ml2_physRoom`

`mPhys_le` without `MSep` (the injection by allocation id, `L2PureBase`), then `MAcct`'s
arithmetic: `phys ≥ b + 2^24 + 2^27 + 8192·Nh − 4096·A − 48·1081344` with
`101·(A − 1) ≤ 24·Nh + 48`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812L2P

open Classical in
/-- The group mappings weigh at most the live blocks' cost and 48 retained groups. -/
theorem mPhys_le' {st : MallocngState} {L : Live} (hsi : StateInv st) (hx : MExtraInv st)
    (habs : MAbs st L) :
    (st.groups.map GroupDesc.physBytes).sum ≤
      (L.map fun e => mallocPhysCost e.2).sum + 48 * 1081344 := by
  have s1 := sum_le3 GroupDesc.physBytes
    (fun x => if PT st x then mallocPhysCost (kf st x).2 else 0)
    (fun x => if GroupEmpty x then 1081344 else 0) st.groups ?_
  · have s2 := top_sum hsi hx habs mallocPhysCost st.groups (List.Sublist.refl _)
    have s3 := empty_sum hsi hx 1081344 st.groups (List.Sublist.refl _)
    omega
  · intro x hxg
    unfold GroupDesc.physBytes
    by_cases he : GroupEmpty x
    · have h1 := hx.1 x hxg he
      have := hx.2.2 x hxg h1.1
      simp only [if_pos he]; omega
    · by_cases hm : 0 < x.mapPages
      · have hP : PT st x := ⟨hxg, hm, he⟩
        have := (kf_spec hsi hx hxg he).2.2
        simp only [if_pos hP]; omega
      · omega

theorem physRoom_aux (L : Live) (R b n t : Nat) (st : MallocngState)
    (rs : List (BitVec 64 × Nat)) (s : State) (hsi : StateInv st) (hx : MExtraInv st)
    (habs : MAbs st L) (hacct : MAcct L R b n t st rs s) (req : Nat)
    (hreq : mallocPhysCost req ≤ b) : mallocPhysCost req + 8192 ≤ s.physMemAvail := by
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hacct
  have hg := mPhys_le' hsi hx habs
  unfold mPhys at c4
  unfold heapInitReserve vaReserveBytes at c4
  omega

end Q812L2P

theorem ChachaPolyCt.ml2_physRoom_dev :
    ∀ (L : Live) (R b n t : Nat) (st : Mng.MallocngState) (rs : List (BitVec 64 × Nat))
      (s : Arm64.State),
      Mng.StateInv st → MExtraInv st → MAbs st L → MetaAccounted st →
      MAcct L R b n t st rs s →
      ∀ req, mallocPhysCost req ≤ b → mallocPhysCost req + 8192 ≤ s.physMemAvail :=
  fun L R b n t st rs s hsi hx habs _ hacct req hreq =>
    Q812L2P.physRoom_aux L R b n t st rs s hsi hx habs hacct req hreq

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ (L : Live) (R b n t : Nat) (st : Mng.MallocngState) (rs : List (BitVec 64 × Nat))
      (s : Arm64.State),
      Mng.StateInv st → MExtraInv st → MAbs st L → MetaAccounted st →
      MAcct L R b n t st rs s →
      ∀ req, mallocPhysCost req ≤ b → mallocPhysCost req + 8192 ≤ s.physMemAvail := by
  apply ChachaPolyCt.ml2_physRoom_dev <;> assumption

end
