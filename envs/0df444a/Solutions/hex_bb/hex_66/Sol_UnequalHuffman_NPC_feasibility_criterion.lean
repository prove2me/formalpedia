-- Prove2me | solution 1 for UnequalHuffman.NPC.feasibility_criterion
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:13:21.510739+00:00
-- url     : https://prove2.me/submissions/2cb13faf-d02a-4600-90df-c1d2f4b372d4

import Mathlib
import Definitions.hex_4d.hex_91.Def_UnequalHuffman_NPC_Trees

namespace UnequalHuffman.NPC.FeasAux

open UnequalHuffman.NPC

/-- The two children of every word in `B`. -/
def kids (B : Finset (List Bool)) : Finset (List Bool) :=
  (B ×ˢ (Finset.univ : Finset Bool)).image fun p => p.1 ++ [p.2]

lemma mem_kids {B : Finset (List Bool)} {w : List Bool} :
    w ∈ kids B ↔ ∃ v ∈ B, ∃ b, w = v ++ [b] := by
  simp only [kids, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Prod.exists]
  constructor
  · rintro ⟨v, b, hv, rfl⟩; exact ⟨v, hv, b, rfl⟩
  · rintro ⟨v, hv, b, rfl⟩; exact ⟨v, b, hv, rfl⟩

lemma mem_kids_append {B : Finset (List Bool)} {v : List Bool} {b : Bool} :
    v ++ [b] ∈ kids B ↔ v ∈ B := by
  rw [mem_kids]
  constructor
  · rintro ⟨w, hw, c, h⟩
    have := List.append_inj' h rfl
    rw [this.1]; exact hw
  · intro h; exact ⟨v, h, b, rfl⟩

lemma card_kids (B : Finset (List Bool)) : (kids B).card = 2 * B.card := by
  rw [kids, Finset.card_image_of_injective, Finset.card_product]
  · simp [mul_comm]
  · rintro ⟨v, a⟩ ⟨w, b⟩ h
    have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    rw [this.1, this.2]

/-- A subset of `A` with `min m |A|` elements. -/
noncomputable def sel (m : ℕ) (A : Finset (List Bool)) : Finset (List Bool) :=
  Classical.choose (Finset.exists_subset_card_eq (min_le_right m A.card))

lemma sel_sub (m : ℕ) (A : Finset (List Bool)) : sel m A ⊆ A :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (min_le_right m A.card))).1

lemma sel_card (m : ℕ) (A : Finset (List Bool)) : (sel m A).card = min m A.card :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (min_le_right m A.card))).2

/-- Level `t` of the constructed tree. -/
noncomputable def lvl (I : ℕ → ℕ) : ℕ → Finset (List Bool)
  | 0 => {[]}
  | t + 1 => kids (sel (I t) (lvl I t))

lemma length_of_mem_lvl (I : ℕ → ℕ) : ∀ t, ∀ v ∈ lvl I t, v.length = t
  | 0, v, hv => by simp [lvl] at hv; simp [hv]
  | t + 1, v, hv => by
    rw [lvl, mem_kids] at hv
    obtain ⟨w, hw, b, rfl⟩ := hv
    simp [length_of_mem_lvl I t w (sel_sub _ _ hw)]

lemma prefix_mem_lvl (I : ℕ → ℕ) : ∀ t, ∀ v ∈ lvl I t, ∀ u, u <+: v → u ∈ lvl I u.length
  | 0, v, hv, u, hu => by
    simp [lvl] at hv; subst hv
    rw [List.prefix_nil.mp hu]; simp [lvl]
  | t + 1, v, hv, u, hu => by
    have hv' := hv
    rw [lvl, mem_kids] at hv
    obtain ⟨w, hw, b, rfl⟩ := hv
    rcases List.prefix_concat_iff.mp hu with rfl | hu
    · rw [length_of_mem_lvl I _ _ hv']; exact hv'
    · exact prefix_mem_lvl I t w (sel_sub _ _ hw) u hu

lemma card_level_succ (T : OTree) (hT : T.IsFull) (t : ℕ) :
    (T.verts.filter fun v => v.length = t + 1).card = 2 * T.internalCount t := by
  have : (T.verts.filter fun v => v.length = t + 1) =
      kids (T.internals.filter fun v => v.length = t) := by
    ext w
    simp only [Finset.mem_filter, mem_kids, OTree.internals]
    constructor
    · rintro ⟨hw, hl⟩
      rcases List.eq_nil_or_concat w with rfl | ⟨v, b, rfl⟩
      · simp at hl
      · rw [List.concat_eq_append] at hw hl ⊢
        refine ⟨v, ⟨⟨T.prefix_closed _ hw v (List.prefix_append _ _), ?_⟩, by simpa using hl⟩,
          b, rfl⟩
        cases b
        · exact Or.inl hw
        · exact Or.inr hw
    · rintro ⟨v, ⟨⟨hv, hc⟩, hl⟩, b, rfl⟩
      refine ⟨?_, by simp [hl]⟩
      have h := hT v hv
      cases b <;> tauto
  rw [this, card_kids]; rfl

lemma card_level (T : OTree) (t : ℕ) :
    (T.verts.filter fun v => v.length = t).card = T.internalCount t + T.leafCount t := by
  unfold OTree.internalCount OTree.leafCount OTree.internals OTree.leaves
  rw [Finset.filter_filter, Finset.filter_filter, ← Finset.card_union_of_disjoint]
  · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  · rw [Finset.disjoint_filter]; intro v _ h1 h2; tauto

lemma internal_eq (n : List ℕ) (T : OTree) (hT : IsProfileTree n T) :
    ∀ t, (T.internalCount t : ℤ) = intCount n t
  | 0 => by
    have h0 : (T.verts.filter fun v => v.length = 0) = {[]} := by
      ext v; simp only [Finset.mem_filter, List.length_eq_zero_iff, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨T.root_mem, rfl⟩
    have := card_level T 0
    rw [h0, hT.2 0] at this
    simp [profileCount] at this; simp [intCount]; omega
  | t + 1 => by
    have h1 := card_level T (t + 1)
    rw [card_level_succ T hT.1, hT.2] at h1
    have ih := internal_eq n T hT t
    have e : intCount n (t + 1) = 2 * intCount n t - (profileCount n (t + 1) : ℤ) := rfl
    rw [e]; omega

lemma profileCount_beyond (n : List ℕ) (t : ℕ) (ht : n.length < t) : profileCount n t = 0 := by
  unfold profileCount
  rw [if_neg (by omega), List.getD_eq_default _ _ (by omega)]

lemma intCount_beyond (n : List ℕ) (k : ℕ) :
    intCount n (n.length + k) = 2 ^ k * intCount n n.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, intCount, ih, profileCount_beyond n _ (by omega)]
    ring

end UnequalHuffman.NPC.FeasAux

open UnequalHuffman.NPC UnequalHuffman.NPC.FeasAux

theorem solution (n : List ℕ) :
    ProfileFeasible n ↔ (∀ t ≤ n.length, 0 ≤ intCount n t) ∧ intCount n n.length = 0 := by
  constructor
  · rintro ⟨T, hT⟩
    have hI := internal_eq n T hT
    refine ⟨fun t _ => by rw [← hI]; positivity, ?_⟩
    set M := T.verts.sup List.length + 1 with hM
    have hz : T.internalCount (n.length + M) = 0 := by
      unfold OTree.internalCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hl
      have : v.length ≤ T.verts.sup List.length :=
        Finset.le_sup (f := List.length) (Finset.mem_filter.mp hv).1
      omega
    have h := hI (n.length + M)
    rw [hz, intCount_beyond] at h
    have hp : (0 : ℤ) < 2 ^ M := by positivity
    rcases mul_eq_zero.mp h.symm with h | h
    · exact absurd h hp.ne'
    · exact h
  · rintro ⟨hnn, hH⟩
    set H := n.length with hHdef
    set I : ℕ → ℕ := fun t => (intCount n t).toNat with hIdef
    have hIc : ∀ t ≤ H, (I t : ℤ) = intCount n t := fun t ht => Int.toNat_of_nonneg (hnn t ht)
    have hcard : ∀ t ≤ H, (lvl I t).card = (if t = 0 then 1 else 2 * I (t - 1)) ∧
        (sel (I t) (lvl I t)).card = I t := by
      intro t
      induction t with
      | zero =>
        intro _
        have : I 0 = 1 := by simp [hIdef, intCount]
        simp [lvl, sel_card, this]
      | succ t ih =>
        intro ht
        obtain ⟨_, h2⟩ := ih (by omega)
        have hc : (lvl I (t + 1)).card = 2 * I t := by rw [lvl, card_kids, h2]
        refine ⟨by simp [hc], ?_⟩
        rw [sel_card, hc]
        apply min_eq_left
        have a := hIc t (by omega)
        have b := hIc (t + 1) ht
        have e : intCount n (t + 1) = 2 * intCount n t - (profileCount n (t + 1) : ℤ) := rfl
        omega
    have hIH : I H = 0 := by simp [hIdef, hH]
    have hzero : ∀ k, (lvl I (H + 1 + k)).card = 0 := by
      intro k
      induction k with
      | zero =>
        show (kids (sel (I H) (lvl I H))).card = 0
        rw [card_kids, sel_card, hIH]; simp
      | succ k ih =>
        show (kids (sel (I (H + 1 + k)) (lvl I (H + 1 + k)))).card = 0
        rw [card_kids, sel_card, ih]; simp
    have hempty : ∀ s, H < s → lvl I s = ∅ := by
      intro s hs
      have := hzero (s - (H + 1))
      rw [show H + 1 + (s - (H + 1)) = s by omega] at this
      exact Finset.card_eq_zero.mp this
    set verts := (Finset.range (H + 1)).biUnion (lvl I) with hverts
    have hmem : ∀ v, v ∈ verts ↔ v ∈ lvl I v.length := by
      intro v
      rw [hverts, Finset.mem_biUnion]
      constructor
      · rintro ⟨t, -, hv⟩
        rw [length_of_mem_lvl I t v hv]; exact hv
      · intro hv
        refine ⟨v.length, Finset.mem_range.mpr ?_, hv⟩
        by_contra hc
        rw [hempty _ (by omega)] at hv
        simp at hv
    let T : OTree :=
      { verts := verts
        root_mem := (hmem []).2 (by simp [lvl])
        prefix_closed := fun v hv u hu => (hmem u).2 (prefix_mem_lvl I _ v ((hmem v).1 hv) u hu) }
    have hchild : ∀ v b, v ++ [b] ∈ T.verts ↔ v ∈ sel (I v.length) (lvl I v.length) := by
      intro v b
      show v ++ [b] ∈ verts ↔ _
      rw [hmem, List.length_append, List.length_singleton]
      exact mem_kids_append
    have hleaf : ∀ t, (T.leaves.filter fun v => v.length = t) = lvl I t \ sel (I t) (lvl I t) := by
      intro t; ext v
      simp only [OTree.leaves, Finset.mem_filter, Finset.mem_sdiff, hchild]
      constructor
      · rintro ⟨⟨hv, hs, -⟩, rfl⟩; exact ⟨(hmem v).1 hv, hs⟩
      · rintro ⟨hv, hs⟩
        have hl := length_of_mem_lvl I t v hv; subst hl
        exact ⟨⟨(hmem v).2 hv, hs, hs⟩, rfl⟩
    refine ⟨T, fun v hv => by rw [hchild, hchild], fun t => ?_⟩
    unfold OTree.leafCount
    rw [hleaf, Finset.card_sdiff_of_subset (sel_sub _ _)]
    by_cases ht : t ≤ H
    · obtain ⟨h1, h2⟩ := hcard t ht
      rw [h1, h2]
      rcases t with _ | s
      · simp [profileCount, hIdef, intCount]
      · have a := hIc s (by omega)
        have b := hIc (s + 1) ht
        have e : intCount n (s + 1) = 2 * intCount n s - (profileCount n (s + 1) : ℤ) := rfl
        simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
        omega
    · rw [hempty t (by omega), profileCount_beyond n t (by omega)]; simp
