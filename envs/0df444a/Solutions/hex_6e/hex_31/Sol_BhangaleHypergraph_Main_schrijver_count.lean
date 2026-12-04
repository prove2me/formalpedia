-- Prove2me | solution 1 for BhangaleHypergraph.Main.schrijver_count
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:35:41.512015+00:00
-- url     : https://prove2.me/submissions/fa3104e8-cc49-463c-9c3f-c8ed53a0466a

import Definitions.hex_87.hex_a5.Def_BhangaleHypergraph_Main_Restricted

open Finset BhangaleHypergraph.Main

namespace SchrijverCountAux

def Stab (H : Finset ℕ) : Prop := ∀ a ∈ H, a + 1 ∉ H

noncomputable def Lin (a n h : ℕ) : Finset (Finset ℕ) := by
  classical exact ((Ico a (a + n)).powersetCard h).filter Stab

lemma mem_Lin (a n h : ℕ) (H : Finset ℕ) :
    H ∈ Lin a n h ↔ (∀ x ∈ H, a ≤ x ∧ x < a + n) ∧ H.card = h ∧ Stab H := by
  classical
  unfold Lin
  simp only [mem_filter, mem_powersetCard, subset_iff, mem_Ico]
  tauto

lemma Lin_zero (a n : ℕ) : Lin a n 0 = {∅} := by
  ext H
  rw [mem_Lin, mem_singleton]
  constructor
  · rintro ⟨-, h, -⟩; exact card_eq_zero.mp h
  · rintro rfl; simp [Stab]

lemma Lin_step (a n k : ℕ) :
    Lin a (n + 2) (k + 1) = Lin a (n + 1) (k + 1) ∪ (Lin a n k).image (insert (a + n + 1)) := by
  ext H
  simp only [mem_union, mem_image, mem_Lin]
  constructor
  · rintro ⟨hs, hc, hst⟩
    by_cases hm : a + n + 1 ∈ H
    · right
      refine ⟨H.erase (a + n + 1), ⟨?_, ?_, ?_⟩, insert_erase hm⟩
      · intro x hx
        have hx' := mem_erase.mp hx
        have := hs x hx'.2
        have : x ≠ a + n := fun e => hst (a + n) (e ▸ hx'.2) hm
        omega
      · rw [card_erase_of_mem hm, hc]; rfl
      · intro x hx hx1
        exact hst x (mem_of_mem_erase hx) (mem_of_mem_erase hx1)
    · left
      refine ⟨fun x hx => ?_, hc, hst⟩
      have := hs x hx
      have : x ≠ a + n + 1 := fun e => hm (e ▸ hx)
      omega
  · rintro (⟨hs, hc, hst⟩ | ⟨H', ⟨hs, hc, hst⟩, rfl⟩)
    · exact ⟨fun x hx => by have := hs x hx; omega, hc, hst⟩
    · have hn : a + n + 1 ∉ H' := fun h => by have := hs _ h; omega
      refine ⟨fun x hx => ?_, ?_, ?_⟩
      · rcases mem_insert.mp hx with rfl | hx
        · omega
        · have := hs x hx; omega
      · rw [card_insert_of_notMem hn, hc]
      · intro x hx hx1
        rcases mem_insert.mp hx with rfl | hx
        · rcases mem_insert.mp hx1 with h | h
          · omega
          · have := hs _ h; omega
        · rcases mem_insert.mp hx1 with h | h
          · have := hs _ hx; omega
          · exact hst x hx h

lemma card_Lin (a : ℕ) : ∀ n h, (Lin a n h).card = Nat.choose (n + 1 - h) h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases h with _ | k
    · simp [Lin_zero]
    rcases n with _ | _ | n
    · rw [show Lin a 0 (k + 1) = ∅ from ?_]
      · simp
      · ext H; simp only [mem_Lin, notMem_empty, iff_false]
        rintro ⟨hs, hc, -⟩
        obtain ⟨x, hx⟩ : H.Nonempty := by rw [← card_pos, hc]; omega
        have := hs x hx; omega
    · rcases k with _ | k
      · rw [show Lin a 1 1 = {{a}} from ?_]
        · simp
        · ext H; simp only [mem_Lin, mem_singleton]
          constructor
          · rintro ⟨hs, hc, -⟩
            obtain ⟨y, rfl⟩ := card_eq_one.mp hc
            have := hs y (mem_singleton_self y); congr 1; omega
          · rintro rfl; refine ⟨fun x hx => ?_, card_singleton _, ?_⟩
            · rw [mem_singleton.mp hx]; omega
            · intro x hx hx1; rw [mem_singleton] at hx hx1; omega
      · rw [show Lin a 1 (k + 2) = ∅ from ?_]
        · simp
        · ext H; simp only [mem_Lin, notMem_empty, iff_false]
          rintro ⟨hs, hc, -⟩
          have : H ⊆ {a} := fun x hx => by have := hs x hx; rw [mem_singleton]; omega
          have := card_le_card this; simp at this; omega
    · rw [Lin_step, card_union_of_disjoint, card_image_of_injOn, ih _ (by omega), ih _ (by omega)]
      · rcases Nat.lt_or_ge (n + 1) k with hk | hk
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
            Nat.choose_eq_zero_of_lt (by omega)]
        · rw [show n + 2 + 1 - (k + 1) = (n + 1 - k) + 1 by omega,
            show n + 1 + 1 - (k + 1) = n + 1 - k by omega,
            show n + 1 - k = n + 1 - k by rfl, Nat.choose_succ_succ', add_comm]
      · intro H₁ h₁ H₂ h₂ he
        have n1 : a + n + 1 ∉ H₁ := fun h => by have := ((mem_Lin _ _ _ _).mp h₁).1 _ h; omega
        have n2 : a + n + 1 ∉ H₂ := fun h => by have := ((mem_Lin _ _ _ _).mp h₂).1 _ h; omega
        rw [← erase_insert n1, ← erase_insert n2]
        exact congrArg (·.erase (a + n + 1)) he
      · rw [disjoint_left]
        intro H h₁ h₂
        obtain ⟨H', -, rfl⟩ := mem_image.mp h₂
        have := ((mem_Lin _ _ _ _).mp h₁).1 _ (mem_insert_self _ _)
        omega

/-- Stable sets of the m-cycle, as subsets of ℕ. -/
noncomputable def Cyc (m h : ℕ) : Finset (Finset ℕ) := by
  classical exact ((Iio m).powersetCard h).filter (fun H => Stab H ∧ ¬ (0 ∈ H ∧ m - 1 ∈ H))

lemma mem_Cyc (m h : ℕ) (H : Finset ℕ) :
    H ∈ Cyc m h ↔ (∀ x ∈ H, x < m) ∧ H.card = h ∧ Stab H ∧ ¬ (0 ∈ H ∧ m - 1 ∈ H) := by
  classical
  unfold Cyc
  simp only [mem_filter, mem_powersetCard, subset_iff, mem_Iio]
  tauto

lemma card_Cyc (m h : ℕ) (hh : 1 ≤ h) (hm : 2 * h ≤ m) :
    (Cyc m h).card = Nat.choose (m - h) h + Nat.choose (m - h - 1) (h - 1) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have hsplit : Cyc m (k + 1) = Lin 1 (m - 1) (k + 1) ∪ (Lin 2 (m - 3) k).image (insert 0) := by
    ext H
    simp only [mem_union, mem_image, mem_Cyc, mem_Lin]
    constructor
    · rintro ⟨hs, hc, hst, hw⟩
      by_cases h0 : 0 ∈ H
      · right
        have h1 : 1 ∉ H := hst 0 h0
        have hl : m - 1 ∉ H := fun h => hw ⟨h0, h⟩
        refine ⟨H.erase 0, ⟨fun x hx => ?_, ?_, ?_⟩, insert_erase h0⟩
        · have hx' := mem_erase.mp hx
          have := hs x hx'.2
          have : x ≠ 1 := fun e => h1 (e ▸ hx'.2)
          have : x ≠ m - 1 := fun e => hl (e ▸ hx'.2)
          omega
        · rw [card_erase_of_mem h0, hc]; rfl
        · intro x hx hx1; exact hst x (mem_of_mem_erase hx) (mem_of_mem_erase hx1)
      · left
        refine ⟨fun x hx => ?_, hc, hst⟩
        have := hs x hx
        have : x ≠ 0 := fun e => h0 (e ▸ hx)
        omega
    · rintro (⟨hs, hc, hst⟩ | ⟨H', ⟨hs, hc, hst⟩, rfl⟩)
      · refine ⟨fun x hx => by have := hs x hx; omega, hc, hst, ?_⟩
        rintro ⟨h0, -⟩
        have := hs 0 h0; omega
      · have hn : 0 ∉ H' := fun h => by have := hs _ h; omega
        refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
        · rcases mem_insert.mp hx with rfl | hx
          · omega
          · have := hs x hx; omega
        · rw [card_insert_of_notMem hn, hc]
        · intro x hx hx1
          rcases mem_insert.mp hx with rfl | hx
          · rcases mem_insert.mp hx1 with h | h
            · omega
            · have := hs _ h; omega
          · rcases mem_insert.mp hx1 with h | h
            · omega
            · exact hst x hx h
        · rintro ⟨-, hl⟩
          rcases mem_insert.mp hl with h | h
          · omega
          · have := hs _ h; omega
  rw [hsplit, card_union_of_disjoint, card_image_of_injOn, card_Lin, card_Lin]
  · congr 1
    · congr 1; omega
    · rcases Nat.lt_or_ge m 3 with h3 | h3
      · obtain rfl : k = 0 := by omega
        simp
      · congr 1; omega
  · intro H₁ h₁ H₂ h₂ he
    have n1 : 0 ∉ H₁ := fun h => by have := ((mem_Lin _ _ _ _).mp h₁).1 _ h; omega
    have n2 : 0 ∉ H₂ := fun h => by have := ((mem_Lin _ _ _ _).mp h₂).1 _ h; omega
    rw [← erase_insert n1, ← erase_insert n2]
    exact congrArg (·.erase 0) he
  · rw [disjoint_left]
    intro H h₁ h₂
    obtain ⟨H', -, rfl⟩ := mem_image.mp h₂
    have := ((mem_Lin _ _ _ _).mp h₁).1 _ (mem_insert_self _ _)
    omega

lemma cyclicNext_univ (m : ℕ) (a b : Fin m) :
    CyclicNext (univ : Finset (Fin m)) a b ↔ b.val = (a.val + 1) % m := by
  have key : ∀ (i : ℕ) (c : Fin m), (List.finRange m)[i]? = some c ↔ c.val = i := by
    intro i c
    rw [List.getElem?_eq_some_iff]
    simp only [List.getElem_finRange]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨by simp, rfl⟩
  unfold CyclicNext
  rw [Fin.sort_univ, card_univ, Fintype.card_fin]
  simp only [key]
  constructor
  · rintro ⟨i, -, h1, h2⟩; rw [h2, h1]
  · intro h; exact ⟨a.val, a.isLt, rfl, h⟩

lemma card_vertex (m h : ℕ) (hm : 2 ≤ m) :
    Fintype.card (SchrijverVertex m h) = (Cyc m h).card := by
  classical
  have e1 : Fintype.card (SchrijverVertex m h) =
      Fintype.card {H : Finset (Fin m) // H.card = h ∧ StableOn univ H} := Fintype.card_congr' rfl
  rw [e1, Fintype.card_subtype]
  have e2 : (univ.filter fun H : Finset (Fin m) => H.card = h ∧ StableOn univ H) =
      (powersetCard h univ).filter (fun H => StableOn univ H) := by
    ext H; simp [mem_powersetCard]
  rw [e2, ← card_map (mapEmbedding (Fin.valEmbedding (n := m))).toEmbedding]
  unfold Cyc
  rw [← Fin.map_valEmbedding_univ, powersetCard_map, filter_map]
  congr 1
  congr 1
  apply filter_congr
  intro H _
  simp only [Function.comp, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, StableOn, Stab,
    subset_univ, true_and, mem_map, Fin.valEmbedding_apply, cyclicNext_univ]
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have hlt : a.val + 1 < m := by have := b.isLt; omega
      refine hs a ha b hb (fun e => by rw [e] at hab; omega) ?_
      rw [hab, Nat.mod_eq_of_lt hlt]
    · rintro ⟨⟨a, ha, ha0⟩, ⟨b, hb, hbm⟩⟩
      refine hs b hb a ha (fun e => by rw [e] at hbm; omega) ?_
      rw [ha0, hbm, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · rintro ⟨hs, hw⟩ a ha b hb hab heq
    by_cases hl : a.val + 1 < m
    · rw [Nat.mod_eq_of_lt hl] at heq
      exact hs _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
    · have ha' : a.val = m - 1 := by have := a.isLt; omega
      rw [show a.val + 1 = m by omega, Nat.mod_self] at heq
      exact hw ⟨⟨b, hb, heq⟩, ⟨a, ha, ha'⟩⟩

end SchrijverCountAux

open SchrijverCountAux in
theorem solution (m h : ℕ) (hh : 1 ≤ h) (hm : 2 * h ≤ m) :
    let d := m - 2 * h
    (Fintype.card (SchrijverVertex m h) : ℝ) =
      (m : ℝ) / (m - h : ℕ) * Nat.choose (m - h) h ∧
    (Fintype.card (SchrijverVertex m h) : ℝ) =
      (m : ℝ) / (m - h : ℕ) * Nat.choose (m - h) d ∧
    (Fintype.card (SchrijverVertex m h) : ℝ) ≤ 2 * (m : ℝ) ^ d := by
  intro d
  set N := Fintype.card (SchrijverVertex m h) with hN
  have hcard : N = Nat.choose (m - h) h + Nat.choose (m - h - 1) (h - 1) := by
    rw [hN, card_vertex m h (by omega), card_Cyc m h hh hm]
  -- (m - h) * C(m-h-1, h-1) = h * C(m-h, h)
  have hid : (m - h) * Nat.choose (m - h - 1) (h - 1) = h * Nat.choose (m - h) h := by
    have := Nat.add_one_mul_choose_eq (m - h - 1) (h - 1)
    rw [show m - h - 1 + 1 = m - h by omega, show h - 1 + 1 = h by omega] at this
    rw [this, mul_comm]
  have hmain : (m - h) * N = m * Nat.choose (m - h) h := by
    rw [hcard, mul_add, hid, ← add_mul]; congr 1; omega
  have hsym : Nat.choose (m - h) h = Nat.choose (m - h) d :=
    Nat.choose_symm_of_eq_add (by omega)
  have hpos : (0 : ℝ) < ((m - h : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - h by omega)
  have hreal : (N : ℝ) = (m : ℝ) / (m - h : ℕ) * Nat.choose (m - h) h := by
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
    have := congrArg (fun x : ℕ => (x : ℝ)) hmain
    push_cast [Nat.cast_mul] at this ⊢
    linarith
  refine ⟨hreal, hsym ▸ hreal, ?_⟩
  have hle : N ≤ 2 * m ^ d := by
    have h1 : N ≤ 2 * Nat.choose (m - h) d := by
      rw [← hsym]
      have : (m - h) * N ≤ (m - h) * (2 * Nat.choose (m - h) h) := by
        rw [hmain, ← mul_assoc, mul_comm (m - h) 2]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have h2 : Nat.choose (m - h) d ≤ m ^ d :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    omega
  exact_mod_cast hle
