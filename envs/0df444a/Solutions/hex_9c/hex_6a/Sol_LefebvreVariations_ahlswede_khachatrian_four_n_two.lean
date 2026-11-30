-- Prove2me | solution 1 for LefebvreVariations.ahlswede_khachatrian_four_n_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:28:19.554045+00:00
-- url     : https://prove2.me/submissions/6a53df1c-97b1-4e9b-842c-543b0df61a26

import Mathlib

open Finset
open scoped Pointwise

namespace AKBits

/-- Number of set bits among the lowest `k` bits of `n`. -/
def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + pc k (n / 2)

def adj (a b : ℕ) : Bool := 2 ≤ pc 8 (a &&& b)

/-- `true` when no `k`-subset of `l` is pairwise `adj` (each pair taken in increasing order). -/
def noC : ℕ → List ℕ → Bool
  | 0, _ => false
  | k + 1, l =>
    if l.length < k + 1 then true
    else l.all fun v => noC k (l.filter fun w => v < w && adj v w)

def V : List ℕ := (List.range 256).filter fun n => pc 8 n == 4

def Vn : List ℕ := V.filter fun w => w != 240 && adj 240 w

lemma check : noC 17 Vn = true := by decide +kernel

theorem noC_spec (k : ℕ) : ∀ (l : List ℕ) (s : Finset ℕ),
    noC k l = true → #s = k → (∀ x ∈ s, x ∈ l) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = true) → False := by
  induction k with
  | zero => intro l s h; simp [noC] at h
  | succ k ih =>
    intro l s h hs hl hcl
    unfold noC at h
    split_ifs at h with hlen
    · have : #s ≤ l.length :=
        (card_le_card (fun x hx => List.mem_toFinset.mpr (hl x hx))).trans
          (List.toFinset_card_le l)
      omega
    have hne : s.Nonempty := card_pos.mp (by omega)
    set v := s.min' hne
    have hv : v ∈ s := min'_mem s hne
    have h' := List.all_eq_true.mp h v (hl v hv)
    refine ih _ (s.erase v) h' (by rw [card_erase_of_mem hv, hs]; rfl) ?_ ?_
    · intro x hx
      have hxs := mem_of_mem_erase hx
      have hvx : v < x := lt_of_le_of_ne (min'_le s x hxs) (ne_of_mem_erase hx).symm
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl x hxs, hvx, hcl v hv x hxs (ne_of_mem_erase hx).symm⟩
    · intro x hx y hy hxy
      exact hcl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy

lemma pc_eq (k : ℕ) : ∀ n, pc k n = #((range k).filter fun j => n.testBit j) := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    rw [card_filter, sum_range_succ', ← card_filter, pc, ih (n / 2)]
    simp only [Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq]
    have := Nat.mod_two_eq_zero_or_one n
    rcases this with h | h <;> simp [h, add_comm]

/-- Bit mask of a subset of `Fin 8`. -/
def code (s : Finset (Fin 8)) : ℕ := ∑ i ∈ s.map Fin.valEmbedding, 2 ^ i

lemma testBit_code (s : Finset (Fin 8)) (j : ℕ) :
    (code s).testBit j = true ↔ j ∈ s.map Fin.valEmbedding := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, code, Finset.toFinset_bitIndices_sum_two_pow]

lemma card_inter_eq (s t : Finset (Fin 8)) : #(s ∩ t) = pc 8 (code s &&& code t) := by
  rw [pc_eq, ← card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [mem_filter, mem_range, Nat.testBit_land, Bool.and_eq_true, testBit_code, mem_map,
    mem_inter, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨i.isLt, ⟨i, h1, rfl⟩, ⟨i, h2, rfl⟩⟩
  · rintro ⟨-, ⟨i, h1, rfl⟩, ⟨i', h2, hi⟩⟩
    obtain rfl := Fin.ext hi
    exact ⟨i', ⟨h1, h2⟩, rfl⟩

lemma code_lt (s : Finset (Fin 8)) : code s < 256 := by
  apply Nat.lt_pow_two_of_testBit (n := 8)
  intro i hi
  by_contra h
  obtain ⟨x, -, rfl⟩ := mem_map.mp ((testBit_code s i).mp (by simpa using h))
  simp at hi; omega

lemma code_inj {s t : Finset (Fin 8)} (h : code s = code t) : s = t := by
  ext i
  have := testBit_code s i; rw [h, testBit_code] at this
  simpa [Fin.val_inj] using this.symm

lemma code_240 : code {4, 5, 6, 7} = 240 := by decide

lemma code_mem_Vn (s : Finset (Fin 8)) (hs : #s = 4) (hne : s ≠ {4, 5, 6, 7})
    (hadj : 2 ≤ #({4, 5, 6, 7} ∩ s)) : code s ∈ Vn := by
  have h4 : pc 8 (code s) = 4 := by rw [← Nat.and_self (code s), ← card_inter_eq, inter_self, hs]
  simp only [Vn, V, List.mem_filter, List.mem_range, code_lt, h4, beq_self_eq_true, true_and,
    Bool.and_eq_true, bne_iff_ne, ne_eq, adj, decide_eq_true_eq]
  refine ⟨fun h => hne (code_inj (h.trans code_240.symm)), ?_⟩
  rw [← code_240, ← card_inter_eq]; exact hadj

/-- No 2-intersecting family of 18 four-subsets of `Fin 8` contains `{4,5,6,7}`. -/
theorem no18 (B : Finset (Finset (Fin 8))) (hsized : ∀ s ∈ B, #s = 4)
    (hinter : ∀ s ∈ B, ∀ t ∈ B, 2 ≤ #(s ∩ t)) (h0 : {4, 5, 6, 7} ∈ B) (hB : #B = 18) :
    False := by
  refine noC_spec 17 Vn ((B.erase {4, 5, 6, 7}).image code) check ?_ ?_ ?_
  · rw [card_image_of_injective _ (fun x y h => code_inj h), card_erase_of_mem h0, hB]
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    exact code_mem_Vn x (hsized x (mem_of_mem_erase hx)) (ne_of_mem_erase hx)
      (hinter _ h0 x (mem_of_mem_erase hx))
  · intro n hn m hm hnm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    simp only [adj, decide_eq_true_eq, ← card_inter_eq]
    exact hinter x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)

theorem main (A : Finset (Finset (Fin 8))) (hsized : ∀ s ∈ A, #s = 4)
    (hinter : ∀ s ∈ A, ∀ t ∈ A, 2 ≤ #(s ∩ t)) : #A ≤ 17 := by
  by_contra hA
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := A) (n := 18) (by omega)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < #B by omega)
  have hb4 : #b = 4 := hsized b (hBA hb)
  obtain ⟨g, hg⟩ := (Set.powersetCard.isPretransitive (α := Fin 8) (n := 4)).exists_smul_eq
    ⟨b, Set.powersetCard.mem_iff.mpr hb4⟩
    ⟨{4, 5, 6, 7}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have hg' : g • b = {4, 5, 6, 7} := congrArg Subtype.val hg
  refine no18 (B.image (g • ·)) ?_ ?_ (mem_image.mpr ⟨b, hb, hg'⟩) ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [card_smul_finset]; exact hsized y (hBA hy)
  · intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    rw [← smul_finset_inter, card_smul_finset]; exact hinter x (hBA hx') y (hBA hy')
  · rw [card_image_of_injective _ (MulAction.injective g), hB]

end AKBits

theorem solution (A : Finset (Finset (Fin 8)))
    (hsized : ∀ s ∈ A, s.card = 4)
    (hinter : ∀ s ∈ A, ∀ t ∈ A, 2 ≤ (s ∩ t).card) :
    2 * A.card ≤ Nat.choose 8 4 - (Nat.choose 4 2) ^ 2 := by
  have := AKBits.main A hsized hinter
  have h1 : Nat.choose 8 4 = 70 := by decide
  have h2 : Nat.choose 4 2 = 6 := by decide
  rw [h1, h2]; omega
