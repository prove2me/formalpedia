-- Prove2me | solution 1 for SparseWinLose.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:34:01.640533+00:00
-- url     : https://prove2.me/submissions/7cca131f-c480-4749-9d00-da919b63a8b3

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_13.hex_3b.Def_SparseWinLose_Thm2Game

set_option autoImplicit false
namespace SparseWinLose.L2

open scoped BigOperators
open Thm2

lemma imod (N a b : ℕ) (ha : a < N) (hb : b < N) :
    ((b : ℤ) - a) % (N : ℤ) = if a ≤ b then ((b - a : ℕ) : ℤ) else ((b + N - a : ℕ) : ℤ) := by
  split_ifs with h
  · rw [Int.emod_eq_of_lt] <;> omega
  · have : ((b : ℤ) - a) = ((b + N - a : ℕ) : ℤ) + (-1) * N := by
      push_cast [show a ≤ b + N by omega]; ring
    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega

lemma nmod (N a : ℕ) (h : a < 2 * N) : a % N = if a < N then a else a - N := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- the B-relation: column index b pays row index a iff a = (b + n) % N. -/
lemma condB (n a b : ℕ) (hn : 0 < n) (ha : a < 2 * n + 2) (hb : b < 2 * n + 2) :
    ((b : ℤ) - (a : ℤ)) % (2 * (n : ℤ) + 2) = (n : ℤ) + 2 ↔ a = (b + n) % (2 * n + 2) := by
  have := imod (2 * n + 2) a b ha hb
  push_cast at this
  rw [this, nmod _ _ (by omega)]
  split_ifs <;> omega

lemma condA (n a b : ℕ) (ha : a < 2 * n + 2) (hb : b < 2 * n + 2) :
    ((b : ℤ) - (a : ℤ)) % (2 * (n : ℤ) + 2) = (n : ℤ) + 1 ↔ a = (b + n + 1) % (2 * n + 2) := by
  have := imod (2 * n + 2) a b ha hb
  push_cast at this
  rw [this, nmod _ _ (by omega)]
  split_ifs <;> omega

lemma idx_lt (n : ℕ) (α : Fin (3 * n + 2)) : idx n α.val < 2 * n + 2 := by
  unfold idx; split_ifs <;> omega

lemma idx_prim (n : ℕ) (α : Fin (3 * n + 2)) : idx n α.val < n ↔ α.val < 2 * n := by
  unfold idx; split_ifs <;> omega

variable (n : ℕ) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)

lemma gameB_sec (hn : 0 < n) (α β : Fin (3 * n + 2)) (hβ : 2 * n ≤ β.val) :
    gameB n G α β = if idx n α.val = (idx n β.val + n) % (2 * n + 2) then
      (if α.val < 2 * n then 8 else 1) else 0 := by
  unfold gameB
  rw [dif_neg (by omega)]
  have := condB n _ _ hn (idx_lt n α) (idx_lt n β)
  by_cases h : idx n α.val = (idx n β.val + n) % (2 * n + 2)
  · rw [if_pos (this.2 h), if_pos h]; simp [hβ]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

lemma gameB_prim_sec (hn : 0 < n) (α β : Fin (3 * n + 2)) (hα : 2 * n ≤ α.val) (hβ : β.val < 2 * n) :
    gameB n G α β = if idx n α.val = (idx n β.val + n) % (2 * n + 2) then 1 else 0 := by
  unfold gameB
  rw [dif_neg (by omega)]
  have := condB n _ _ hn (idx_lt n α) (idx_lt n β)
  by_cases h : idx n α.val = (idx n β.val + n) % (2 * n + 2)
  · rw [if_pos (this.2 h), if_pos h]; simp; omega
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

lemma gameB_pp (α β : Fin (3 * n + 2)) (hα : α.val < 2 * n) (hβ : β.val < 2 * n) :
    gameB n G α β = G (Sum.inr ⟨β.val / 2, by omega⟩) (Sum.inl ⟨α.val / 2, by omega⟩)
      ⟨β.val % 2, by omega⟩ ⟨α.val % 2, by omega⟩ := by
  unfold gameB; rw [dif_pos ⟨hα, hβ⟩]

lemma gameA_sec (α β : Fin (3 * n + 2)) (hα : 2 * n ≤ α.val) :
    gameA n G α β = if idx n β.val = (idx n α.val + n + 1) % (2 * n + 2) then
      (if β.val < 2 * n then 8 else 1) else 0 := by
  unfold gameA
  rw [dif_neg (by omega)]
  have := condA n _ _ (idx_lt n α) (idx_lt n β)
  -- condition: idx α = (idx β + n + 1) % N  ↔  idx β = (idx α + n + 1) % N
  have key : idx n α.val = (idx n β.val + n + 1) % (2 * n + 2) ↔
      idx n β.val = (idx n α.val + n + 1) % (2 * n + 2) := by
    have h1 := idx_lt n α; have h2 := idx_lt n β
    rw [nmod _ _ (by omega), nmod _ _ (by omega)]
    split_ifs <;> omega
  by_cases h : idx n β.val = (idx n α.val + n + 1) % (2 * n + 2)
  · rw [if_pos (this.2 (key.2 h)), if_pos h]; simp [hα]
  · rw [if_neg (fun h' => h (key.1 (this.1 h'))), if_neg h]

lemma gameA_prim_sec (α β : Fin (3 * n + 2)) (hα : α.val < 2 * n) (hβ : 2 * n ≤ β.val) :
    gameA n G α β = if idx n β.val = (idx n α.val + n + 1) % (2 * n + 2) then 1 else 0 := by
  unfold gameA
  rw [dif_neg (by omega)]
  have := condA n _ _ (idx_lt n α) (idx_lt n β)
  have key : idx n α.val = (idx n β.val + n + 1) % (2 * n + 2) ↔
      idx n β.val = (idx n α.val + n + 1) % (2 * n + 2) := by
    have h1 := idx_lt n α; have h2 := idx_lt n β
    rw [nmod _ _ (by omega), nmod _ _ (by omega)]
    split_ifs <;> omega
  by_cases h : idx n β.val = (idx n α.val + n + 1) % (2 * n + 2)
  · rw [if_pos (this.2 (key.2 h)), if_pos h]; simp; omega
  · rw [if_neg (fun h' => h (key.1 (this.1 h'))), if_neg h]

lemma gameA_pp (α β : Fin (3 * n + 2)) (hα : α.val < 2 * n) (hβ : β.val < 2 * n) :
    gameA n G α β = G (Sum.inl ⟨α.val / 2, by omega⟩) (Sum.inr ⟨β.val / 2, by omega⟩)
      ⟨α.val % 2, by omega⟩ ⟨β.val % 2, by omega⟩ := by
  unfold gameA; rw [dif_pos ⟨hα, hβ⟩]


lemma payoff_single_left {a b : ℕ} (M : Fin a → Fin b → ℝ) (i : Fin a) (y : Fin b → ℝ) :
    payoff M (Pi.single i 1) y = ∑ j, M i j * y j := by
  simp [payoff, Pi.single_apply, Finset.sum_ite_eq']

lemma payoff_single_right {a b : ℕ} (M : Fin a → Fin b → ℝ) (x : Fin a → ℝ) (j : Fin b) :
    payoff M x (Pi.single j 1) = ∑ i, x i * M i j := by
  simp [payoff, Pi.single_apply, Finset.sum_ite_eq']

/-- sum of idxProb over all indices -/
lemma idxProb_sum (x : Fin (3 * n + 2) → ℝ) :
    ∑ i ∈ Finset.range (2 * n + 2), idxProb n x i = ∑ α, x α := by
  unfold idxProb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.sum_ite_eq (Finset.range (2 * n + 2)) (idx n α.val)]
  simp [idx_lt n α]

lemma idxProb_nonneg (x : Fin (3 * n + 2) → ℝ) (hx : ∀ α, 0 ≤ x α) (i : ℕ) : 0 ≤ idxProb n x i := by
  unfold idxProb; exact Finset.sum_nonneg (fun α _ => by split_ifs <;> simp [hx α])

lemma idxProb_zero_of (x : Fin (3 * n + 2) → ℝ) (i : ℕ) (h : ∀ α : Fin (3 * n + 2), idx n α.val = i → x α = 0) :
    idxProb n x i = 0 := by
  unfold idxProb
  refine Finset.sum_eq_zero (fun α _ => ?_)
  split_ifs with h'
  · exact h α h'
  · rfl

lemma le_idxProb (x : Fin (3 * n + 2) → ℝ) (hx : ∀ α, 0 ≤ x α) (α : Fin (3 * n + 2)) :
    x α ≤ idxProb n x (idx n α.val) := by
  unfold idxProb
  have := Finset.single_le_sum (f := fun β : Fin (3 * n + 2) => if idx n β.val = idx n α.val then x β else 0)
    (fun β _ => by split_ifs <;> simp [hx β]) (Finset.mem_univ α)
  simpa using this

/-- column payoff of a secondary column -/
lemma colPay_sec (hn : 0 < n) (x : Fin (3 * n + 2) → ℝ) (β : Fin (3 * n + 2)) (hβ : 2 * n ≤ β.val) :
    ∑ α, x α * gameB n G α β =
      (if (idx n β.val + n) % (2 * n + 2) < n then 8 else 1) * idxProb n x ((idx n β.val + n) % (2 * n + 2)) := by
  unfold idxProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [gameB_sec n G hn α β hβ]
  by_cases h : idx n α.val = (idx n β.val + n) % (2 * n + 2)
  · have hp := idx_prim n α
    rw [if_pos h, if_pos h, ← h]
    by_cases h2 : α.val < 2 * n
    · rw [if_pos h2, if_pos (hp.2 h2)]; ring
    · rw [if_neg h2, if_neg (fun h3 => h2 (hp.1 h3))]; ring
  · rw [if_neg h, if_neg h]; ring

lemma rowPay_sec (y : Fin (3 * n + 2) → ℝ) (α : Fin (3 * n + 2)) (hα : 2 * n ≤ α.val) :
    ∑ β, gameA n G α β * y β =
      (if (idx n α.val + n + 1) % (2 * n + 2) < n then 8 else 1) *
        idxProb n y ((idx n α.val + n + 1) % (2 * n + 2)) := by
  unfold idxProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [gameA_sec n G α β hα]
  by_cases h : idx n β.val = (idx n α.val + n + 1) % (2 * n + 2)
  · have hp := idx_prim n β
    rw [if_pos h, if_pos h, ← h]
    by_cases h2 : β.val < 2 * n
    · rw [if_pos h2, if_pos (hp.2 h2)]
    · rw [if_neg h2, if_neg (fun h3 => h2 (hp.1 h3))]
  · rw [if_neg h, if_neg h]; ring


lemma G_bound (hG : IsRestricted G) (p q : Fin n ⊕ Fin n) (hpq : q ≠ p) (a b : Fin 2) :
    0 ≤ G p q a b ∧ G p q a b ≤ 2 := by
  rcases hG.1 p q hpq a b with h | h | h <;> rw [h] <;> norm_num

lemma gameB_nonneg (hG : IsRestricted G) (α β : Fin (3 * n + 2)) : 0 ≤ gameB n G α β := by
  unfold gameB
  split_ifs
  · exact (G_bound n G hG _ _ (by simp) _ _).1
  all_goals norm_num

lemma gameA_nonneg (hG : IsRestricted G) (α β : Fin (3 * n + 2)) : 0 ≤ gameA n G α β := by
  unfold gameA
  split_ifs
  · exact (G_bound n G hG _ _ (by simp) _ _).1
  all_goals norm_num

/-- in-neighbours of a right player -/
noncomputable def inR (j : Fin n) : Finset (Fin n) :=
  open Classical in Finset.univ.filter (fun k => G (Sum.inr j) (Sum.inl k) ≠ 0)

/-- in-neighbours of a left player -/
noncomputable def inL (i : Fin n) : Finset (Fin n) :=
  open Classical in Finset.univ.filter (fun k => G (Sum.inl i) (Sum.inr k) ≠ 0)

lemma inR_card (hG : IsRestricted G) (j : Fin n) : (inR n G j).card ≤ 2 := by
  classical
  have h := hG.2.2.2.1 (Sum.inr j)
  refine le_trans ?_ h
  rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩]
  apply Finset.card_le_card
  intro l hl
  simp only [inR, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hl
  obtain ⟨k, hk, rfl⟩ := hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by simp, by convert hk⟩

lemma inL_card (hG : IsRestricted G) (i : Fin n) : (inL n G i).card ≤ 2 := by
  classical
  have h := hG.2.2.2.1 (Sum.inl i)
  refine le_trans ?_ h
  rw [← Finset.card_map ⟨Sum.inr, Sum.inr_injective⟩]
  apply Finset.card_le_card
  intro l hl
  simp only [inL, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hl
  obtain ⟨k, hk, rfl⟩ := hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by simp, by convert hk⟩

lemma sum_idxProb_eq (x : Fin (3 * n + 2) → ℝ) (S : Finset (Fin n)) :
    ∑ k ∈ S, idxProb n x k.val = ∑ α, ∑ k ∈ S, (if idx n α.val = k.val then x α else 0) := by
  unfold idxProb; rw [Finset.sum_comm]

lemma colPay_prim_le (hG : IsRestricted G) (hn : 0 < n) (x : Fin (3 * n + 2) → ℝ) (hx : ∀ α, 0 ≤ x α)
    (β : Fin (3 * n + 2)) (hβ : β.val < 2 * n) :
    ∑ α, x α * gameB n G α β ≤
      2 * ∑ k ∈ inR n G ⟨β.val / 2, by omega⟩, idxProb n x k.val +
        idxProb n x ((idx n β.val + n) % (2 * n + 2)) := by
  rw [sum_idxProb_eq, Finset.mul_sum]
  unfold idxProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun α _ => ?_)
  by_cases hα : α.val < 2 * n
  · rw [gameB_pp n G α β hα hβ]
    have hsec : 0 ≤ (if idx n α.val = (idx n β.val + n) % (2 * n + 2) then x α else 0) := by
      split_ifs <;> simp [hx α]
    by_cases hk : (⟨α.val / 2, by omega⟩ : Fin n) ∈ inR n G ⟨β.val / 2, by omega⟩
    · have hb := G_bound n G hG (Sum.inr ⟨β.val / 2, by omega⟩) (Sum.inl ⟨α.val / 2, by omega⟩)
        (by simp) ⟨β.val % 2, by omega⟩ ⟨α.val % 2, by omega⟩
      have hs := Finset.single_le_sum (f := fun k : Fin n => if idx n α.val = k.val then x α else 0)
        (fun k _ => by split_ifs <;> simp [hx α]) hk
      have hid : idx n α.val = α.val / 2 := by unfold idx; rw [if_pos hα]
      have hs' : x α ≤ ∑ k ∈ inR n G ⟨β.val / 2, by omega⟩, (if idx n α.val = k.val then x α else 0) := by
        refine le_trans (le_of_eq ?_) hs; simp [hid]
      nlinarith [hx α]
    · have h0 : G (Sum.inr ⟨β.val / 2, by omega⟩) (Sum.inl ⟨α.val / 2, by omega⟩) = 0 := by
        classical
        simp only [inR, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        exact hk
      rw [h0]
      have : 0 ≤ ∑ k ∈ inR n G ⟨β.val / 2, by omega⟩, (if idx n α.val = k.val then x α else 0) :=
        Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hx α])
      simp only [Pi.zero_apply, mul_zero]; linarith
  · rw [gameB_prim_sec n G hn α β (by omega) hβ]
    have : 0 ≤ ∑ k ∈ inR n G ⟨β.val / 2, by omega⟩, (if idx n α.val = k.val then x α else 0) :=
      Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hx α])
    split_ifs <;> linarith

lemma rowPay_prim_le (hG : IsRestricted G) (y : Fin (3 * n + 2) → ℝ) (hy : ∀ α, 0 ≤ y α)
    (α : Fin (3 * n + 2)) (hα : α.val < 2 * n) :
    ∑ β, gameA n G α β * y β ≤
      2 * ∑ k ∈ inL n G ⟨α.val / 2, by omega⟩, idxProb n y k.val +
        idxProb n y ((idx n α.val + n + 1) % (2 * n + 2)) := by
  rw [sum_idxProb_eq, Finset.mul_sum]
  unfold idxProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun β _ => ?_)
  by_cases hβ : β.val < 2 * n
  · rw [gameA_pp n G α β hα hβ]
    have hsec : 0 ≤ (if idx n β.val = (idx n α.val + n + 1) % (2 * n + 2) then y β else 0) := by
      split_ifs <;> simp [hy β]
    by_cases hk : (⟨β.val / 2, by omega⟩ : Fin n) ∈ inL n G ⟨α.val / 2, by omega⟩
    · have hb := G_bound n G hG (Sum.inl ⟨α.val / 2, by omega⟩) (Sum.inr ⟨β.val / 2, by omega⟩)
        (by simp) ⟨α.val % 2, by omega⟩ ⟨β.val % 2, by omega⟩
      have hs := Finset.single_le_sum (f := fun k : Fin n => if idx n β.val = k.val then y β else 0)
        (fun k _ => by split_ifs <;> simp [hy β]) hk
      have hid : idx n β.val = β.val / 2 := by unfold idx; rw [if_pos hβ]
      have hs' : y β ≤ ∑ k ∈ inL n G ⟨α.val / 2, by omega⟩, (if idx n β.val = k.val then y β else 0) := by
        refine le_trans (le_of_eq ?_) hs; simp [hid]
      nlinarith [hy β]
    · have h0 : G (Sum.inl ⟨α.val / 2, by omega⟩) (Sum.inr ⟨β.val / 2, by omega⟩) = 0 := by
        classical
        simp only [inL, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        exact hk
      rw [h0]
      have : 0 ≤ ∑ k ∈ inL n G ⟨α.val / 2, by omega⟩, (if idx n β.val = k.val then y β else 0) :=
        Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hy β])
      simp only [Pi.zero_apply, zero_mul]; linarith
  · rw [gameA_prim_sec n G α β hα (by omega)]
    have : 0 ≤ ∑ k ∈ inL n G ⟨α.val / 2, by omega⟩, (if idx n β.val = k.val then y β else 0) :=
      Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hy β])
    split_ifs <;> linarith


/-- the action of index `i` (the bit-0 action for a primary index) -/
def act (i : ℕ) (hi : i < 2 * n + 2) : Fin (3 * n + 2) :=
  ⟨if i < n then 2 * i else i + n, by split_ifs <;> omega⟩

lemma idx_act (i : ℕ) (hi : i < 2 * n + 2) : idx n (act n i hi).val = i := by
  unfold act idx; split_ifs <;> simp_all <;> omega

lemma mod_lt' (a : ℕ) : a % (2 * n + 2) < 2 * n + 2 := Nat.mod_lt _ (by omega)

lemma ff (i : ℕ) (hi : i < 2 * n + 2) : ((i + n + 2) % (2 * n + 2) + n) % (2 * n + 2) = i := by
  rw [nmod (2 * n + 2) (i + n + 2) (by omega)]
  split_ifs with h
  · rw [nmod (2 * n + 2) (i + n + 2 + n) (by omega)]; split_ifs <;> omega
  · rw [nmod (2 * n + 2) (i + n + 2 - (2 * n + 2) + n) (by omega)]; split_ifs <;> omega

lemma gg (j : ℕ) (hj : j < 2 * n + 2) : ((j + n + 1) % (2 * n + 2) + n + 1) % (2 * n + 2) = j := by
  rw [nmod (2 * n + 2) (j + n + 1) (by omega)]
  split_ifs with h
  · rw [nmod (2 * n + 2) (j + n + 1 + n + 1) (by omega)]; split_ifs <;> omega
  · rw [nmod (2 * n + 2) (j + n + 1 - (2 * n + 2) + n + 1) (by omega)]; split_ifs <;> omega

lemma colPay_lower (hG : IsRestricted G) (hn : 0 < n) (x : Fin (3 * n + 2) → ℝ) (hx : ∀ α, 0 ≤ x α)
    (i : ℕ) (hi : i < 2 * n + 2) :
    idxProb n x i ≤ ∑ α, x α * gameB n G α (act n ((i + n + 2) % (2 * n + 2)) (mod_lt' n _)) := by
  unfold idxProb
  refine Finset.sum_le_sum (fun α _ => ?_)
  set β := act n ((i + n + 2) % (2 * n + 2)) (mod_lt' n _)
  have hβi := idx_act n ((i + n + 2) % (2 * n + 2)) (mod_lt' n _)
  have hB0 := gameB_nonneg n G hG α β
  split_ifs with h
  · -- B α β ≥ 1
    have hB1 : 1 ≤ gameB n G α β := by
      by_cases hβs : 2 * n ≤ β.val
      · rw [gameB_sec n G hn α β hβs, hβi, h]
        rw [if_pos (ff n i hi).symm]
        split_ifs <;> norm_num
      · have hβp : β.val < 2 * n := by omega
        have hαs : 2 * n ≤ α.val := by
          have h1 := (idx_prim n β).2 hβp
          rw [hβi, nmod _ _ (by omega)] at h1
          have hin : n ≤ i := by split_ifs at h1 <;> omega
          by_contra hc
          have h3 := (idx_prim n α).2 (by omega)
          rw [h] at h3; omega
        rw [gameB_prim_sec n G hn α β hαs hβp, hβi, h, if_pos (ff n i hi).symm]
    nlinarith [hx α]
  · exact mul_nonneg (hx α) hB0

lemma rowPay_lower (hG : IsRestricted G) (y : Fin (3 * n + 2) → ℝ) (hy : ∀ α, 0 ≤ y α)
    (j : ℕ) (hj : j < 2 * n + 2) :
    idxProb n y j ≤ ∑ β, gameA n G (act n ((j + n + 1) % (2 * n + 2)) (mod_lt' n _)) β * y β := by
  unfold idxProb
  refine Finset.sum_le_sum (fun β _ => ?_)
  set α := act n ((j + n + 1) % (2 * n + 2)) (mod_lt' n _)
  have hαi := idx_act n ((j + n + 1) % (2 * n + 2)) (mod_lt' n _)
  have hA0 := gameA_nonneg n G hG α β
  split_ifs with h
  · have hA1 : 1 ≤ gameA n G α β := by
      by_cases hαs : 2 * n ≤ α.val
      · rw [gameA_sec n G α β hαs, hαi, h]
        rw [if_pos (gg n j hj).symm]
        split_ifs <;> norm_num
      · have hαp : α.val < 2 * n := by omega
        have hβs : 2 * n ≤ β.val := by
          have h1 := (idx_prim n α).2 hαp
          rw [hαi, nmod _ _ (by omega)] at h1
          have hin : n ≤ j := by split_ifs at h1 <;> omega
          by_contra hc
          have h3 := (idx_prim n β).2 (by omega)
          rw [h] at h3; omega
        rw [gameA_prim_sec n G α β hαp hβs, hαi, h, if_pos (gg n j hj).symm]
    nlinarith [hy β]
  · exact mul_nonneg hA0 (hy β)

lemma colPay_secK (hn : 0 < n) (x : Fin (3 * n + 2) → ℝ) (k : ℕ) (hk : k < n) :
    ∑ α, x α * gameB n G α (act n ((k + n + 2) % (2 * n + 2)) (mod_lt' n _)) = 8 * idxProb n x k := by
  have hβi := idx_act n ((k + n + 2) % (2 * n + 2)) (mod_lt' n _)
  have he : (k + n + 2) % (2 * n + 2) = k + n + 2 := Nat.mod_eq_of_lt (by omega)
  rw [colPay_sec n G hn x _ (by unfold act; simp only; split_ifs <;> omega), hβi, he]
  have : (k + n + 2 + n) % (2 * n + 2) = k := by
    rw [nmod _ _ (by omega)]; split_ifs <;> omega
  rw [this, if_pos hk]

lemma rowPay_secK (y : Fin (3 * n + 2) → ℝ) (k : ℕ) (hk : k < n) :
    ∑ β, gameA n G (act n ((k + n + 1) % (2 * n + 2)) (mod_lt' n _)) β * y β = 8 * idxProb n y k := by
  have hαi := idx_act n ((k + n + 1) % (2 * n + 2)) (mod_lt' n _)
  have he : (k + n + 1) % (2 * n + 2) = k + n + 1 := Nat.mod_eq_of_lt (by omega)
  rw [rowPay_sec n G y _ (by unfold act; simp only; split_ifs <;> omega), hαi, he]
  have : (k + n + 1 + n + 1) % (2 * n + 2) = k := by
    rw [nmod _ _ (by omega)]; split_ifs <;> omega
  rw [this, if_pos hk]


lemma exists_big (x : Fin (3 * n + 2) → ℝ) (hs : ∑ α, x α = 1) :
    ∃ i, i < 2 * n + 2 ∧ 1 / (2 * (n : ℝ) + 2) ≤ idxProb n x i := by
  by_contra h
  push Not at h
  have hsum := idxProb_sum n x
  have : ∑ i ∈ Finset.range (2 * n + 2), idxProb n x i <
      ∑ i ∈ Finset.range (2 * n + 2), (1 / (2 * (n : ℝ) + 2)) :=
    Finset.sum_lt_sum_of_nonempty (by simp) (fun i hi => h i (Finset.mem_range.1 hi))
  rw [Finset.sum_const, Finset.card_range, hsum, hs, nsmul_eq_mul] at this
  push_cast at this
  rw [mul_one_div_cancel (by positivity)] at this
  exact lt_irrefl _ this

theorem main (hn : 0 < n) (hG : IsRestricted G)
    (ε : ℝ) (hε : ε < 1 / (48 * (2 * (n : ℝ) + 2)))
    (x y : Fin (3 * n + 2) → ℝ) (hxy : IsEpsWSNE ε (gameA n G) (gameB n G) x y) :
    ∀ i : ℕ, i < 2 * n + 2 →
      1 / (2 * 8 * (2 * (n : ℝ) + 2)) ≤ idxProb n x i ∧
        1 / (2 * 8 * (2 * (n : ℝ) + 2)) ≤ idxProb n y i := by
  obtain ⟨⟨hx0, hxs⟩, ⟨hy0, hys⟩, hrow', hcol'⟩ := hxy
  have hrow : ∀ α, 0 < x α → ∀ α', ∑ β, gameA n G α' β * y β ≤ ∑ β, gameA n G α β * y β + ε := by
    intro α hα α'
    have := hrow' α hα _ (single_mem_stdSimplex ℝ α')
    rwa [payoff_single_left, payoff_single_left] at this
  have hcol : ∀ β, 0 < y β → ∀ β', ∑ α, x α * gameB n G α β' ≤ ∑ α, x α * gameB n G α β + ε := by
    intro β hβ β'
    have := hcol' β hβ _ (single_mem_stdSimplex ℝ β')
    rwa [payoff_single_right, payoff_single_right] at this
  set Nr : ℝ := 2 * (n : ℝ) + 2 with hNr
  have hNpos : 0 < Nr := by positivity
  set c : ℝ := 1 / (2 * 8 * Nr) with hc
  -- best payoffs are at least 1/N
  obtain ⟨i0, hi0, hbig⟩ := exists_big n x hxs
  obtain ⟨j0, hj0, hbigy⟩ := exists_big n y hys
  have hbestC := le_trans hbig (colPay_lower n G hG hn x hx0 i0 hi0)
  have hbestR := le_trans hbigy (rowPay_lower n G hG y hy0 j0 hj0)
  set β0 := act n ((i0 + n + 2) % (2 * n + 2)) (mod_lt' n _)
  set α0 := act n ((j0 + n + 1) % (2 * n + 2)) (mod_lt' n _)
  -- L1
  have L1 : ∀ i, i < 2 * n + 2 → idxProb n x i < c →
      ∀ β : Fin (3 * n + 2), idx n β.val = (i + n + 2) % (2 * n + 2) → y β = 0 := by
    intro i hi hlow β hβ
    by_contra hne
    have hpos : 0 < y β := lt_of_le_of_ne (hy0 β) (Ne.symm hne)
    have hge := hcol β hpos β0
    have hii : (idx n β.val + n) % (2 * n + 2) = i := by rw [hβ]; exact ff n i hi
    by_cases hβs : 2 * n ≤ β.val
    · rw [colPay_sec n G hn x β hβs, hii] at hge
      have hX := idxProb_nonneg n x hx0 i
      have h8 : (if i < n then (8:ℝ) else 1) * idxProb n x i ≤ 8 * idxProb n x i := by
        split_ifs <;> nlinarith
      have : 1 / Nr ≤ 8 * c + ε := by linarith
      rw [hc] at this
      have e1 : 8 * (1 / (2 * 8 * Nr)) = 1 / (2 * Nr) := by field_simp; try ring
      rw [e1] at this
      have : 1 / (2 * Nr) ≤ ε := by
        have : 1 / Nr = 1 / (2 * Nr) + 1 / (2 * Nr) := by field_simp; try ring
        linarith
      have : 1 / (2 * Nr) < 1 / (48 * Nr) := lt_of_le_of_lt this hε
      have : 1 / (48 * Nr) < 1 / (2 * Nr) := by
        apply one_div_lt_one_div_of_lt (by positivity); linarith
      linarith
    · have hβp : β.val < 2 * n := by omega
      have hup := colPay_prim_le n G hG hn x hx0 β hβp
      rw [hii] at hup
      set P := ∑ α, x α * gameB n G α β
      have hk : ∀ k ∈ inR n G ⟨β.val / 2, by omega⟩, 8 * idxProb n x k.val ≤ P + ε := by
        intro k _
        have := hcol β hpos (act n ((k.val + n + 2) % (2 * n + 2)) (mod_lt' n _))
        rwa [colPay_secK n G hn x k.val k.isLt] at this
      have hsum : ∑ k ∈ inR n G ⟨β.val / 2, by omega⟩, idxProb n x k.val ≤ 2 * ((P + ε) / 8) := by
        calc ∑ k ∈ inR n G ⟨β.val / 2, by omega⟩, idxProb n x k.val
            ≤ ∑ k ∈ inR n G ⟨β.val / 2, by omega⟩, (P + ε) / 8 :=
              Finset.sum_le_sum (fun k hk' => by have := hk k hk'; linarith)
          _ = (inR n G ⟨β.val / 2, by omega⟩).card * ((P + ε) / 8) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((P + ε) / 8) := by
              have hcard : ((inR n G ⟨β.val / 2, by omega⟩).card : ℝ) ≤ 2 := by
                exact_mod_cast inR_card n G hG _
              have : 0 ≤ (P + ε) / 8 := by
                have : 0 < 1 / Nr := by positivity
                linarith
              nlinarith
      have hPle : P ≤ ε + 2 * c := by linarith
      have : 1 / Nr ≤ 2 * ε + 2 * c := by linarith
      rw [hc] at this
      have e1 : 2 * (1 / (2 * 8 * Nr)) = 1 / (8 * Nr) := by field_simp; try ring
      rw [e1] at this
      have e2 : 1 / Nr = 1 / (8 * Nr) + 7 / (8 * Nr) := by field_simp; try ring
      have : 7 / (8 * Nr) ≤ 2 * ε := by linarith
      have : 2 * ε < 2 / (48 * Nr) := by
        have := hε; rw [show 2 / (48 * Nr) = 2 * (1 / (48 * Nr)) by ring]; linarith
      have : 2 / (48 * Nr) < 7 / (8 * Nr) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  -- L2
  have L2 : ∀ j, j < 2 * n + 2 → idxProb n y j < c →
      ∀ α : Fin (3 * n + 2), idx n α.val = (j + n + 1) % (2 * n + 2) → x α = 0 := by
    intro j hj hlow α hα
    by_contra hne
    have hpos : 0 < x α := lt_of_le_of_ne (hx0 α) (Ne.symm hne)
    have hge := hrow α hpos α0
    have hjj : (idx n α.val + n + 1) % (2 * n + 2) = j := by rw [hα]; exact gg n j hj
    by_cases hαs : 2 * n ≤ α.val
    · rw [rowPay_sec n G y α hαs, hjj] at hge
      have hY := idxProb_nonneg n y hy0 j
      have h8 : (if j < n then (8:ℝ) else 1) * idxProb n y j ≤ 8 * idxProb n y j := by
        split_ifs <;> nlinarith
      have : 1 / Nr ≤ 8 * c + ε := by linarith
      rw [hc] at this
      have e1 : 8 * (1 / (2 * 8 * Nr)) = 1 / (2 * Nr) := by field_simp; try ring
      rw [e1] at this
      have : 1 / (2 * Nr) ≤ ε := by
        have : 1 / Nr = 1 / (2 * Nr) + 1 / (2 * Nr) := by field_simp; try ring
        linarith
      have : 1 / (2 * Nr) < 1 / (48 * Nr) := lt_of_le_of_lt this hε
      have : 1 / (48 * Nr) < 1 / (2 * Nr) := by
        apply one_div_lt_one_div_of_lt (by positivity); linarith
      linarith
    · have hαp : α.val < 2 * n := by omega
      have hup := rowPay_prim_le n G hG y hy0 α hαp
      rw [hjj] at hup
      set P := ∑ β, gameA n G α β * y β
      have hk : ∀ k ∈ inL n G ⟨α.val / 2, by omega⟩, 8 * idxProb n y k.val ≤ P + ε := by
        intro k _
        have := hrow α hpos (act n ((k.val + n + 1) % (2 * n + 2)) (mod_lt' n _))
        rwa [rowPay_secK n G y k.val k.isLt] at this
      have hsum : ∑ k ∈ inL n G ⟨α.val / 2, by omega⟩, idxProb n y k.val ≤ 2 * ((P + ε) / 8) := by
        calc ∑ k ∈ inL n G ⟨α.val / 2, by omega⟩, idxProb n y k.val
            ≤ ∑ k ∈ inL n G ⟨α.val / 2, by omega⟩, (P + ε) / 8 :=
              Finset.sum_le_sum (fun k hk' => by have := hk k hk'; linarith)
          _ = (inL n G ⟨α.val / 2, by omega⟩).card * ((P + ε) / 8) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((P + ε) / 8) := by
              have hcard : ((inL n G ⟨α.val / 2, by omega⟩).card : ℝ) ≤ 2 := by
                exact_mod_cast inL_card n G hG _
              have : 0 ≤ (P + ε) / 8 := by
                have : 0 < 1 / Nr := by positivity
                linarith
              nlinarith
      have hPle : P ≤ ε + 2 * c := by linarith
      have : 1 / Nr ≤ 2 * ε + 2 * c := by linarith
      rw [hc] at this
      have e1 : 2 * (1 / (2 * 8 * Nr)) = 1 / (8 * Nr) := by field_simp; try ring
      rw [e1] at this
      have e2 : 1 / Nr = 1 / (8 * Nr) + 7 / (8 * Nr) := by field_simp; try ring
      have : 7 / (8 * Nr) ≤ 2 * ε := by linarith
      have : 2 * ε < 2 / (48 * Nr) := by
        have := hε; rw [show 2 / (48 * Nr) = 2 * (1 / (48 * Nr)) by ring]; linarith
      have : 2 / (48 * Nr) < 7 / (8 * Nr) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  have hcpos : 0 < c := by positivity
  -- cycle
  have cyc : ∀ i, i < 2 * n + 2 → idxProb n x i < c → idxProb n x ((i + 1) % (2 * n + 2)) < c := by
    intro i hi hlow
    have hy : idxProb n y ((i + n + 2) % (2 * n + 2)) = 0 :=
      idxProb_zero_of n y _ (fun β hβ => L1 i hi hlow β hβ)
    have hx : idxProb n x ((((i + n + 2) % (2 * n + 2)) + n + 1) % (2 * n + 2)) = 0 :=
      idxProb_zero_of n x _ (fun α hα => L2 _ (mod_lt' n _) (by rw [hy]; exact hcpos) α hα)
    have he : (((i + n + 2) % (2 * n + 2)) + n + 1) % (2 * n + 2) = (i + 1) % (2 * n + 2) := by
      rw [nmod (2 * n + 2) (i + n + 2) (by omega)]
      split_ifs with h
      · rw [nmod (2 * n + 2) (i + n + 2 + n + 1) (by omega), nmod (2 * n + 2) (i + 1) (by omega)]
        split_ifs <;> omega
      · rw [nmod (2 * n + 2) (i + n + 2 - (2 * n + 2) + n + 1) (by omega),
          nmod (2 * n + 2) (i + 1) (by omega)]
        split_ifs <;> omega
    rw [← he, hx]; exact hcpos
  have hxall : ∀ i, i < 2 * n + 2 → c ≤ idxProb n x i := by
    intro i0' hi0'
    by_contra hlt
    push Not at hlt
    have hall : ∀ t, idxProb n x ((i0' + t) % (2 * n + 2)) < c := by
      intro t
      induction t with
      | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hi0']; exact hlt
      | succ t ih =>
        have := cyc _ (mod_lt' n _) ih
        rwa [Nat.mod_add_mod, Nat.add_assoc] at this
    have hall' : ∀ k, k < 2 * n + 2 → idxProb n x k < c := by
      intro k hk
      have := hall (k + (2 * n + 2) - i0')
      have e : (i0' + (k + (2 * n + 2) - i0')) % (2 * n + 2) = k := by
        rw [show i0' + (k + (2 * n + 2) - i0') = k + (2 * n + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk]
      rwa [e] at this
    have hsum := idxProb_sum n x
    rw [hxs] at hsum
    have : ∑ i ∈ Finset.range (2 * n + 2), idxProb n x i <
        ∑ i ∈ Finset.range (2 * n + 2), c :=
      Finset.sum_lt_sum_of_nonempty (by simp) (fun i hi => hall' i (Finset.mem_range.1 hi))
    rw [Finset.sum_const, Finset.card_range, hsum, nsmul_eq_mul, hc] at this
    push_cast at this
    have e : (2 * (n:ℝ) + 2) * (1 / (2 * 8 * Nr)) = 1 / 16 := by rw [hNr]; field_simp; ring
    rw [e] at this; norm_num at this
  intro i hi
  refine ⟨hxall i hi, ?_⟩
  by_contra hlt
  push Not at hlt
  have hx : idxProb n x ((i + n + 1) % (2 * n + 2)) = 0 :=
    idxProb_zero_of n x _ (fun α hα => L2 i hi hlt α hα)
  have := hxall ((i + n + 1) % (2 * n + 2)) (mod_lt' n _)
  rw [hx] at this
  linarith



end SparseWinLose.L2

open SparseWinLose in
theorem solution (n : ℕ) (hn : 0 < n) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)
    (hG : IsRestricted G) (hL : ∀ i i' : Fin n, G (Sum.inl i) (Sum.inl i') = 0)
    (hR : ∀ j j' : Fin n, G (Sum.inr j) (Sum.inr j') = 0)
    (δ ε : ℝ) (hδ : δ < 1 / 2) (hε : ε = δ / (3 * 8 * (2 * (n : ℝ) + 2)))
    (x y : Fin (3 * n + 2) → ℝ) (hxy : IsEpsWSNE ε (Thm2.gameA n G) (Thm2.gameB n G) x y) :
    ∀ i : ℕ, i < 2 * n + 2 →
      1 / (2 * 8 * (2 * (n : ℝ) + 2)) ≤ Thm2.idxProb n x i ∧
        1 / (2 * 8 * (2 * (n : ℝ) + 2)) ≤ Thm2.idxProb n y i := by
  have hNpos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hε' : ε < 1 / (48 * (2 * (n : ℝ) + 2)) := by
    rw [hε, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact SparseWinLose.L2.main n G hn hG ε hε' x y hxy
