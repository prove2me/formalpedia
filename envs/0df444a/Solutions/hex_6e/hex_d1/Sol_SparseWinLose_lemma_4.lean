-- Prove2me | solution 1 for SparseWinLose.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:42:11.874924+00:00
-- url     : https://prove2.me/submissions/e4656fb1-cd96-4e1f-8299-c250a654b2aa

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_13.hex_3b.Def_SparseWinLose_Thm2Game
import Theorems.hex_77.hex_41.Thm_SparseWinLose_lemma_2
import Theorems.hex_4d.hex_fd.Thm_SparseWinLose_lemma_3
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


end SparseWinLose.L2

namespace SparseWinLose.L4
open scoped BigOperators
open SparseWinLose SparseWinLose.Thm2

lemma range_pairs (g : ℕ → ℝ) : ∀ n : ℕ,
    ∑ β ∈ Finset.range (2 * n), g β = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, range_pairs g n]; ring

lemma pairsum (n : ℕ) (F : Fin n → Fin 2 → ℝ) (H : Fin (3 * n + 2) → ℝ)
    (hH : ∀ β : Fin (3 * n + 2), 2 * n ≤ β.val → H β = 0)
    (hF : ∀ (k : Fin n) (b : Fin 2), H ⟨2 * k.val + b.val, by omega⟩ = F k b) :
    ∑ β, H β = ∑ k, ∑ b, F k b := by
  set h : ℕ → ℝ := fun β => if hβ : β < 3 * n + 2 then H ⟨β, hβ⟩ else 0 with hh
  have e1 : ∑ β, H β = ∑ β ∈ Finset.range (3 * n + 2), h β := by
    rw [← Fin.sum_univ_eq_sum_range (fun β => h β)]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    simp [hh, β.isLt]
  rw [e1, show 3 * n + 2 = 2 * n + (n + 2) by ring, Finset.sum_range_add]
  have e2 : ∑ x ∈ Finset.range (n + 2), h (2 * n + x) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    simp only [hh]
    split_ifs with h1
    · exact hH _ (by simp)
    · rfl
  rw [e2, add_zero, range_pairs h n]
  rw [← Fin.sum_univ_eq_sum_range (fun k => h (2 * k) + h (2 * k + 1)) n]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Fin.sum_univ_two]
  have a0 := hF k 0
  have a1 := hF k 1
  simp only [Fin.val_zero, Fin.val_one, add_zero] at a0 a1
  simp only [hh, dif_pos (show 2 * k.val < 3 * n + 2 by omega),
    dif_pos (show 2 * k.val + 1 < 3 * n + 2 by omega)]
  rw [a0, a1]

lemma idxProb_prim (n : ℕ) (x : Fin (3 * n + 2) → ℝ) (i : ℕ) (hi : i < n) :
    idxProb n x i = x ⟨2 * i, by omega⟩ + x ⟨2 * i + 1, by omega⟩ := by
  unfold idxProb
  rw [Finset.sum_eq_add (⟨2 * i, by omega⟩ : Fin (3 * n + 2)) ⟨2 * i + 1, by omega⟩]
  · rw [if_pos (by unfold idx; rw [if_pos (by simp; omega)]; simp),
      if_pos (by unfold idx; rw [if_pos (by simp; omega)]; simp; omega)]
  · intro h; simp [Fin.ext_iff] at h
  · intro c _ hc
    rw [if_neg]
    intro h
    unfold idx at h
    obtain ⟨h1, h2⟩ := hc
    apply (show c.val ≠ 2 * i ∧ c.val ≠ 2 * i + 1 from
      ⟨fun e => h1 (Fin.ext e), fun e => h2 (Fin.ext e)⟩).elim
    intro a b
    split_ifs at h <;> omega
  · simp
  · simp

/-- abstract core of Lemma 4 -/
lemma core (n : ℕ) (W : Fin n → ℝ) (c ε δ : ℝ) (k0 : Fin n) (hc : 0 < c) (hW : c ≤ W k0)
    (hW' : ∀ k, |W k - W k0| ≤ ε / 8) (Δ : Fin n → ℝ) (hΔ : ∀ k, |Δ k| ≤ 2)
    (S : Finset (Fin n)) (hS : S.card ≤ 2) (hΔS : ∀ k, k ∉ S → Δ k = 0)
    (h : ∑ k, W k * Δ k ≤ ε) (hδ : 3 / 2 * ε / c ≤ δ) (hδ0 : 0 ≤ δ) : ∑ k, Δ k ≤ δ := by
  by_cases hneg : ∑ k, Δ k ≤ 0
  · linarith
  push Not at hneg
  have hsplit : ∑ k, W k * Δ k = W k0 * ∑ k, Δ k + ∑ k, (W k - W k0) * Δ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext k; ring
  have herr : -(ε / 2) ≤ ∑ k, (W k - W k0) * Δ k := by
    have e : ∑ k, (W k - W k0) * Δ k = ∑ k ∈ S, (W k - W k0) * Δ k := by
      rw [Finset.sum_subset (Finset.subset_univ S)]
      intro k _ hk; rw [hΔS k hk, mul_zero]
    rw [e]
    have hb : ∀ k ∈ S, -(ε / 8 * 2) ≤ (W k - W k0) * Δ k := by
      intro k _
      have h1 := hW' k; have h2 := hΔ k
      have := abs_mul (W k - W k0) (Δ k)
      have h3 : |(W k - W k0) * Δ k| ≤ ε / 8 * 2 := by
        rw [this]; exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      exact (abs_le.1 h3).1
    have := Finset.sum_le_sum hb
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have hε0 : 0 ≤ ε := by have := hW' k0; simp at this; linarith
    have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS
    nlinarith
  have : W k0 * ∑ k, Δ k ≤ 3 / 2 * ε := by linarith
  have h2 : c * ∑ k, Δ k ≤ 3 / 2 * ε := le_trans (mul_le_mul_of_nonneg_right hW hneg.le) this
  calc ∑ k, Δ k = (c * ∑ k, Δ k) / c := by field_simp
    _ ≤ 3 / 2 * ε / c := by apply div_le_div_of_nonneg_right h2 hc.le
    _ ≤ δ := hδ

end SparseWinLose.L4

namespace SparseWinLose.L4
open scoped BigOperators
open SparseWinLose SparseWinLose.Thm2

variable (n : ℕ) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)

lemma gameA_pair (i k : Fin n) (a b : Fin 2) :
    gameA n G ⟨2 * i.val + a.val, by omega⟩ ⟨2 * k.val + b.val, by omega⟩ = G (Sum.inl i) (Sum.inr k) a b := by
  rw [L2.gameA_pp n G _ _ (by simp; omega) (by simp; omega)]
  congr 3 <;> first | (apply Fin.ext; simp; omega) | (simp; omega) | omega | (ext; simp; omega)

lemma gameB_pair (k j : Fin n) (s b : Fin 2) :
    gameB n G ⟨2 * k.val + s.val, by omega⟩ ⟨2 * j.val + b.val, by omega⟩ = G (Sum.inr j) (Sum.inl k) b s := by
  rw [L2.gameB_pp n G _ _ (by simp; omega) (by simp; omega)]
  congr 3 <;> first | (apply Fin.ext; simp; omega) | (simp; omega) | omega | (ext; simp; omega)

lemma bit_eq (x : Fin (3 * n + 2) → ℝ) (k : Fin n) (hX : 0 < idxProb n x k.val) (b : Fin 2) :
    bitStrat n x k b = x ⟨2 * k.val + b.val, by omega⟩ / idxProb n x k.val := by
  have hX' := idxProb_prim n x k.val k.isLt
  fin_cases b
  · simp only [bitStrat, Matrix.cons_val_zero, Fin.zero_eta, Fin.val_zero, add_zero]
    rw [eq_div_iff hX.ne', sub_mul, div_mul_cancel₀ _ hX.ne', hX']; ring
  · simp [bitStrat]

lemma polyUtil_left (hL : ∀ i i' : Fin n, G (Sum.inl i) (Sum.inl i') = 0)
    (σ : Fin n ⊕ Fin n → Fin 2 → ℝ) (i : Fin n) (a : Fin 2) :
    polyUtil G σ (Sum.inl i) a = ∑ k, ∑ b, G (Sum.inl i) (Sum.inr k) a b * σ (Sum.inr k) b := by
  unfold polyUtil
  rw [Fintype.sum_sum_type]
  have : ∑ k : Fin n, (if (Sum.inl k : Fin n ⊕ Fin n) = Sum.inl i then 0 else
      ∑ b, G (Sum.inl i) (Sum.inl k) a b * σ (Sum.inl k) b) = 0 :=
    Finset.sum_eq_zero (fun k _ => by split_ifs <;> simp [hL])
  rw [this, zero_add]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [if_neg (by simp)]

lemma polyUtil_right (hR : ∀ j j' : Fin n, G (Sum.inr j) (Sum.inr j') = 0)
    (σ : Fin n ⊕ Fin n → Fin 2 → ℝ) (j : Fin n) (b : Fin 2) :
    polyUtil G σ (Sum.inr j) b = ∑ k, ∑ s, G (Sum.inr j) (Sum.inl k) b s * σ (Sum.inl k) s := by
  unfold polyUtil
  rw [Fintype.sum_sum_type]
  have : ∑ k : Fin n, (if (Sum.inr k : Fin n ⊕ Fin n) = Sum.inr j then 0 else
      ∑ s, G (Sum.inr j) (Sum.inr k) b s * σ (Sum.inr k) s) = 0 :=
    Finset.sum_eq_zero (fun k _ => by split_ifs <;> simp [hR])
  rw [this, add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [if_neg (by simp)]

lemma rowDiff (y : Fin (3 * n + 2) → ℝ) (i : Fin n) (a a' : Fin 2) :
    ∑ β, gameA n G ⟨2 * i.val + a'.val, by omega⟩ β * y β - ∑ β, gameA n G ⟨2 * i.val + a.val, by omega⟩ β * y β
      = ∑ k, ∑ b, (G (Sum.inl i) (Sum.inr k) a' b - G (Sum.inl i) (Sum.inr k) a b) * y ⟨2 * k.val + b.val, by omega⟩ := by
  rw [← Finset.sum_sub_distrib]
  apply pairsum n
  · intro β hβ
    rw [L2.gameA_prim_sec n G _ β (by simp; omega) hβ, L2.gameA_prim_sec n G _ β (by simp; omega) hβ]
    have : idx n (2 * i.val + a'.val) = idx n (2 * i.val + a.val) := by
      unfold idx; rw [if_pos (by omega), if_pos (by omega)]; omega
    simp only [this]; ring
  · intro k b
    rw [gameA_pair, gameA_pair]; ring

lemma colDiff (hn : 0 < n) (x : Fin (3 * n + 2) → ℝ) (j : Fin n) (b b' : Fin 2) :
    ∑ α, x α * gameB n G α ⟨2 * j.val + b'.val, by omega⟩ - ∑ α, x α * gameB n G α ⟨2 * j.val + b.val, by omega⟩
      = ∑ k, ∑ s, (G (Sum.inr j) (Sum.inl k) b' s - G (Sum.inr j) (Sum.inl k) b s) * x ⟨2 * k.val + s.val, by omega⟩ := by
  rw [← Finset.sum_sub_distrib]
  apply pairsum n
  · intro α hα
    rw [L2.gameB_prim_sec n G hn α _ hα (by simp; omega), L2.gameB_prim_sec n G hn α _ hα (by simp; omega)]
    have : idx n (2 * j.val + b'.val) = idx n (2 * j.val + b.val) := by
      unfold idx; rw [if_pos (by omega), if_pos (by omega)]; omega
    simp only [this]; ring
  · intro k s
    rw [gameB_pair, gameB_pair]; ring

end SparseWinLose.L4

open SparseWinLose in
theorem solution (n : ℕ) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)
    (hG : IsRestricted G) (hL : ∀ i i' : Fin n, G (Sum.inl i) (Sum.inl i') = 0)
    (hR : ∀ j j' : Fin n, G (Sum.inr j) (Sum.inr j') = 0)
    (δ ε : ℝ) (hδ : δ < 1 / 2) (hε : ε = δ / (3 * 8 * (2 * (n : ℝ) + 2)))
    (x y : Fin (3 * n + 2) → ℝ) (hxy : IsEpsWSNE ε (Thm2.gameA n G) (Thm2.gameB n G) x y) :
    IsPolyWSNE δ G (Thm2.polyProfile n x y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun i => ?_, fun i => ?_⟩ <;> rcases i with i | i <;> exact i.elim0
  have hL2 := SparseWinLose.lemma_2 n hn G hG hL hR δ ε hδ hε x y hxy
  have hL3 := SparseWinLose.lemma_3 n G hG hL hR δ ε hδ hε x y hxy
  obtain ⟨⟨hx0, hxs⟩, ⟨hy0, hys⟩, hrow', hcol'⟩ := hxy
  have hrow : ∀ α, 0 < x α → ∀ α', ∑ β, Thm2.gameA n G α' β * y β ≤ ∑ β, Thm2.gameA n G α β * y β + ε := by
    intro α hα α'
    have := hrow' α hα _ (single_mem_stdSimplex ℝ α')
    rwa [SparseWinLose.L2.payoff_single_left, SparseWinLose.L2.payoff_single_left] at this
  have hcol : ∀ β, 0 < y β → ∀ β', ∑ α, x α * Thm2.gameB n G α β' ≤ ∑ α, x α * Thm2.gameB n G α β + ε := by
    intro β hβ β'
    have := hcol' β hβ _ (single_mem_stdSimplex ℝ β')
    rwa [SparseWinLose.L2.payoff_single_right, SparseWinLose.L2.payoff_single_right] at this
  have hNpos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  -- ε ≥ 0
  have hε0 : 0 ≤ ε := by
    obtain ⟨α, hα⟩ : ∃ α, 0 < x α := by
      by_contra h; push Not at h
      have : ∑ α, x α ≤ 0 := Finset.sum_nonpos (fun α _ => h α)
      linarith
    have := hrow α hα α; linarith
  have hδeq : δ = 3 * 8 * (2 * (n : ℝ) + 2) * ε := by rw [hε]; field_simp
  have hδ0 : 0 ≤ δ := by rw [hδeq]; positivity
  set c : ℝ := 1 / (2 * 8 * (2 * (n : ℝ) + 2)) with hc
  have hcpos : 0 < c := by positivity
  have hcδ : 3 / 2 * ε / c ≤ δ := by
    have e : 3 / 2 * ε / c = 3 * 8 * (2 * (n : ℝ) + 2) * ε := by rw [hc]; field_simp; try ring
    rw [e, hδeq]
  set k0 : Fin n := ⟨0, hn⟩
  have hX : ∀ k : Fin n, 0 < Thm2.idxProb n x k.val := fun k => lt_of_lt_of_le hcpos (hL2 k.val (by omega)).1
  have hY : ∀ k : Fin n, 0 < Thm2.idxProb n y k.val := fun k => lt_of_lt_of_le hcpos (hL2 k.val (by omega)).2
  refine ⟨fun p => ?_, fun p a ha a' => ?_⟩
  · -- strategies are distributions on {0,1}
    rcases p with i | j
    · show Thm2.bitStrat n x i ∈ stdSimplex ℝ (Fin 2)
      refine ⟨fun b => ?_, ?_⟩
      · rw [SparseWinLose.L4.bit_eq n x i (hX i) b]; exact div_nonneg (hx0 _) (hX i).le
      · rw [Fin.sum_univ_two, SparseWinLose.L4.bit_eq n x i (hX i), SparseWinLose.L4.bit_eq n x i (hX i),
          ← add_div]
        have e := SparseWinLose.L4.idxProb_prim n x i.val i.isLt
        simp only [Fin.val_zero, Fin.val_one, add_zero]
        rw [← e]
        exact div_self (hX i).ne'
    · show Thm2.bitStrat n y j ∈ stdSimplex ℝ (Fin 2)
      refine ⟨fun b => ?_, ?_⟩
      · rw [SparseWinLose.L4.bit_eq n y j (hY j) b]; exact div_nonneg (hy0 _) (hY j).le
      · rw [Fin.sum_univ_two, SparseWinLose.L4.bit_eq n y j (hY j), SparseWinLose.L4.bit_eq n y j (hY j),
          ← add_div]
        have e := SparseWinLose.L4.idxProb_prim n y j.val j.isLt
        simp only [Fin.val_zero, Fin.val_one, add_zero]
        rw [← e]
        exact div_self (hY j).ne'
  rcases p with i | j
  · -- left player i
    have hσ : ∀ (k : Fin n) (b : Fin 2), Thm2.polyProfile n x y (Sum.inr k) b =
        y ⟨2 * k.val + b.val, by omega⟩ / Thm2.idxProb n y k.val := by
      intro k b; exact SparseWinLose.L4.bit_eq n y k (hY k) b
    have hxa : 0 < x ⟨2 * i.val + a.val, by omega⟩ := by
      have : Thm2.polyProfile n x y (Sum.inl i) a = x ⟨2 * i.val + a.val, by omega⟩ / Thm2.idxProb n x i.val :=
        SparseWinLose.L4.bit_eq n x i (hX i) a
      rw [this] at ha
      exact (div_pos_iff_of_pos_right (hX i)).1 ha
    have hw := hrow _ hxa ⟨2 * i.val + a'.val, by omega⟩
    have hd := SparseWinLose.L4.rowDiff n G y i a a'
    set Δ : Fin n → ℝ := fun k => (∑ b, (G (Sum.inl i) (Sum.inr k) a' b - G (Sum.inl i) (Sum.inr k) a b) *
      y ⟨2 * k.val + b.val, by omega⟩) / Thm2.idxProb n y k.val with hΔ
    have key : ∑ k, Δ k ≤ δ := by
      apply SparseWinLose.L4.core n (fun k => Thm2.idxProb n y k.val) c ε δ k0 hcpos
        (hL2 0 (by omega)).2 (fun k => (hL3 k.val 0 k.isLt hn).2) Δ _ (SparseWinLose.L2.inL n G i)
        (SparseWinLose.L2.inL_card n G hG i) _ _ hcδ hδ0
      · intro k
        rw [hΔ]; dsimp only
        rw [abs_div, abs_of_pos (hY k), div_le_iff₀ (hY k)]
        rw [Fin.sum_univ_two, SparseWinLose.L4.idxProb_prim n y k.val k.isLt]
        simp only [Fin.val_zero, Fin.val_one, add_zero]
        have h1 := SparseWinLose.L2.G_bound n G hG (Sum.inl i) (Sum.inr k) (by simp) a' 0
        have h2 := SparseWinLose.L2.G_bound n G hG (Sum.inl i) (Sum.inr k) (by simp) a 0
        have h3 := SparseWinLose.L2.G_bound n G hG (Sum.inl i) (Sum.inr k) (by simp) a' 1
        have h4 := SparseWinLose.L2.G_bound n G hG (Sum.inl i) (Sum.inr k) (by simp) a 1
        have y0 := hy0 ⟨2 * k.val, by omega⟩
        have y1 := hy0 ⟨2 * k.val + 1, by omega⟩
        rw [abs_le]; constructor <;> nlinarith
      · intro k hk
        have h0 : G (Sum.inl i) (Sum.inr k) = 0 := by
          classical
          simp only [SparseWinLose.L2.inL, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
          exact hk
        rw [hΔ]; dsimp only; rw [h0]; simp
      · have e : ∑ k, Thm2.idxProb n y k.val * Δ k = ∑ k, ∑ b, (G (Sum.inl i) (Sum.inr k) a' b -
            G (Sum.inl i) (Sum.inr k) a b) * y ⟨2 * k.val + b.val, by omega⟩ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hΔ]; dsimp only; field_simp [(hY k).ne']
        rw [e, ← hd]; linarith
    have e2 : polyUtil G (Thm2.polyProfile n x y) (Sum.inl i) a' -
        polyUtil G (Thm2.polyProfile n x y) (Sum.inl i) a = ∑ k, Δ k := by
      rw [SparseWinLose.L4.polyUtil_left n G hL, SparseWinLose.L4.polyUtil_left n G hL,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hΔ]; dsimp only
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hσ k b]; ring
    linarith
  · -- right player j
    have hσ : ∀ (k : Fin n) (s : Fin 2), Thm2.polyProfile n x y (Sum.inl k) s =
        x ⟨2 * k.val + s.val, by omega⟩ / Thm2.idxProb n x k.val := by
      intro k s; exact SparseWinLose.L4.bit_eq n x k (hX k) s
    have hya : 0 < y ⟨2 * j.val + a.val, by omega⟩ := by
      have : Thm2.polyProfile n x y (Sum.inr j) a = y ⟨2 * j.val + a.val, by omega⟩ / Thm2.idxProb n y j.val :=
        SparseWinLose.L4.bit_eq n y j (hY j) a
      rw [this] at ha
      exact (div_pos_iff_of_pos_right (hY j)).1 ha
    have hw := hcol _ hya ⟨2 * j.val + a'.val, by omega⟩
    have hd := SparseWinLose.L4.colDiff n G hn x j a a'
    set Δ : Fin n → ℝ := fun k => (∑ s, (G (Sum.inr j) (Sum.inl k) a' s - G (Sum.inr j) (Sum.inl k) a s) *
      x ⟨2 * k.val + s.val, by omega⟩) / Thm2.idxProb n x k.val with hΔ
    have key : ∑ k, Δ k ≤ δ := by
      apply SparseWinLose.L4.core n (fun k => Thm2.idxProb n x k.val) c ε δ k0 hcpos
        (hL2 0 (by omega)).1 (fun k => (hL3 k.val 0 k.isLt hn).1) Δ _ (SparseWinLose.L2.inR n G j)
        (SparseWinLose.L2.inR_card n G hG j) _ _ hcδ hδ0
      · intro k
        rw [hΔ]; dsimp only
        rw [abs_div, abs_of_pos (hX k), div_le_iff₀ (hX k)]
        rw [Fin.sum_univ_two, SparseWinLose.L4.idxProb_prim n x k.val k.isLt]
        simp only [Fin.val_zero, Fin.val_one, add_zero]
        have h1 := SparseWinLose.L2.G_bound n G hG (Sum.inr j) (Sum.inl k) (by simp) a' 0
        have h2 := SparseWinLose.L2.G_bound n G hG (Sum.inr j) (Sum.inl k) (by simp) a 0
        have h3 := SparseWinLose.L2.G_bound n G hG (Sum.inr j) (Sum.inl k) (by simp) a' 1
        have h4 := SparseWinLose.L2.G_bound n G hG (Sum.inr j) (Sum.inl k) (by simp) a 1
        have y0 := hx0 ⟨2 * k.val, by omega⟩
        have y1 := hx0 ⟨2 * k.val + 1, by omega⟩
        rw [abs_le]; constructor <;> nlinarith
      · intro k hk
        have h0 : G (Sum.inr j) (Sum.inl k) = 0 := by
          classical
          simp only [SparseWinLose.L2.inR, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
          exact hk
        rw [hΔ]; dsimp only; rw [h0]; simp
      · have e : ∑ k, Thm2.idxProb n x k.val * Δ k = ∑ k, ∑ s, (G (Sum.inr j) (Sum.inl k) a' s -
            G (Sum.inr j) (Sum.inl k) a s) * x ⟨2 * k.val + s.val, by omega⟩ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hΔ]; dsimp only; field_simp [(hX k).ne']
        rw [e, ← hd]; linarith
    have e2 : polyUtil G (Thm2.polyProfile n x y) (Sum.inr j) a' -
        polyUtil G (Thm2.polyProfile n x y) (Sum.inr j) a = ∑ k, Δ k := by
      rw [SparseWinLose.L4.polyUtil_right n G hR, SparseWinLose.L4.polyUtil_right n G hR,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hΔ]; dsimp only
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [hσ k s]; ring
    linarith
