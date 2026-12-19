-- Prove2me | solution 1 for AutobidInapprox.label_gadget_seq_revenue_bound_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:19:43.337351+00:00
-- url     : https://prove2.me/submissions/56d8b816-9ab1-4032-82e5-9fd5a6995b48

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace LGS

set_option linter.unusedSectionVars false

variable (L : Type) [Fintype L] (η M K : ℝ)

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

def xx : L → Option L → ℝ := fun σ j =>
  match j with
  | none => 1 / (Fintype.card L : ℝ)
  | some σ' => if σ = σ' then 1 else 0

theorem val_none (σ : L) : (labelGadget L η M K).val σ none = η * K := by
  simp [labelGadget]

theorem val_self (σ : L) : (labelGadget L η M K).val σ (some σ) = η * M := by
  simp [labelGadget]

theorem val_ne {σ σ' : L} (h : σ ≠ σ') : (labelGadget L η M K).val σ (some σ') = η := by
  simp [labelGadget, h]

theorem bid_eq (t : ℝ) (σ : L) (j : Option L) :
    (labelGadget L η M K).bid (fun _ => t) σ j = t * (labelGadget L η M K).val σ j := rfl

theorem price_eq (t : ℝ) (σ : L) (j : Option L) :
    (labelGadget L η M K).price (fun _ => t) σ j =
      (labelGadget L η M K).highestOther (fun _ => t) σ j := by
  unfold Instance.price Instance.effReserve
  have : (labelGadget L η M K).reserve j = 0 := rfl
  have h2 : (labelGadget L η M K).signal σ j = 0 := rfl
  rw [this, h2, max_self]
  exact max_eq_right (ho_nonneg _ _ _ _)

theorem exists_other (hL : 2 ≤ Fintype.card L) (σ : L) : ∃ σ', σ' ≠ σ :=
  Fintype.exists_ne_of_one_lt_card (by omega) σ

theorem ho_none (hL : 2 ≤ Fintype.card L) (t : ℝ) (htK : 0 ≤ t * (η * K)) (σ : L) :
    (labelGadget L η M K).highestOther (fun _ => t) σ none = t * (η * K) := by
  obtain ⟨σ', hne⟩ := exists_other L hL σ
  apply le_antisymm
  · apply ho_le _ _ σ none htK
    intro i' _
    rw [bid_eq, val_none]
  · have := bid_le_ho (labelGadget L η M K) (fun _ => t) hne none
    rwa [bid_eq, val_none] at this

theorem ho_own (hL : 2 ≤ Fintype.card L) (t : ℝ) (ht : 0 ≤ t * η) (σ : L) :
    (labelGadget L η M K).highestOther (fun _ => t) σ (some σ) = t * η := by
  obtain ⟨σ', hne⟩ := exists_other L hL σ
  apply le_antisymm
  · apply ho_le _ _ σ (some σ) ht
    intro i' hi'
    rw [bid_eq, val_ne L η M K hi']
  · have := bid_le_ho (labelGadget L η M K) (fun _ => t) hne (some σ)
    rwa [bid_eq, val_ne L η M K hne] at this

theorem sum_opt (f : Option L → ℝ) : ∑ j, f j = f none + ∑ σ', f (some σ') :=
  Fintype.sum_option f

theorem row_val (σ : L) :
    ∑ j, xx L σ j * (labelGadget L η M K).val σ j =
      1 / (Fintype.card L : ℝ) * (η * K) + η * M := by
  rw [sum_opt]
  simp only [xx, val_none]
  congr 1
  rw [Finset.sum_eq_single σ]
  · simp [val_self]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem row_pay (hL : 2 ≤ Fintype.card L) (t : ℝ) (ht : 0 ≤ t) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (σ : L) :
    ∑ j, xx L σ j * (labelGadget L η M K).price (fun _ => t) σ j =
      1 / (Fintype.card L : ℝ) * (t * (η * K)) + t * η := by
  rw [sum_opt]
  simp only [xx, price_eq]
  rw [ho_none L η M K hL t (by positivity)]
  congr 1
  rw [Finset.sum_eq_single σ]
  · simp [ho_own L η M K hL t (by positivity)]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem avg_const (T : ℕ) (hT : 1 ≤ T) (c : ℝ) :
    (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
  rw [this]
  have hT' : (T : ℝ) ≠ 0 := by positivity
  field_simp

end LGS

open LGS in
theorem solution (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K β : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hβK : (Fintype.card L : ℝ) * β ≤ (M - 1) * η * K) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ),
      (labelGadget L η M K).IsSecondPriceSeq T β m x ∧
      (labelGadget L η M K).seqRevenue T m x =
        η * ((Fintype.card L : ℝ) * M + K) + (Fintype.card L : ℝ) * β := by
  set n : ℝ := (Fintype.card L : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hL
  have hn0 : n ≠ 0 := by linarith
  have hD : 0 < η * (n + K) := by positivity
  set t : ℝ := (n * M * η + K * η + n * β) / (η * (n + K)) with htdef
  have htD : t * (η * (n + K)) = n * M * η + K * η + n * β := by
    rw [htdef]; field_simp
  have ht1 : 1 ≤ t := by
    have h1 : 0 ≤ n * ((M - 1) * η) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hη.le)
    have h2 : 0 ≤ n * β := mul_nonneg (by linarith) hβ
    rw [htdef, le_div_iff₀ hD]; nlinarith
  have htM : t ≤ M := by
    rw [htdef, div_le_iff₀ hD]; nlinarith
  have ht0 : 0 ≤ t := by linarith
  have hval : ∀ σ, ∑ j, xx L σ j * (labelGadget L η M K).val σ j = 1 / n * (η * K) + η * M :=
    fun σ => by rw [hn]; exact row_val L η M K σ
  have hpay : ∀ σ, ∑ j, xx L σ j * (labelGadget L η M K).highestOther (fun _ => t) σ j =
      1 / n * (t * (η * K)) + t * η := fun σ => by
    have := row_pay L η M K hL t ht0 hη.le hK σ
    simp only [price_eq] at this
    rw [hn]; exact this
  have hcol_none : ∑ i : L, xx L i none = 1 := by
    simp only [xx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hcol_some : ∀ σ', ∑ i : L, xx L i (some σ') = 1 := fun σ' => by
    simp [xx]
  clear_value t n
  refine ⟨fun _ _ => t, fun _ => xx L, ⟨hT, fun t' _ => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩, ?_⟩
  all_goals try dsimp only
  · intro i; exact ⟨ht1, htM⟩
  · intro i j
    cases j with
    | none =>
      simp only [xx]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith)]; linarith
    | some σ' => simp only [xx]; split_ifs <;> norm_num
  · intro i j hx i'
    cases j with
    | none => rw [bid_eq, bid_eq, val_none, val_none]
    | some σ' =>
      simp only [xx] at hx
      split_ifs at hx with h
      · subst h
        rw [bid_eq, bid_eq, val_self]
        by_cases h' : i' = i
        · subst h'; rw [val_self]
        · rw [val_ne L η M K h']
          apply mul_le_mul_of_nonneg_left _ ht0
          nlinarith
      · norm_num at hx
  · intro j
    cases j with
    | none => exact hcol_none
    | some σ' => exact hcol_some σ'
  · rw [avg_const T hT, avg_const T hT, hval, hpay i]
    apply le_of_eq
    field_simp
    linear_combination htD
  · unfold Instance.seqRevenue
    rw [avg_const T hT, Finset.sum_congr rfl (fun σ _ => hpay σ), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hn]
    field_simp
    linear_combination htD
