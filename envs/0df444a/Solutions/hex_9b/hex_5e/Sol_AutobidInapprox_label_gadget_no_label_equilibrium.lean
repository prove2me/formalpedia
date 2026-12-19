-- Prove2me | solution 1 for AutobidInapprox.label_gadget_no_label_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:53:51.59551+00:00
-- url     : https://prove2.me/submissions/88f49769-f29e-4d76-beb0-7a318cfe1a16

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

namespace LGN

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

end LGN

open LGN in
theorem solution (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∃ x : L → Option L → ℝ,
      (labelGadget L η M K).IsEquilibrium
        (fun _ => ((Fintype.card L : ℝ) * M + K) / ((Fintype.card L : ℝ) + K)) x ∧
      (labelGadget L η M K).welfare x = η * ((Fintype.card L : ℝ) * M + K) ∧
      (labelGadget L η M K).revenue
        (fun _ => ((Fintype.card L : ℝ) * M + K) / ((Fintype.card L : ℝ) + K)) x =
        η * ((Fintype.card L : ℝ) * M + K) := by
  set n : ℝ := (Fintype.card L : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hL
  have hnK : 0 < n + K := by linarith
  set t : ℝ := (n * M + K) / (n + K) with htdef
  have ht1 : 1 ≤ t := by rw [htdef, le_div_iff₀ hnK]; nlinarith
  have htM : t ≤ M := by rw [htdef, div_le_iff₀ hnK]; nlinarith
  have ht0 : 0 ≤ t := by linarith
  have htnk : t * (n + K) = n * M + K := by rw [htdef]; field_simp
  clear_value t n
  have hn0 : n ≠ 0 := by linarith
  have hkey : 1 / n * (t * (η * K)) + t * η = 1 / n * (η * K) + η * M := by
    field_simp
    linear_combination htnk
  have hval : ∀ σ, ∑ j, xx L σ j * (labelGadget L η M K).val σ j = 1 / n * (η * K) + η * M :=
    fun σ => by rw [hn]; exact row_val L η M K σ
  have hpay : ∀ σ, ∑ j, xx L σ j * (labelGadget L η M K).price (fun _ => t) σ j =
      1 / n * (η * K) + η * M := fun σ => by
    rw [row_pay L η M K hL t ht0 hη.le hK σ, ← hn, hkey]
  have hcol_none : ∑ i : L, xx L i none = 1 := by
    simp only [xx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]; field_simp
  have hcol_some : ∀ σ', ∑ i : L, xx L i (some σ') = 1 := fun σ' => by
    simp [xx]
  have hsumrow : ∑ i : L, (1 / n * (η * K) + η * M) = η * (n * M + K) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
    field_simp; ring
  refine ⟨xx L, ⟨fun _ => ⟨ht1, htM⟩, ?_, ?_, ?_, fun σ => le_of_eq ((hpay σ).trans (hval σ).symm),
    fun σ _ => (hval σ).trans (hpay σ).symm⟩, ?_, ?_⟩
  · intro i j
    cases j with
    | none =>
      simp only [xx]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith)]; linarith
    | some σ' => simp only [xx]; split_ifs <;> norm_num
  · intro i j hx
    refine ⟨?_, ?_⟩
    · intro i'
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
    · unfold Instance.effReserve
      have : (labelGadget L η M K).reserve j = 0 := rfl
      have h2 : (labelGadget L η M K).signal i j = 0 := rfl
      rw [this, h2, max_self, bid_eq]
      apply mul_nonneg ht0
      cases j with
      | none => rw [val_none]; positivity
      | some σ' =>
        by_cases h : i = σ'
        · subst h; rw [val_self]; positivity
        · rw [val_ne L η M K h]; positivity
  · intro j
    cases j with
    | none => exact ⟨le_of_eq hcol_none, fun h => absurd h (by rw [hcol_none]; simp)⟩
    | some σ' => exact ⟨le_of_eq (hcol_some σ'), fun h => absurd h (by rw [hcol_some]; simp)⟩
  · unfold Instance.welfare
    rw [Finset.sum_congr rfl (fun σ _ => hval σ), hsumrow]
  · unfold Instance.revenue
    rw [Finset.sum_congr rfl (fun σ _ => hpay σ), hsumrow]
