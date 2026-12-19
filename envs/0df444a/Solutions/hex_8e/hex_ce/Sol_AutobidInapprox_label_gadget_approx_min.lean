-- Prove2me | solution 1 for AutobidInapprox.label_gadget_approx_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:39:09.576526+00:00
-- url     : https://prove2.me/submissions/9a53a59e-92ce-44be-bcdb-43e7d0435ed3

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem lgm_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  unfold Instance.highestOther
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', by simpa using h, le_rfl⟩)

theorem lgm_exists_ne {L : Type} [Fintype L] (hL : 2 ≤ Fintype.card L) (σ : L) :
    ∃ σ', σ' ≠ σ := by
  by_contra hc
  push Not at hc
  have : Fintype.card L ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (hc a).trans (hc b).symm)
  omega

end AutobidInapprox

open AutobidInapprox in
theorem solution {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ : β < 1) (hL : 2 ≤ Fintype.card L) (m : L → ℝ)
    (x : L → Option L → ℝ) (h : (labelGadget L η M K).IsApproxEquilibrium β m x) (σ₀ : L)
    (hmin : ∀ σ, m σ₀ ≤ m σ) :
    (1 - β) * (Fintype.card L + K) * m σ₀ ≤ M * Fintype.card L + K := by
  set G := labelGadget L η M K with hG
  obtain ⟨hmb, hx, _, hsum, hros, _⟩ := h
  have hm0 : 0 ≤ m σ₀ := le_trans zero_le_one (hmb σ₀).1
  set c : Option L → ℝ := fun j => j.elim K (fun _ => 1) with hc
  -- total value bound
  have hV : ∑ σ, ∑ j, x σ j * G.val σ j ≤ Fintype.card L * (η * M) + η * K := by
    rw [Finset.sum_comm, Fintype.sum_option]
    have hnone : ∑ σ, x σ none * G.val σ none = η * K := by
      simp only [hG, labelGadget, Option.elim_none]
      rw [← Finset.sum_mul, hsum none, one_mul]
    have hsome : ∀ σ', ∑ σ, x σ (some σ') * G.val σ (some σ') ≤ η * M := by
      intro σ'
      calc ∑ σ, x σ (some σ') * G.val σ (some σ') ≤ ∑ σ, x σ (some σ') * (η * M) := by
            apply Finset.sum_le_sum; intro σ _
            apply mul_le_mul_of_nonneg_left _ (hx σ _).1
            simp only [hG, labelGadget, Option.elim_some]
            apply mul_le_mul_of_nonneg_left _ hη.le
            split_ifs <;> linarith
        _ = η * M := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [hnone]
    have := Finset.sum_le_sum (fun σ' (_ : σ' ∈ Finset.univ) => hsome σ')
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  -- pointwise price lower bound
  have hho : ∀ σ j, η * m σ₀ * c j ≤ G.highestOther m σ j := by
    intro σ j
    obtain ⟨σ', hσ'⟩ := lgm_exists_ne hL σ
    have hb := lgm_bid_le_ho G m hσ' j
    have hmσ' := hmin σ'
    refine le_trans ?_ hb
    cases j with
    | none =>
      simp only [hc, Option.elim_none, Instance.bid, hG, labelGadget]
      have := mul_le_mul_of_nonneg_left hmσ' (mul_pos hη hK).le
      nlinarith
    | some τ =>
      simp only [hc, Option.elim_some, Instance.bid, hG, labelGadget]
      have hv : (1:ℝ) ≤ if σ' = τ then M else 1 := by split_ifs <;> linarith
      have h1 : m σ₀ ≤ m σ' * (if σ' = τ then M else 1) := by
        have := mul_le_mul hmσ' hv zero_le_one (le_trans hm0 hmσ')
        linarith
      have := mul_le_mul_of_nonneg_left h1 hη.le
      nlinarith
  -- total payment bound
  have hP : η * m σ₀ * (Fintype.card L + K) ≤ ∑ σ, ∑ j, x σ j * G.highestOther m σ j := by
    calc η * m σ₀ * (Fintype.card L + K)
        = ∑ j, (∑ σ, x σ j) * (η * m σ₀ * c j) := by
          rw [Fintype.sum_option]
          simp only [hsum, one_mul, hc, Option.elim_none, Option.elim_some, mul_one,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = ∑ σ, ∑ j, x σ j * (η * m σ₀ * c j) := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ ≤ ∑ σ, ∑ j, x σ j * G.highestOther m σ j := by
          apply Finset.sum_le_sum; intro σ _
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (hho σ j) (hx σ j).1
  have hR : (1 - β) * ∑ σ, ∑ j, x σ j * G.highestOther m σ j ≤ ∑ σ, ∑ j, x σ j * G.val σ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => hros σ
  have h1β : 0 ≤ 1 - β := by linarith
  have key : η * ((1 - β) * (Fintype.card L + K) * m σ₀) ≤ η * (M * Fintype.card L + K) := by
    have := mul_le_mul_of_nonneg_left hP h1β
    nlinarith
  exact le_of_mul_le_mul_left key hη
