-- Prove2me | solution 1 for FoundationsML.MultiClass.enlarged_sample_block_norm_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:56:58.671533+00:00
-- url     : https://prove2.me/submissions/110ac10c-fa5c-487c-951d-10c7ef65332c

import Mathlib

open Finset

theorem solution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (x : Fin n → E) :
    (∀ (p : ℝ), 1 ≤ p → ∀ (y : E) (j : Fin c),
      (∑ j', ‖(Pi.single j y : Fin c → E) j'‖ ^ p) ^ (1 / p) = ‖y‖ ∧
      univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j' => ‖(Pi.single j y : Fin c → E) j'‖) = ‖y‖) ∧
    IsGreatest {s : ℝ | ∃ V : Fin n × Fin c → Fin n × Fin c,
        s = ∑ a, ∑ j', ‖(Pi.single (V a).2 (x (V a).1) : Fin c → E) j'‖ ^ 2}
      (n * c * (univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖x i‖)) ^ 2) := by
  have hsum : ∀ (q : ℝ), 0 < q → ∀ (y : E) (j : Fin c),
      ∑ j', ‖(Pi.single j y : Fin c → E) j'‖ ^ q = ‖y‖ ^ q := by
    intro q hq y j
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb, Real.zero_rpow hq.ne']
    · simp
  have hsum2 : ∀ (y : E) (j : Fin c),
      ∑ j', ‖(Pi.single j y : Fin c → E) j'‖ ^ 2 = ‖y‖ ^ 2 := by
    intro y j
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  refine ⟨fun p hp y j => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsum p (by linarith) y j, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
  · apply le_antisymm
    · apply sup'_le; intro j' _
      by_cases h : j' = j
      · subst h; simp
      · simp [Pi.single_apply, h]
    · refine le_trans (le_of_eq ?_) (le_sup' (fun j' => ‖(Pi.single j y : Fin c → E) j'‖) (mem_univ j))
      simp
  · obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty)
      (fun i => ‖x i‖)
    refine ⟨fun _ => (i0, ⟨0, hc⟩), ?_⟩
    simp only [hsum2, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, hi0]
    push_cast; ring
  · rintro s ⟨V, rfl⟩
    simp only [hsum2]
    have hM : ∀ a : Fin n × Fin c, ‖x (V a).1‖ ^ 2 ≤
        (univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖x i‖)) ^ 2 := by
      intro a
      exact pow_le_pow_left₀ (norm_nonneg _) (le_sup' (fun i => ‖x i‖) (mem_univ _)) 2
    calc ∑ a, ‖x (V a).1‖ ^ 2 ≤ ∑ _a : Fin n × Fin c,
          (univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖x i‖)) ^ 2 := sum_le_sum fun a _ => hM a
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
