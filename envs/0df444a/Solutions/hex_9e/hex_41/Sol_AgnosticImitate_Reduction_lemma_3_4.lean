-- Prove2me | solution 1 for AgnosticImitate.Reduction.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:28:02.047481+00:00
-- url     : https://prove2.me/submissions/6e05c8a0-5f07-49fe-93a2-7e9a8fc294d4

import Mathlib
import Definitions.hex_ba.hex_60.Def_AgnosticImitate_Reduction_Losses

open AgnosticImitate.Reduction

theorem solution {A : Type*} (ℓ : ℝ → A → ℝ) (k : ℝ → A) (hk : IsBestResponse ℓ k)
    (T : ℕ) (w p : ℕ → ℝ) (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hp : ∀ t ∈ Finset.Icc 1 T, p t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ a₀ : A,
      (∀ a : A, ∑ t ∈ Finset.Icc 1 T, w t * expLoss ℓ (p t) a₀ ≤
        ∑ t ∈ Finset.Icc 1 T, w t * expLoss ℓ (p t) a) ∧
      (∑ t ∈ Finset.Icc 1 T, w t * expLoss ℓ (p t) (k (wavg w p (t - 1)))) -
          ∑ t ∈ Finset.Icc 1 T, w t * expLoss ℓ (p t) a₀ =
        ∑ t ∈ Finset.Icc 1 T, prefixW w t * divergence ℓ (wavg w p t) (k (wavg w p (t - 1))) := by
  have hmem : ∀ t, t ≤ T → ∀ s ∈ Finset.Icc 1 t, s ∈ Finset.Icc 1 T := fun t ht s hs =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans ht⟩
  have hWdef : ∀ t, prefixW w t = ∑ s ∈ Finset.Icc 1 t, w s := fun t => rfl
  have hW0 : ∀ t, t ≤ T → 0 ≤ prefixW w t := fun t ht =>
    Finset.sum_nonneg (fun s hs => hw s (hmem t ht s hs))
  have hS : ∀ t, t ≤ T → prefixW w t * wavg w p t = ∑ s ∈ Finset.Icc 1 t, w s * p s := by
    intro t ht
    by_cases h0 : prefixW w t = 0
    · have hz : ∀ s ∈ Finset.Icc 1 t, w s = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s hs => hw s (hmem t ht s hs))).mp h0
      rw [h0, zero_mul, Finset.sum_eq_zero (fun s hs => by rw [hz s hs, zero_mul])]
    · unfold wavg
      field_simp
  have hI : ∀ t, t ≤ T → ∀ a, ∑ s ∈ Finset.Icc 1 t, w s * expLoss ℓ (p s) a =
      prefixW w t * expLoss ℓ (wavg w p t) a := by
    intro t ht a
    have e1 : ∀ s ∈ Finset.Icc 1 t, w s * expLoss ℓ (p s) a =
        w s * ((ℓ 1 a + ℓ (-1) a) / 2) + (w s * p s) * ((ℓ 1 a - ℓ (-1) a) / 2) := by
      intro s _
      unfold expLoss
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← hS t ht, ← hWdef]
    unfold expLoss
    ring
  have hc : ∀ t, t ≤ T → wavg w p t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    by_cases h0 : prefixW w t = 0
    · unfold wavg
      rw [h0, div_zero]
      constructor <;> norm_num
    · have hpos : 0 < prefixW w t := lt_of_le_of_ne (hW0 t ht) (Ne.symm h0)
      have hu : ∑ s ∈ Finset.Icc 1 t, w s * p s ≤ ∑ s ∈ Finset.Icc 1 t, w s :=
        Finset.sum_le_sum (fun s hs => by
          have h1 := (hp s (hmem t ht s hs)).2
          have h2 := hw s (hmem t ht s hs)
          nlinarith)
      have hl : -∑ s ∈ Finset.Icc 1 t, w s ≤ ∑ s ∈ Finset.Icc 1 t, w s * p s := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun s hs => by
          have h1 := (hp s (hmem t ht s hs)).1
          have h2 := hw s (hmem t ht s hs)
          nlinarith)
      rw [← hWdef] at hu hl
      unfold wavg
      rw [Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
      constructor <;> linarith
  have hent : ∀ q ∈ Set.Icc (-1 : ℝ) 1, entropy ℓ q = expLoss ℓ q (k q) := by
    intro q hq
    haveI : Nonempty A := ⟨k 0⟩
    unfold entropy
    exact le_antisymm
      (ciInf_le ⟨expLoss ℓ q (k q), by rintro _ ⟨a, rfl⟩; exact hk q hq a⟩ (k q))
      (le_ciInf (fun a => hk q hq a))
  have hC : ∀ n, n ≤ T →
      ∑ t ∈ Finset.Icc 1 n, prefixW w t * divergence ℓ (wavg w p t) (k (wavg w p (t - 1))) =
        (∑ t ∈ Finset.Icc 1 n, w t * expLoss ℓ (p t) (k (wavg w p (t - 1)))) -
          ∑ t ∈ Finset.Icc 1 n, w t * expLoss ℓ (p t) (k (wavg w p n)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have e1 := Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)
        (fun t => prefixW w t * divergence ℓ (wavg w p t) (k (wavg w p (t - 1))))
      have e2 := Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)
        (fun t => w t * expLoss ℓ (p t) (k (wavg w p (t - 1))))
      have e3 := Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)
        (fun t => w t * expLoss ℓ (p t) (k (wavg w p n)))
      beta_reduce at e1 e2 e3
      rw [Nat.add_sub_cancel] at e1 e2
      have hd : prefixW w (n + 1) * divergence ℓ (wavg w p (n + 1)) (k (wavg w p n)) =
          (∑ t ∈ Finset.Icc 1 (n + 1), w t * expLoss ℓ (p t) (k (wavg w p n))) -
            ∑ t ∈ Finset.Icc 1 (n + 1), w t * expLoss ℓ (p t) (k (wavg w p (n + 1))) := by
        unfold divergence
        rw [hent _ (hc (n + 1) hn), mul_sub, ← hI (n + 1) hn, ← hI (n + 1) hn]
      rw [e1, e2, ih', hd, e3]
      ring
  refine ⟨k (wavg w p T), ?_, ?_⟩
  · intro a
    rw [hI T le_rfl, hI T le_rfl]
    exact mul_le_mul_of_nonneg_left (hk _ (hc T le_rfl) a) (hW0 T le_rfl)
  · rw [hC T le_rfl]
