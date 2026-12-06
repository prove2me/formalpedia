-- Prove2me | solution 1 for SponsoredAssort.g3_singleton
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:23:38.037271+00:00
-- url     : https://prove2.me/submissions/bff795ee-d39e-46bf-98d6-f36aee34e6c8

import Mathlib
import Definitions.hex_03.hex_cd.Def_SponsoredAssort_firstBest
import Definitions.hex_65.hex_58.Def_SponsoredAssort_pointEps

open scoped NNReal

open SponsoredAssort in
theorem solution {n : ℕ} [NeZero n] (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → ε < ε₀ →
      welfare r Finset.univ (pointEps r ε) = firstBest r (pointEps r ε) ∧
      ∀ i : Fin n,
        (1 / (n : ℝ) - η) * firstBest r (pointEps r ε) ≤ welfare r {i} (pointEps r ε) ∧
        welfare r {i} (pointEps r ε) ≤ (1 / (n : ℝ) + η) * firstBest r (pointEps r ε) := by
  intro η hη
  set c := r 0 with hc_def
  have hc : 0 < c := hr 0
  set A : ℝ := ∑ k, c / r k with hA_def
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => (div_pos hc (hr k)).le
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set δ : ℝ := min (1 / (n : ℝ)) ((n : ℝ) * η) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨Real.toNNReal (δ / (A + 1)), by simp; positivity, ?_⟩
  intro ε hε hεlt
  have hε' : (0 : ℝ) < ε := hε
  have hεlt' : (ε : ℝ) < δ / (A + 1) := by
    have := (Real.lt_toNNReal_iff_coe_lt).1 hεlt
    exact this
  have hAε : A * ε ≤ δ := by
    have h1 : (ε : ℝ) * (A + 1) < δ := (lt_div_iff₀ (by linarith)).1 hεlt'
    nlinarith
  have hAε1 : A * ε ≤ 1 / n := hAε.trans (min_le_left _ _)
  have hAε2 : A * ε ≤ n * η := hAε.trans (min_le_right _ _)
  have hv : ∀ k, ((pointEps r ε k : ℝ≥0) : ℝ) = c / r k * ε := by
    intro k
    simp only [pointEps]
    rw [Real.coe_toNNReal _ (by have := (div_pos hc (hr k)); positivity)]
  have hW : ∀ S : Finset (Fin n), welfare r S (pointEps r ε) =
      S.card * (c * ε) / (1 + (∑ k ∈ S, c / r k) * ε) := by
    intro S
    unfold welfare choiceProb
    rw [Finset.sum_congr rfl (g := fun _ => c * ε / (1 + (∑ k ∈ S, c / r k) * ε))]
    · rw [Finset.sum_const, nsmul_eq_mul]; ring
    · intro i hi
      rw [if_pos hi]
      simp_rw [hv]
      rw [← Finset.sum_mul]
      have := hr i
      field_simp
  have haS : ∀ S : Finset (Fin n), 0 ≤ ∑ k ∈ S, c / r k :=
    fun S => Finset.sum_nonneg fun k _ => (div_pos hc (hr k)).le
  have hcε : 0 < c * ε := mul_pos hc hε'
  have hFB : firstBest r (pointEps r ε) = welfare r Finset.univ (pointEps r ε) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro S _
      rw [hW, hW, Finset.card_univ, Fintype.card_fin, ← hA_def]
      by_cases hS : S = Finset.univ
      · subst hS; rw [Finset.card_univ, Fintype.card_fin]
      have hs : S.card + 1 ≤ n := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS)
        simp at this; omega
      have hs' : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast hs
      have hs0 : (0 : ℝ) ≤ S.card := by positivity
      have hx : (n : ℝ) * (A * ε) ≤ 1 := by
        rw [le_div_iff₀ hn] at hAε1; linarith
      have hAε0 : 0 ≤ A * ε := by positivity
      have haSε : 0 ≤ (∑ k ∈ S, c / r k) * ε := by have := haS S; positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have key : (S.card : ℝ) * (1 + A * ε) ≤ n * (1 + (∑ k ∈ S, c / r k) * ε) := by
        nlinarith
      nlinarith
    · exact Finset.le_sup' (fun S => welfare r S (pointEps r ε)) (Finset.mem_univ _)
  refine ⟨hFB.symm, fun i => ?_⟩
  rw [hFB, hW, hW, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
    Finset.sum_singleton, ← hA_def]
  have hai : c / r i ≤ A := by
    rw [hA_def]
    exact Finset.single_le_sum (f := fun k => c / r k)
      (fun k _ => (div_pos hc (hr k)).le) (Finset.mem_univ i)
  have hai0 : 0 ≤ c / r i := (div_pos hc (hr i)).le
  have hAε0 : 0 ≤ A * ε := by positivity
  have hD1 : 0 < 1 + c / r i * ε := by positivity
  have hD2 : 0 < 1 + A * ε := by positivity
  push_cast
  constructor
  · have h1 : (1 / (n : ℝ) - η) * (n * (c * ε) / (1 + A * ε)) ≤ c * ε / (1 + A * ε) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hD2.le
      have : (1 / (n : ℝ) - η) * n = 1 - n * η := by field_simp
      nlinarith
    refine h1.trans ?_
    rw [one_mul]
    apply div_le_div_of_nonneg_left hcε.le hD1
    nlinarith
  · have : (1 / (n : ℝ) + η) * (n * (c * ε) / (1 + A * ε)) =
        (1 + n * η) * (c * ε) / (1 + A * ε) := by field_simp
    rw [this, one_mul, le_div_iff₀ hD2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD1]
    have h3 : 1 + A * ε ≤ (1 + n * η) * (1 + c / r i * ε) := by
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ n * η) (mul_nonneg hai0 hε'.le)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hcε.le]
