-- Prove2me | solution 1 for FoundationsML.MultiClass.output_code_reduced_qp_threshold_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:28:28.912274+00:00
-- url     : https://prove2.me/submissions/b00b1957-5991-43aa-9966-e2a9e504a721

import Mathlib

open Finset

theorem solution {k : ℕ} (hk : 0 < k) (D : Fin k → ℝ) :
    let F : ℝ → ℝ := fun θ => ∑ r, min θ (D r)
    -- Lemma 3: `F` is piecewise linear, slope = number of bounds `D r ≥ θ`
    (∀ θ, F θ = ∑ r ∈ univ.filter (fun r => D r < θ), D r +
        θ * ((univ.filter fun r => θ ≤ D r).card : ℝ)) ∧
    -- Corollary 4: a unique `θ₀ ≤ max_r D r` solves `F θ₀ = ∑ D - 1`
    (∃! θ₀ : ℝ, (∃ r, θ₀ ≤ D r) ∧ F θ₀ = ∑ r, D r - 1) ∧
    -- Theorem 5: for that `θ₀`, `ν^{θ₀} = min θ₀ D` is the unique minimum-norm feasible point
    (∀ θ₀ : ℝ, F θ₀ = ∑ r, D r - 1 →
      (∀ r, min θ₀ (D r) ≤ D r) ∧ ∑ r, min θ₀ (D r) = ∑ r, D r - 1 ∧
      ∀ ν : Fin k → ℝ, (∀ r, ν r ≤ D r) → ∑ r, ν r = ∑ r, D r - 1 →
        ν ≠ (fun r => min θ₀ (D r)) → ∑ r, min θ₀ (D r) ^ 2 < ∑ r, ν r ^ 2) := by
  intro F
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  refine ⟨fun θ => ?_, ?_, fun θ₀ hθ₀ => ?_⟩
  · simp only [F]
    rw [← sum_filter_add_sum_filter_not univ (fun r => D r < θ)]
    congr 1
    · exact sum_congr rfl fun r hr => min_eq_right (le_of_lt (mem_filter.1 hr).2)
    · rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
      have e : univ.filter (fun r => ¬ D r < θ) = univ.filter (fun r => θ ≤ D r) := by
        ext r; simp
      rw [e]
      refine sum_congr rfl fun r hr => ?_
      rw [min_eq_left (mem_filter.1 hr).2]; simp
  · -- existence by the intermediate value theorem, uniqueness by strict monotonicity
    set b := univ.sup' hne D
    set m := univ.inf' hne D
    set a := min m ((∑ r, D r - 1) / k)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hFb : F b = ∑ r, D r := sum_congr rfl fun r _ => min_eq_right (le_sup' D (mem_univ r))
    have hFa : F a ≤ ∑ r, D r - 1 := by
      have hma : ∀ r, a ≤ D r := fun r => (min_le_left _ _).trans (inf'_le D (mem_univ r))
      have : F a = k * a := by
        show ∑ r, min a (D r) = k * a
        rw [sum_congr rfl fun r _ => min_eq_left (hma r), sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [this]
      have := min_le_right m ((∑ r, D r - 1) / k)
      calc (k : ℝ) * a ≤ k * ((∑ r, D r - 1) / k) := by gcongr
        _ = _ := by field_simp
    have hab : a ≤ b := (min_le_left _ _).trans ((inf'_le D (mem_univ ⟨0, hk⟩)).trans
      (le_sup' D (mem_univ _)))
    have hcont : Continuous F := continuous_finsetSum _ fun r _ => continuous_id.min continuous_const
    obtain ⟨θ₀, hθmem, hθ⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hFa, by rw [hFb]; linarith⟩
    obtain ⟨r0, -, hr0⟩ := exists_mem_eq_sup' hne D
    refine ⟨θ₀, ⟨⟨r0, hr0 ▸ hθmem.2⟩, hθ⟩, fun θ ⟨⟨r, hr⟩, hFθ⟩ => ?_⟩
    -- strict monotonicity on `θ ≤ D r` for some `r`
    have smono : ∀ s t : ℝ, s < t → (∃ r, t ≤ D r) → F s < F t := by
      intro s t hst ⟨r, hr⟩
      simp only [F]
      apply sum_lt_sum (fun j _ => min_le_min_right _ hst.le) ⟨r, mem_univ _, ?_⟩
      rw [min_eq_left hr, min_eq_left (hst.le.trans hr)]; exact hst
    rcases lt_trichotomy θ θ₀ with h | h | h
    · exact absurd (smono θ θ₀ h ⟨r0, hr0 ▸ hθmem.2⟩) (by rw [hθ, hFθ]; exact lt_irrefl _)
    · exact h
    · exact absurd (smono θ₀ θ h ⟨r, hr⟩) (by rw [hθ, hFθ]; exact lt_irrefl _)
  · refine ⟨fun r => min_le_right _ _, hθ₀, fun ν hνD hνs hνne => ?_⟩
    set ν0 : Fin k → ℝ := fun r => min θ₀ (D r) with hν0
    -- the key inequality `(ν0 r - θ₀) (ν r - ν0 r) ≥ 0`
    have hkey : ∀ r, 0 ≤ (ν0 r - θ₀) * (ν r - ν0 r) := by
      intro r
      simp only [hν0]
      rcases le_total θ₀ (D r) with h | h
      · rw [min_eq_left h]; simp
      · rw [min_eq_right h]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hνD r])
    have hsum0 : ∑ r, (ν r - ν0 r) = 0 := by
      rw [sum_sub_distrib, hνs]; exact (sub_eq_zero.2 hθ₀.symm)
    have hcross : 0 ≤ ∑ r, ν0 r * (ν r - ν0 r) := by
      have h1 : ∑ r, ν0 r * (ν r - ν0 r) = ∑ r, (ν0 r - θ₀) * (ν r - ν0 r) + θ₀ * ∑ r, (ν r - ν0 r) := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
      rw [h1, hsum0, mul_zero, add_zero]
      exact sum_nonneg fun r _ => hkey r
    obtain ⟨r1, hr1⟩ : ∃ r, ν r ≠ ν0 r := by
      by_contra hc; push Not at hc; exact hνne (funext hc)
    have hpos : 0 < ∑ r, (ν r - ν0 r) ^ 2 :=
      sum_pos' (fun r _ => sq_nonneg _) ⟨r1, mem_univ _, by
        have : ν r1 - ν0 r1 ≠ 0 := sub_ne_zero.2 hr1
        positivity⟩
    have hexp : ∑ r, ν r ^ 2 = ∑ r, ν0 r ^ 2 + ∑ r, (ν r - ν0 r) ^ 2 + 2 * ∑ r, ν0 r * (ν r - ν0 r) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    show ∑ r, ν0 r ^ 2 < ∑ r, ν r ^ 2
    linarith
