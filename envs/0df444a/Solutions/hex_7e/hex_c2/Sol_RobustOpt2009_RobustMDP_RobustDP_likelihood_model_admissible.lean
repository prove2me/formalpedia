-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_model_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:04:42.169161+00:00
-- url     : https://prove2.me/submissions/ec6f58f2-fb67-4fd2-9edd-6858df709007

import Mathlib

lemma RDPLik.term_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * Real.log (x / y) := by
  rcases hx.lt_or_eq with hx | hx
  · have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have h2 : Real.log (x / y) = - Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : x * (y / x - 1) = y - x := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hx.le]
  · subst hx; simp; linarith

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ : ℝ) :
    let S : Set (Fin n → ℝ) := {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) ≤ ρ}
    (∀ p ∈ stdSimplex ℝ (Fin n), (∀ j, 0 < p j) → 0 ≤ ∑ j, q j * Real.log (q j / p j)) ∧
      (0 ≤ ρ → q ∈ S) ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n) := by
  intro S
  set L : (Fin n → ℝ) → ℝ := fun p => ∑ j, q j * Real.log (q j / p j) with hLdef
  -- lower bound on coordinates of points of S
  set ε : Fin n → ℝ := fun j => q j / Real.exp ((ρ + 1) / q j) with hε
  have hεpos : ∀ j, 0 < ε j := fun j => div_pos (hqpos j) (Real.exp_pos _)
  have hbound : ∀ p ∈ S, ∀ j, ε j ≤ p j := by
    rintro p ⟨hp, hpos, hL⟩ j
    have hnn : ∀ k, 0 ≤ q k * Real.log (q k / p k) + p k := fun k => by
      have := RDPLik.term_ge (q k) (p k) (hqpos k).le (hpos k); linarith [(hqpos k).le]
    have hsum : ∑ k, (q k * Real.log (q k / p k) + p k) ≤ ρ + 1 := by
      rw [Finset.sum_add_distrib, hp.2]; linarith
    have hj := le_trans (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)) hsum
    have ht : Real.log (q j / p j) ≤ (ρ + 1) / q j := by
      rw [le_div_iff₀ (hqpos j)]; nlinarith [hp.1 j]
    have he := (Real.log_le_iff_le_exp (div_pos (hqpos j) (hpos j))).mp ht
    simp only [hε]
    rw [div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (hpos j)] at he
    linarith
  refine ⟨?_, ?_, ?_, fun p hp => hp.1⟩
  · intro p hp hpos
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      RDPLik.term_ge (q j) (p j) (hqpos j).le (hpos j)
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at h
    exact h
  · intro hρ
    refine ⟨hq, hqpos, ?_⟩
    have : ∀ j, q j * Real.log (q j / q j) = 0 := fun j => by
      rw [div_self (hqpos j).ne', Real.log_one, mul_zero]
    simp only [this, Finset.sum_const_zero]; exact hρ
  · set T : Set (Fin n → ℝ) := stdSimplex ℝ (Fin n) ∩ {p | ∀ j, ε j ≤ p j} with hT
    have hTc : IsClosed T := by
      refine (isClosed_stdSimplex ℝ (Fin n)).inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have hcont : ContinuousOn L T := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact continuousOn_const.div (continuous_apply j).continuousOn
          fun p hp => (lt_of_lt_of_le (hεpos j) (hp.2 j)).ne'
      · intro p hp
        exact (div_pos (hqpos j) (lt_of_lt_of_le (hεpos j) (hp.2 j))).ne'
    have hSeq : S = T ∩ L ⁻¹' Set.Iic ρ := by
      ext p
      constructor
      · intro hp
        exact ⟨⟨hp.1, hbound p hp⟩, hp.2.2⟩
      · rintro ⟨⟨hp, hε'⟩, hL⟩
        exact ⟨hp, fun j => lt_of_lt_of_le (hεpos j) (hε' j), hL⟩
    rw [hSeq]
    exact hcont.preimage_isClosed_of_isClosed hTc isClosed_Iic
