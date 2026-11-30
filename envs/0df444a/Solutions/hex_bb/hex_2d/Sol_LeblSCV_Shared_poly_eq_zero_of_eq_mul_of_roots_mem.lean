-- Prove2me | solution 1 for LeblSCV.Shared.poly_eq_zero_of_eq_mul_of_roots_mem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:08:50.366851+00:00
-- url     : https://prove2.me/submissions/8dd2a698-fae6-4666-b3e5-bcf9f266b349

import Mathlib

open Polynomial Metric Filter Topology Set

namespace F5Aux

/-- coefficient of `w^j` in the difference quotient `(P(ζ) - P(w)) / (ζ - w)`. -/
noncomputable def Tcoef {k : ℕ} (c : Fin k → ℂ) (ζ : ℂ) (j : ℕ) : ℂ :=
  ζ ^ (k - 1 - j) + ∑ l : Fin k, if j < (l : ℕ) then c l * ζ ^ ((l : ℕ) - 1 - j) else 0

lemma pow_sub_pow_eq (ζ w : ℂ) (m : ℕ) :
    ζ ^ m - w ^ m = (ζ - w) * ∑ j ∈ Finset.range m, ζ ^ (m - 1 - j) * w ^ j := by
  have h := (Commute.all w ζ).geom_sum₂_mul m
  have : ∑ j ∈ Finset.range m, ζ ^ (m - 1 - j) * w ^ j =
      ∑ i ∈ Finset.range m, w ^ i * ζ ^ (m - 1 - i) := by
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  linear_combination h

lemma sum_range_ite_lt (g : ℕ → ℂ) {l k : ℕ} (hl : l ≤ k) :
    ∑ j ∈ Finset.range k, (if j < l then g j else 0) = ∑ j ∈ Finset.range l, g j := by
  rw [← Finset.sum_range_add_sum_Ico _ hl]
  have h1 : ∑ j ∈ Finset.range l, (if j < l then g j else 0) = ∑ j ∈ Finset.range l, g j :=
    Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)
  have h2 : ∑ j ∈ Finset.Ico l k, (if j < l then g j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => if_neg (by simp at hj; omega)
  rw [h1, h2, add_zero]

lemma wpoly_sub_eq {k : ℕ} (c : Fin k → ℂ) (ζ w : ℂ) :
    (ζ ^ k + ∑ l : Fin k, c l * ζ ^ (l : ℕ)) - (w ^ k + ∑ l : Fin k, c l * w ^ (l : ℕ)) =
      (ζ - w) * ∑ j : Fin k, Tcoef c ζ j * w ^ (j : ℕ) := by
  have e1 : (ζ ^ k + ∑ l : Fin k, c l * ζ ^ (l : ℕ)) - (w ^ k + ∑ l : Fin k, c l * w ^ (l : ℕ))
      = (ζ ^ k - w ^ k) + ∑ l : Fin k, c l * (ζ ^ (l : ℕ) - w ^ (l : ℕ)) := by
    rw [Finset.sum_congr rfl (fun l _ => mul_sub (c l) _ _), Finset.sum_sub_distrib]; ring
  rw [e1]
  simp only [pow_sub_pow_eq ζ w, Tcoef, add_mul, Finset.sum_add_distrib, mul_add]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ (k - 1 - j) * w ^ j)]
  · have hL : ∀ l : Fin k, c l * ((ζ - w) * ∑ j ∈ Finset.range l, ζ ^ ((l:ℕ) - 1 - j) * w ^ j)
        = ∑ j : Fin k, (ζ - w) *
          (if (j:ℕ) < l then c l * ζ ^ ((l:ℕ) - 1 - j) * w ^ (j:ℕ) else 0) := by
      intro l
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ - w) *
        (if j < (l:ℕ) then c l * ζ ^ ((l:ℕ) - 1 - j) * w ^ j else 0))]
      simp only [mul_ite, mul_zero]
      rw [sum_range_ite_lt _ l.isLt.le, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl (fun l _ => hL l), Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring

/-- equality at a point from equality on a punctured neighborhood, for continuous functions. -/
lemma eq_of_eventuallyEq_nhdsNE {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a)
    (hg : ContinuousAt g a) (h : f =ᶠ[𝓝[≠] a] g) : f a = g a :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

/-- A polynomial `R` with `deg R < deg P` which is a continuous multiple of a monic `P` on a disc
containing all roots of `P` vanishes. -/
lemma poly_eq_zero_of_eq_mul_of_roots_mem :
    ∀ (k : ℕ) (P R : ℂ[X]) (Q : ℂ → ℂ) (a : ℂ) (ρ : ℝ), P.Monic → P.natDegree = k →
      (∀ α, P.IsRoot α → α ∈ ball a ρ) → (R = 0 ∨ R.natDegree < k) → ContinuousOn Q (ball a ρ) →
      (∀ w ∈ ball a ρ, R.eval w = Q w * P.eval w) → R = 0 := by
  intro k
  induction k with
  | zero =>
    intro P R Q a ρ _ _ _ hRd _ _
    rcases hRd with h | h
    · exact h
    · exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro P R Q a ρ hPm hPd hroots hRd hQ heq
    rcases hRd with hR0 | hRd
    · exact hR0
    by_contra hRne
    have hPdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)
    obtain ⟨α, hα⟩ := Complex.exists_root hPdeg
    have hαb : α ∈ ball a ρ := hroots α hα
    set P1 := P /ₘ (X - C α) with hP1
    have hPfac : (X - C α) * P1 = P := (mul_divByMonic_eq_iff_isRoot).2 hα
    have hRα : R.IsRoot α := by
      rw [IsRoot.def, heq α hαb, hα.eq_zero, mul_zero]
    set R1 := R /ₘ (X - C α) with hR1
    have hRfac : (X - C α) * R1 = R := (mul_divByMonic_eq_iff_isRoot).2 hRα
    have hP1m : P1.Monic := (monic_X_sub_C α).of_mul_monic_left (hPfac ▸ hPm)
    have hP1d : P1.natDegree = k := by
      have := congrArg natDegree hPfac
      rw [(monic_X_sub_C α).natDegree_mul hP1m, natDegree_X_sub_C] at this
      omega
    have hR1ne : R1 ≠ 0 := fun h => hRne (by rw [← hRfac, h, mul_zero])
    have hR1d : R1.natDegree < k := by
      have := congrArg natDegree hRfac
      rw [natDegree_mul (X_sub_C_ne_zero α) hR1ne, natDegree_X_sub_C] at this
      omega
    have hroots1 : ∀ β, P1.IsRoot β → β ∈ ball a ρ := by
      intro β hβ
      apply hroots
      rw [← hPfac, IsRoot.def, eval_mul, hβ.eq_zero, mul_zero]
    have hcancel : ∀ v, v ≠ α → v ∈ ball a ρ → R1.eval v = Q v * P1.eval v := by
      intro v hv hvU
      have := heq v hvU
      rw [← hRfac, ← hPfac, eval_mul, eval_mul] at this
      have hne : eval v (X - C α) ≠ 0 := by simpa [sub_eq_zero] using hv
      have : eval v (X - C α) * eval v R1 = eval v (X - C α) * (Q v * eval v P1) := by
        rw [this]; ring
      exact mul_left_cancel₀ hne this
    refine hR1ne (ih P1 R1 Q a ρ hP1m hP1d hroots1 (Or.inr hR1d) hQ fun w hw => ?_)
    by_cases hwα : w = α
    · subst hwα
      have hU : ball a ρ ∈ 𝓝 w := isOpen_ball.mem_nhds hw
      apply eq_of_eventuallyEq_nhdsNE (f := fun w => R1.eval w) (g := fun w => Q w * P1.eval w)
      · exact R1.continuous.continuousAt
      · exact ((hQ.continuousAt hU).mul P1.continuous.continuousAt)
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with v hv hvU
        exact hcancel v hv hvU
    · exact hcancel w hwα hw

end F5Aux

open Polynomial in
theorem solution (P R : Polynomial ℂ) (Q : ℂ → ℂ) (a : ℂ) (ρ : ℝ)
    (hP : P.Monic) (hroots : ∀ α : ℂ, P.IsRoot α → α ∈ Metric.ball a ρ)
    (hR : R.degree < P.degree) (hQ : ContinuousOn Q (Metric.ball a ρ))
    (heq : ∀ w ∈ Metric.ball a ρ, R.eval w = Q w * P.eval w) : R = 0 := by
  refine F5Aux.poly_eq_zero_of_eq_mul_of_roots_mem P.natDegree P R Q a ρ hP rfl hroots ?_ hQ heq
  by_cases h : R = 0
  · exact Or.inl h
  · exact Or.inr (natDegree_lt_natDegree h hR)
