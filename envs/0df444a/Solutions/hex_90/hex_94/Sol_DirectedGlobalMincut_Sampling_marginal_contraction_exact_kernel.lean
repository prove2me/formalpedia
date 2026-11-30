-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.marginal_contraction_exact_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:22:25.570268+00:00
-- url     : https://prove2.me/submissions/e84f6282-ea71-4d20-aadd-04ab12950e60

import Mathlib
import Theorems.hex_9e.hex_83.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_exact

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace ECK

lemma finite_pmf {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (c : Fin k → ℝ) (U : Fin k → α)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1) :
    ∃ p : PMF α, (∀ a ∈ p.support, ∃ i, U i = a) ∧
      ∀ h : α → ℝ, ∑ a, (p a).toReal * h a = ∑ i, c i * h (U i) := by
  let w : α → ℝ := fun a => ∑ i ∈ Finset.univ.filter (fun i => U i = a), c i
  have hw0 : ∀ a, 0 ≤ w a := fun a => Finset.sum_nonneg (fun i _ => hc0 i)
  have hws : ∑ a, w a = 1 := by
    simp only [w]
    rw [Finset.sum_fiberwise Finset.univ U c]
    exact hc1
  have hsum : ∑ a, ENNReal.ofReal (w a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw0 a), hws, ENNReal.ofReal_one]
  refine ⟨PMF.ofFintype (fun a => ENNReal.ofReal (w a)) hsum, ?_, ?_⟩
  · intro a ha
    rw [PMF.mem_support_iff, PMF.ofFintype_apply] at ha
    have hpos : 0 < w a := by
      rcases (hw0 a).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [← h, ENNReal.ofReal_zero]) ha
    by_contra hne
    push Not at hne
    have : w a = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact absurd (Finset.mem_filter.mp hi).2 (hne i)
    linarith
  · intro h
    simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 _)]
    simp only [w, Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ U (fun i => c i * h (U i))]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

end ECK

open ECK in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      (∀ T, IsTree G r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e = (incidence T e + x e) / 2) := by
  have H : ∀ T, IsTree G r T → ∃ p : PMF (Finset (Fin m)),
      (∀ T' ∈ p.support, IsTree G r T') ∧
      ∀ e, ∑ T', (p T').toReal * incidence T' e = (incidence T e + x e) / 2 := by
    intro T hT
    obtain ⟨k, c, U, hc0, hc1, hU, hE⟩ := marginal_contraction_exact G r T hT x hx
    obtain ⟨p, hp, hpE⟩ := finite_pmf c U hc0 hc1
    refine ⟨p, ?_, ?_⟩
    · intro T' hT'
      obtain ⟨i, rfl⟩ := hp T' hT'
      exact hU i
    · intro e
      rw [hpE (fun T' => incidence T' e)]
      exact hE e
  have : Nonempty (PMF (Finset (Fin m))) := ⟨PMF.pure ∅⟩
  choose! κ hκT hκE using H
  exact ⟨κ, hκT, hκE⟩
