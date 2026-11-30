-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.tree_sampling_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:58.473752+00:00
-- url     : https://prove2.me/submissions/388d029f-1307-48ed-919d-73dfe2c762b3

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
import Theorems.hex_bb.hex_17.Thm_DirectedGlobalMincut_Sampling_lemma_2_2_existence
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace TS

variable {n m : ℕ}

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
    push_neg at hne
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

theorem tree_sampling_existence_aux (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : Dominates G r q) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, q e < 4 / 3 →
        1 / 2 < ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by
  have H : ∀ T, IsTree G r T → ∃ p : PMF (Finset (Fin m)),
      (∀ T' ∈ p.support, IsTree G r T') ∧
      ∀ e, ∑ T', (p T').toReal * incidence T' e ≤ (incidence T e + q e) / 2 := by
    intro T hT
    obtain ⟨k, c, U, hc0, hc1, hU, hE⟩ := lemma_2_2_existence G r T hT q hq
    obtain ⟨p, hp, hpE⟩ := finite_pmf c U hc0 hc1
    refine ⟨p, ?_, ?_⟩
    · intro T' hT'
      obtain ⟨i, rfl⟩ := hp T' hT'
      exact hU i
    · intro e
      rw [hpE (fun T' => incidence T' e)]
      exact hE e
  haveI : Nonempty (PMF (Finset (Fin m))) := ⟨PMF.pure ∅⟩
  choose! κ hκT hκE using H
  obtain ⟨_, x, hx, _⟩ := hq
  obtain ⟨y, T₀, hT₀, _⟩ := convexHull_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨h1, _, h3⟩ := iterated_marginal_contraction G r q κ hκT hκE T₀ hT₀ t
  exact ⟨_, h1, fun S hS hqS => h3 S hS hqS ht⟩

end TS

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : Dominates G r q) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, q e < 4 / 3 →
        1 / 2 < ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) :=
  TS.tree_sampling_existence_aux G r q hq t ht
