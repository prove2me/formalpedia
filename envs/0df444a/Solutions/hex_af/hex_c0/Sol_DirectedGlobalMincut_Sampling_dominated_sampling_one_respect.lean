-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.dominated_sampling_one_respect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:54.935151+00:00
-- url     : https://prove2.me/submissions/193828cd-7d95-413a-ac00-96d05e8a7423

import Mathlib
import Theorems.hex_b8.hex_b2.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_kernel
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction
import Theorems.hex_53.hex_4f.Thm_DirectedGlobalMincut_Sampling_iterated_expected_crossings
import Theorems.hex_e0.hex_02.Thm_DirectedGlobalMincut_Sampling_iterated_one_respect_lower_bound

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : Dominates G r q) (t : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      (∀ S, ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
        ∑ e ∈ G.enteringArcs S, q e + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1)) ∧
      ∀ S, IsRootedCut r S →
        2 - ∑ e ∈ G.enteringArcs S, q e - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
          ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by
  obtain ⟨κ, hκT, hκE⟩ := marginal_contraction_kernel G r q hq
  have hq0 : ∀ e, 0 ≤ q e := hq.1
  obtain ⟨x, hx, -⟩ := hq.2
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, IsTree G r T₀ := by
    by_contra hne
    push Not at hne
    have hempty : {x : Fin m → ℝ | ∃ T, IsTree G r T ∧ x = incidence T} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨T, hT, -⟩; exact hne T hT
    have : x ∈ convexHull ℝ {x : Fin m → ℝ | ∃ T, IsTree G r T ∧ x = incidence T} := hx
    rw [hempty, convexHull_empty] at this
    exact this
  refine ⟨(fun μ => μ.bind κ)^[t] (PMF.pure T₀),
    (iterated_marginal_contraction G r q κ hκT hκE T₀ hT₀ t).1,
    fun S => (iterated_expected_crossings G r q hq0 κ hκT hκE T₀ hT₀ t S).2,
    fun S hS => iterated_one_respect_lower_bound G r q hq0 κ hκT hκE T₀ hT₀ t S hS⟩
