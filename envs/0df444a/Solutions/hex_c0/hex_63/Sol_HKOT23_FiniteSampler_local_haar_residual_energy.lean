-- Prove2me | solution 1 for HKOT23.FiniteSampler.local_haar_residual_energy
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:46:00.492642+00:00
-- url     : https://prove2.me/submissions/d690ff54-1bcc-4b96-93f1-1506bbf780b7

import Mathlib
import Theorems.hex_13.hex_24.Thm_HKOT23_FiniteSampler_gate_energy_bounds_haar_displacement

set_option autoImplicit false
set_option linter.all false

open MeasureTheory ContinuousLinearMap

theorem solution {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (Q : E →L[ℂ] E) (hQ : Q*Q=Q)
    (u : G → E →ₗᵢ[ℂ] E) (gates : Finset (E →ₗᵢ[ℂ] E)) (L : ℕ)
    (hint : ∀ x, Integrable (fun g => u g x) μ)
    (hMean : ∀ x, ∫ g, u g x ∂μ = Q x)
    (hFix : ∀ V ∈ gates, ∀ x, V (Q x) = Q x)
    (hApprox : ∀ g, ∃ word : List (E →ₗᵢ[ℂ] E),
      word.length ≤ L ∧ (∀ V ∈ word, V ∈ gates) ∧
        ∀ x, ‖u g x - word.foldr (fun V y => V y) x‖ ≤ (1/2:ℝ)*‖x‖) :
    ∀ x, ‖x-Q x‖^2 ≤ 4*(L:ℝ)^2*∑ V ∈ gates, ‖V x-x‖^2 := by
  intro x
  let y := x-Q x
  have H : Q y = 0 := by
    have H' : Q (Q x) = Q x := DFunLike.congr_fun hQ x
    simp [y,map_sub,H']
  have hZero : (∫ g, u g y ∂μ) = 0 := (hMean y).trans H
  have hWords (g : G) : ∃ word : List (E →ₗᵢ[ℂ] E),
      word.length ≤ L ∧ (∀ V ∈ word, V ∈ gates) ∧
      ‖u g y - word.foldr (fun V z => V z) y‖ ≤ (1/2:ℝ)*‖y‖ := by
    obtain ⟨word,hw,hMem,hApprox⟩ := hApprox g
    exact ⟨word,hw,hMem,hApprox y⟩
  have hEnergy := HKOT23.FiniteSampler.gate_energy_bounds_haar_displacement μ gates y u L (1/2)
    (by norm_num) (by norm_num) (hint y) hZero hWords
  have hSum :
      (∑ V ∈ gates, ‖V y-y‖^2) = ∑ V ∈ gates, ‖V x-x‖^2 := by
    refine Finset.sum_congr rfl ?_
    intro V hV
    have H : V y-y = V x-x := by
      change V (x-Q x)-(x-Q x)=_
      rw [map_sub,hFix V hV]
      abel
    rw [H]
  rw [hSum] at hEnergy
  norm_num at hEnergy
  change ‖y‖^2 ≤ _
  linear_combination 4*hEnergy
