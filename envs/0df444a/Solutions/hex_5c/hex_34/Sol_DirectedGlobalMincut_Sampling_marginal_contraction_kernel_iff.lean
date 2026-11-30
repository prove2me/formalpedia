-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.marginal_contraction_kernel_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:55.067137+00:00
-- url     : https://prove2.me/submissions/690e31f9-3d94-4817-8720-a4ecbe1a05ba

import Mathlib
import Theorems.hex_21.hex_e0.Thm_DirectedGlobalMincut_Sampling_dominates_iff_cuts
import Theorems.hex_b8.hex_b2.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_kernel
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling

namespace MKI

variable {n m : ℕ}

theorem back (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hT : ∃ T, IsTree G r T)
    (hk : ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      (∀ T, IsTree G r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)) :
    Dominates G r q := by
  obtain ⟨T0, hT0⟩ := hT
  obtain ⟨κ, hκT, hκE⟩ := hk
  rw [dominates_iff_cuts]
  refine ⟨hq, fun S hS => ?_⟩
  set Q := ∑ e ∈ G.enteringArcs S, q e
  set C := ∑ e ∈ G.enteringArcs S, incidence T0 e
  have key : ∀ t : ℕ, 1 ≤ (1 - (2:ℝ)⁻¹ ^ t) * Q + (2:ℝ)⁻¹ ^ t * C := by
    intro t
    obtain ⟨h1, h2, -⟩ := iterated_marginal_contraction G r q κ hκT hκE T0 hT0 t
    generalize (fun μ => μ.bind κ)^[t] (PMF.pure T0) = μ at h1 h2
    have hsum : ∑ T, (μ T).toReal = 1 := by
      have h1' : ∑ T, μ T = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact PMF.tsum_coe μ
      rw [← ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top μ T), h1', ENNReal.toReal_one]
    calc (1:ℝ) = ∑ T, (μ T).toReal * 1 := by simp [hsum]
      _ ≤ ∑ T, (μ T).toReal * ∑ e ∈ G.enteringArcs S, incidence T e := by
          apply Finset.sum_le_sum; intro T _
          by_cases hTs : T ∈ μ.support
          · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
            exact (arborescence_polytope_valid G r (incidence T)
              (subset_convexHull ℝ _ ⟨T, h1 T hTs, rfl⟩)).2.2.2.2 S hS
          · rw [PMF.mem_support_iff, not_not] at hTs; simp [hTs]
      _ = ∑ e ∈ G.enteringArcs S, ∑ T, (μ T).toReal * incidence T e := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ e ∈ G.enteringArcs S, ((1 - (2:ℝ)⁻¹ ^ t) * q e + (2:ℝ)⁻¹ ^ t * incidence T0 e) :=
          Finset.sum_le_sum fun e _ => h2 e
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h0 : Filter.Tendsto (fun t : ℕ => (2:ℝ)⁻¹ ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Filter.Tendsto (fun t : ℕ => (1 - (2:ℝ)⁻¹ ^ t) * Q + (2:ℝ)⁻¹ ^ t * C)
      Filter.atTop (nhds ((1 - 0) * Q + 0 * C)) :=
    ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds).add (h0.mul tendsto_const_nhds)
  have := ge_of_tendsto' hlim key
  simpa using this

end MKI

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hT : ∃ T, IsTree G r T) :
    Dominates G r q ↔ ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      (∀ T, IsTree G r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2) :=
  ⟨fun h => marginal_contraction_kernel G r q h, MKI.back G r q hq hT⟩
