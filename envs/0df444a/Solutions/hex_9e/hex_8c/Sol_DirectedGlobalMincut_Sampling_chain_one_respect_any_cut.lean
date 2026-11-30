-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.chain_one_respect_any_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:50:59.602847+00:00
-- url     : https://prove2.me/submissions/841e0926-d617-4b33-b27f-28183d3b6bd4

import Mathlib
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction
import Theorems.hex_ad.hex_a5.Thm_DirectedGlobalMincut_Sampling_one_respect_of_expected_crossings

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n))
    (hS : IsRootedCut r S) :
    2 - (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e -
        (2 : ℝ)⁻¹ ^ t * ((T₀ ∩ G.enteringArcs S).card : ℝ) ≤
      ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0) := by
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  obtain ⟨hsupp, hmarg, -⟩ := iterated_marginal_contraction G r q κ hκT hκE T₀ hT₀ t
  have h := one_respect_of_expected_crossings G r μ hsupp S hS
  have hcard : ∀ T : Finset (Fin m), ((T ∩ G.enteringArcs S).card : ℝ) =
      ∑ e ∈ G.enteringArcs S, incidence T e := by
    intro T; unfold incidence
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have hE : ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
      (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e +
        (2 : ℝ)⁻¹ ^ t * ((T₀ ∩ G.enteringArcs S).card : ℝ) := by
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun e _ => hmarg e)
  linarith
