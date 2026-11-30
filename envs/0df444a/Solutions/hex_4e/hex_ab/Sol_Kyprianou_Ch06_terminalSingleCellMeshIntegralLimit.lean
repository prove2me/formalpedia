-- Prove2me | solution 1 for Kyprianou.Ch06.terminalSingleCellMeshIntegralLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:23:56.928427+00:00
-- url     : https://prove2.me/submissions/6d38cb03-34a0-4e35-94cb-9f30f0397cac

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A mesh with one live reward per path admits termwise integration and dominated convergence. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℝ → ℕ → Ω → ℝ)
    (R : NNReal → Ω → ℝ) (f : Ω → ℝ) (m : ℝ)
    (hA : ∀ h : ℝ, 0 < h → ∀ n : ℕ, AEStronglyMeasurable (A h n) P)
    (hcell : ∀ h : ℝ, 0 < h → ∀ᵐ w ∂P, ∃ n : ℕ,
      0 ≤ A h n w ∧ A h n w ≤ 1 ∧ ∀ k ≠ n, A h k w = 0)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun h : ℝ => ∑' n : ℕ, A h n w)
      (nhdsWithin 0 (Ioi 0)) (nhds (f w)))
    (hR : ∀ t : NNReal, AEStronglyMeasurable (R t) P)
    (hRb : ∀ t : NNReal, ∀ᵐ w ∂P, ‖R t w‖ ≤ 1)
    (hRlim : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => R t w) atTop (nhds (f w)))
    (hChrono : Tendsto (fun t : NNReal => ∫ w, R t w ∂P) atTop (nhds m)) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, ∫ w, A h n w ∂P)
      (nhdsWithin 0 (Ioi 0)) (nhds m) := by
  have heq (h : ℝ) (hh : 0 < h) :
      (∫ w, ∑' n : ℕ, A h n w ∂P) = ∑' n : ℕ, ∫ w, A h n w ∂P := by
    apply integral_tsum (hA h hh)
    rw [← lintegral_tsum (fun n => (hA h hh n).enorm)]
    have hle : (∫⁻ w, ∑' n : ℕ, ‖A h n w‖ₑ ∂P) ≤ ∫⁻ _ : Ω, (1:ENNReal) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hcell h hh] with w hw
      obtain ⟨n,hn,hn',hzero⟩ := hw
      rw [tsum_eq_single n]
      · simpa [Real.enorm_eq_ofReal_abs,abs_of_nonneg hn] using
          (ENNReal.ofReal_le_ofReal hn')
      · intro k hk
        rw [hzero k hk]
        simp
    have hfin : (∫⁻ _ : Ω, (1:ENNReal) ∂P) < ⊤ := by simp
    exact (hle.trans_lt hfin).ne
  have hm : (∫ w, f w ∂P) = m := by
    apply tendsto_nhds_unique _ hChrono
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall hR) (Eventually.of_forall hRb) (integrable_const 1) hRlim
  have hD := tendsto_integral_filter_of_dominated_convergence
    (F := fun h w => ∑' n : ℕ, A h n w) (f := f) (μ := P) (fun _ => 1)
    (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact AEStronglyMeasurable.tsum (hA h hh))
    (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [hcell h hh] with w hw
      obtain ⟨n,hn,hn',hzero⟩ := hw
      rw [tsum_eq_single n hzero,Real.norm_eq_abs,abs_of_nonneg hn]
      exact hn')
    (integrable_const 1) hlim
  rw [hm] at hD
  apply (tendsto_congr' _).mp hD
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact heq h hh
