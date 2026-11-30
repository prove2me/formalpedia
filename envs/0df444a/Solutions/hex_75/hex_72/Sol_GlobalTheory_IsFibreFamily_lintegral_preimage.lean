-- Prove2me | solution 1 for GlobalTheory.IsFibreFamily_lintegral_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:46:40.657447+00:00
-- url     : https://prove2.me/submissions/4f1b5b5f-f11a-4581-800c-a43ce49e632a

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Set Topology
open scoped ENNReal
open GlobalTheory
open MeasureTheory Set Topology
open scoped ENNReal
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution {V : Type} [TopologicalSpace V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {f : V → ℝ} {O U : Set V} {B : Set ℝ}
    {fib : ℝ → Measure V}
    (hf : Measurable f) (hO : IsOpen O) (hU : O ⊆ U)
    (h : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily μ f id U (volume : Measure ℝ) B fib)
    (φ : V → ℝ≥0∞) (hφ : Measurable φ) (hs : ∀ v, v ∉ O → φ v = 0)
    (S : Set ℝ) (hS : MeasurableSet S) :
    ∫⁻ v in O, (f ⁻¹' S).indicator φ v ∂μ = ∫⁻ b in S, ∫⁻ v, φ v ∂(fib b) := by
  unfold _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily at h
  obtain ⟨hfib, hint, -⟩ := h
  have hψ : Measurable ((f ⁻¹' S).indicator φ) := hφ.indicator (hf hS)
  have hsupp : Function.support ((f ⁻¹' S).indicator φ) ⊆ O := by
    intro v hv
    by_contra hvO
    exact hv (by simp [indicator, hs v hvO])
  rw [setLIntegral_eq_of_support_subset hsupp,
    ← setLIntegral_eq_of_support_subset (hsupp.trans hU), hint _ hψ, ← lintegral_indicator hS]
  refine lintegral_congr fun b => ?_
  have hae : ∀ᵐ v ∂(fib b), f v = b := by
    refine ae_iff.2 (measure_mono_null ?_ (hfib b))
    intro v hv hv'
    exact hv hv'.1
  by_cases hb : b ∈ S
  · rw [indicator_of_mem hb]
    exact lintegral_congr_ae (hae.mono fun v hv => by simp [indicator, hv, hb])
  · rw [indicator_of_notMem hb]
    exact (lintegral_congr_ae (hae.mono fun v hv => by simp [indicator, hv, hb])).trans
      lintegral_zero
end _root_.GlobalTheory
end GlobalTheory
