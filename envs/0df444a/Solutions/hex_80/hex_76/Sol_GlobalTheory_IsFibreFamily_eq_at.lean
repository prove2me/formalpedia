-- Prove2me | solution 1 for GlobalTheory.IsFibreFamily_eq_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:36.924488+00:00
-- url     : https://prove2.me/submissions/fe745fbe-58ba-4f9d-877c-4a0488166421

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Theorems.hex_43.hex_c6.Thm_GlobalTheory_measure_eq_of_lintegral_eq_on_compactSupport
import Theorems.hex_75.hex_72.Thm_GlobalTheory_IsFibreFamily_lintegral_preimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Set Topology
open scoped ENNReal
namespace GlobalTheory
open MeasureTheory Set Topology in
open scoped ENNReal in
private lemma le_of_setLIntegral_eq_near {g g' : ℝ → ℝ} {β : ℝ} {W : Set ℝ} (hW : W ∈ 𝓝 β)
    (hg : ContinuousAt g β) (hg' : ContinuousAt g' β) (hg0 : 0 ≤ g' β)
    (h : ∀ S ⊆ W, MeasurableSet S →
      ∫⁻ b in S, ENNReal.ofReal (g b) = ∫⁻ b in S, ENNReal.ofReal (g' b)) :
    g β ≤ g' β := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨c₁, h₁, h₂⟩ := exists_between hlt
  obtain ⟨c₂, h₃, h₄⟩ := exists_between h₂
  have e₁ : ∀ᶠ b in 𝓝 β, g' b < c₁ := hg'.eventually (gt_mem_nhds h₁)
  have e₂ : ∀ᶠ b in 𝓝 β, c₂ < g b := hg.eventually (lt_mem_nhds h₄)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hW (e₁.and e₂))
  have hS : MeasurableSet (Metric.ball β ε) := measurableSet_ball
  have hpos : volume (Metric.ball β ε) ≠ 0 := (Metric.measure_ball_pos volume β hε).ne'
  have hfin : volume (Metric.ball β ε) ≠ ∞ := measure_ball_lt_top.ne
  have low : ENNReal.ofReal c₂ * volume (Metric.ball β ε) ≤
      ∫⁻ b in Metric.ball β ε, ENNReal.ofReal (g b) := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall
      fun b hb => ENNReal.ofReal_le_ofReal (hball hb).2.2.le))
  have up : ∫⁻ b in Metric.ball β ε, ENNReal.ofReal (g' b) ≤
      ENNReal.ofReal c₁ * volume (Metric.ball β ε) := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall
      fun b hb => ENNReal.ofReal_le_ofReal (hball hb).2.1.le))
  have key := low.trans ((h _ (fun b hb => (hball hb).1) hS).le.trans up)
  have key' : ENNReal.ofReal c₂ ≤ ENNReal.ofReal c₁ := (ENNReal.mul_le_mul_iff_left hpos hfin).1 key
  rw [ENNReal.ofReal_le_ofReal_iff (hg0.trans h₁.le)] at key'
  exact absurd key' (not_le.2 h₃)
end GlobalTheory
end

set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Set Topology
open scoped ENNReal
open GlobalTheory
open MeasureTheory Set Topology
open scoped ENNReal
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) (f : V → ℝ)
    (O U U' : Set V) (B B' : Set ℝ) (fib fib' : ℝ → Measure V) (β : ℝ)
    (hf : Measurable f) (hO : IsOpen O) (hU : O ⊆ U) (hU' : O ⊆ U') (hβ : f ⁻¹' {β} ⊆ O)
    (hB : IsOpen B) (hB' : IsOpen B') (hβB : β ∈ B) (hβB' : β ∈ B')
    (h : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily μ f id U (volume : Measure ℝ) B fib)
    (h' : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily μ f id U' (volume : Measure ℝ) B' fib') : fib β = fib' β := by
  have hdens := fun (S : Set ℝ) (hS : MeasurableSet S) (φ : V → ℝ≥0∞) (hφ : Measurable φ)
      (hs : ∀ v, v ∉ O → φ v = 0) =>
    (_root_.GlobalTheory.IsFibreFamily_lintegral_preimage hf hO hU h φ hφ hs S hS).symm.trans
      (_root_.GlobalTheory.IsFibreFamily_lintegral_preimage hf hO hU' h' φ hφ hs S hS)
  unfold _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily at h h'
  obtain ⟨hfib, -, hcts⟩ := h
  obtain ⟨hfib', -, hcts'⟩ := h'
  have hnull : Oᶜ ⊆ (f ⁻¹' {id β} ∩ U)ᶜ := compl_subset_compl.2 (inter_subset_left.trans hβ)
  have hnull' : Oᶜ ⊆ (f ⁻¹' {id β} ∩ U')ᶜ := compl_subset_compl.2 (inter_subset_left.trans hβ)
  refine _root_.GlobalTheory.measure_eq_of_lintegral_eq_on_compactSupport _ _ O hO (measure_mono_null hnull (hfib β))
    (measure_mono_null hnull' (hfib' β)) fun φ hφc hφs hφO hφ0 => ?_
  obtain ⟨hi, hc⟩ := hcts φ hφc hφs (hφO.trans hU)
  obtain ⟨hi', hc'⟩ := hcts' φ hφc hφs (hφO.trans hU')
  refine ⟨hi β hβB, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hi β hβB) (Filter.Eventually.of_forall hφ0),
    ← ofReal_integral_eq_lintegral_ofReal (hi' β hβB') (Filter.Eventually.of_forall hφ0)]
  have hW : B ∩ B' ∈ 𝓝 β := Filter.inter_mem (hB.mem_nhds hβB) (hB'.mem_nhds hβB')
  have hφm : Measurable fun v => ENNReal.ofReal (φ v) := hφc.measurable.ennreal_ofReal
  have hφz : ∀ v, v ∉ O → ENNReal.ofReal (φ v) = 0 := fun v hv => by
    rw [image_eq_zero_of_notMem_tsupport fun h'' => hv (hφO h'')]
    simp
  have hset : ∀ S ⊆ B ∩ B', MeasurableSet S →
      ∫⁻ b in S, ENNReal.ofReal (∫ v, φ v ∂fib b) =
        ∫⁻ b in S, ENNReal.ofReal (∫ v, φ v ∂fib' b) := by
    intro S hSW hS
    rw [setLIntegral_congr_fun hS fun b hb =>
        ofReal_integral_eq_lintegral_ofReal (hi b (hSW hb).1) (Filter.Eventually.of_forall hφ0),
      setLIntegral_congr_fun hS fun b hb =>
        ofReal_integral_eq_lintegral_ofReal (hi' b (hSW hb).2) (Filter.Eventually.of_forall hφ0)]
    exact hdens S hS _ hφm hφz
  have hca := hc.continuousAt (hB.mem_nhds hβB)
  have hca' := hc'.continuousAt (hB'.mem_nhds hβB')
  congr 1
  exact le_antisymm
    (le_of_setLIntegral_eq_near hW hca hca' (integral_nonneg hφ0) hset)
    (le_of_setLIntegral_eq_near hW hca' hca (integral_nonneg hφ0) fun S hSW hS =>
      (hset S hSW hS).symm)
end _root_.GlobalTheory
end GlobalTheory
