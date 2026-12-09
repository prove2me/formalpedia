-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.integrableJumpEnvelopeOnBand
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:54:52.56282+00:00
-- url     : https://prove2.me/submissions/9a03df5c-3da6-4bc4-ad17-530d5b04c163

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_0f.hex_41.Thm_Renaud2019_Parisian_Bridges_localGeneratorPowerEnvelope
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (g : ℝ → ℝ)
    (l u δ N : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hN : 0 ≤ N)
    (hD : ∀ y ∈ Icc (l-δ) u, DifferentiableAt ℝ g y)
    (hd : ContinuousOn (deriv g) (Icc (l-δ) u))
    (hDD : ¬ L.BoundedVariation → ∀ y ∈ Icc (l-δ) u, DifferentiableAt ℝ (deriv g) y)
    (hdd : ¬ L.BoundedVariation → ContinuousOn (deriv (deriv g)) (Icc (l-δ) u))
    (hB : ∀ y ≤ u, ‖g y‖ ≤ N) :
    ∃ B : ℝ → ℝ, Measurable B ∧ IntegrableOn B (Iio (0:ℝ)) L.ν ∧
      ∀ y ∈ Icc l u, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ B z := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have H (y : ℝ) (hy : y ∈ Icc (l-δ) u) : ‖deriv g y‖ ≤ max 0 M :=
    (hM y hy).trans (le_max_right _ _)
  by_cases hb : L.BoundedVariation
  · obtain ⟨B,hB₀,hB'⟩ := Renaud2019.Parisian.Bridges.localGeneratorPowerEnvelope
      g l u δ (max 0 M) N 0 hδ hδ' 1 (Or.inl rfl) (le_max_left _ _) hN le_rfl hD H
      (fun h => by omega) (fun h => by omega) hB
    let w (z : ℝ) := B*min 1 |z|
    have hW : IntegrableOn (fun z : ℝ => min 1 |z|) (Iio 0) L.ν :=
      chat07_bv_negative_jump_min_abs_integrable L hb
    exact ⟨w,measurable_const.mul (measurable_const.min measurable_id.abs),hW.const_mul B,
      fun y hy z hz => by simpa [w] using hB' y hy z hz⟩
  · obtain ⟨Q,hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdd hb)
    have H' (y : ℝ) (hy : y ∈ Icc (l-δ) u) : ‖deriv (deriv g) y‖ ≤ max 0 Q :=
      (hQ y hy).trans (le_max_right _ _)
    obtain ⟨B,hB₀,hB'⟩ := Renaud2019.Parisian.Bridges.localGeneratorPowerEnvelope
      g l u δ (max 0 M) N (max 0 Q) hδ hδ' 2 (Or.inr rfl) (le_max_left _ _) hN
      (le_max_left _ _) hD H (fun _ => hDD hb) (fun _ => H') hB
    let w (z : ℝ) := B*min 1 (z^2)
    have hW : IntegrableOn (fun z : ℝ => min 1 (z^2)) (Iio 0) L.ν := (levyWeight_integrable L).integrableOn
    exact ⟨w,measurable_const.mul (measurable_const.min (measurable_id.pow_const 2)),hW.const_mul B,
      fun y hy z hz => by simpa [w,sq_abs] using hB' y hy z hz⟩
