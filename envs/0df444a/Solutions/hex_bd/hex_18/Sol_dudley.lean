-- Prove2me | solution 1 for dudley
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:43:13.219143+00:00
-- url     : https://prove2.me/submissions/548ad0fe-4fe9-450f-b7c2-a5dc3b0bc988

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Theorems.hex_ce.hex_22.Thm_sup_over_s_eq_iSup_denseSeq_pathwise
import Theorems.hex_46.hex_63.Thm_biSup_eq_iSup_subtype_real
import Theorems.hex_67.hex_03.Thm_dudley_chaining_bound_countable

set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
set_option maxHeartbeats 400000
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D)
    (t₀ : A) (ht₀ : t₀ ∈ s) (hcenter : ∀ ω, X t₀ ω = 0)
    (hX_meas : ∀ t, Measurable (X t))
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ, Integrable (fun ω => Real.exp (l * (X t ω - X s ω))) μ)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤)
    (hcont : ∀ ω, Continuous (fun (t : ↥s) => X t.1 ω)) :
    ∫ ω, ⨆ t ∈ s, X t ω ∂μ ≤ (12 * Real.sqrt 2) * σ * entropyIntegral s D := by
  -- Derive hsne from t₀ ∈ s
  have hsne : s.Nonempty := ⟨t₀, ht₀⟩

  -- Rewrite biSup as iSup over subtype (handles both bounded and unbounded)
  have h_biSup_eq : ∀ ω, (⨆ t ∈ s, X t ω) = ⨆ (t : ↥s), X t.1 ω := fun ω => by
    have hzero : ∃ t ∈ s, X t ω = 0 := ⟨t₀, ht₀, hcenter ω⟩
    exact biSup_eq_iSup_subtype_real hsne hzero

  -- Use separability to convert to countable supremum
  have h_sep_eq := sup_over_s_eq_iSup_denseSeq_pathwise hs hsne hcont

  -- Combine to get the key equality
  have h_sup_eq : ∀ ω, (⨆ t ∈ s, X t ω) = ⨆ n : ℕ, X (denseSeqInTB hs hsne n).1 ω := by
    intro ω
    rw [h_biSup_eq ω, h_sep_eq ω]

  -- Rewrite the integral using the countable supremum
  have h_int_eq : ∫ ω, ⨆ t ∈ s, X t ω ∂μ = ∫ ω, ⨆ n : ℕ, X (denseSeqInTB hs hsne n).1 ω ∂μ := by
    congr 1
    ext ω
    exact h_sup_eq ω

  rw [h_int_eq]

  -- Apply dudley_chaining_bound_countable
  exact dudley_chaining_bound_countable hσ hX hs hD hdiam t₀ ht₀ hcenter hX_meas
    hX_int_exp hfinite hcont
