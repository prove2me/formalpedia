-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameArbitraryTailExpectationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:22:57.555803+00:00
-- url     : https://prove2.me/submissions/259e2605-51de-4841-964d-f5c6c6c93866

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- An exponential-clock occupation pays its fresh corrected candidate.
The finite integral bound and exact equality before any positive
occupation follow solely by restriction of the clock measure. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (ν : Measure ℝ) (K : Ω → ℝ → ℝ≥0∞) (τs : Ω → WithTop ℝ≥0)
    (hτs : AdmissibleFiniteStop P F τs) (v : ℝ) (hv : 0 ≤ v)
    (C : (Ω → WithTop ℝ≥0) → Ω → ℝ)
    (hC0 : ∀ τ, AdmissibleFiniteStop P F τ → ∀ᵐ w ∂P, 0 ≤ C τ w) :
    let Tail := fun (τ : Ω → WithTop ℝ≥0) =>
      ∫⁻ w, ∫⁻ t in Ioi ((τ w).untopD (0 : ℝ≥0)).val, K w t ∂ν ∂P
    (∀ τ, AdmissibleFiniteStop P F τ → AEMeasurable (C τ) P ∧
      Tail τ = ∫⁻ w, ENNReal.ofReal (C τ w) ∂P) →
    (∫⁻ w, ∫⁻ t, K w t ∂ν ∂P) = ENNReal.ofReal v →
    (∀ᵐ w ∂P, (∫⁻ t in Ioi ((τs w).untopD (0 : ℝ≥0)).val, K w t ∂ν) =
      ∫⁻ t, K w t ∂ν) →
    ∀ τ, AdmissibleFiniteStop P F τ →
      Integrable (C τ) P ∧ (∫ w, C τ w ∂P) ≤ v ∧
        ((∀ᵐ w ∂P, τ w ≤ τs w) → (∫ w, C τ w ∂P) = v) := by
  intro Tail hFact hFull hBefore τ hτ
  have hUp : Tail τ ≤ ∫⁻ w, ∫⁻ t, K w t ∂ν ∂P :=
    lintegral_mono (fun w => setLIntegral_le_lintegral _ _)
  have hCI : Integrable (C τ) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hFact τ hτ).1.aestronglyMeasurable
      (hC0 τ hτ)).1
    rw [← (hFact τ hτ).2]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hUp.trans_eq hFull)
  have he : ENNReal.ofReal (∫ w, C τ w ∂P) = Tail τ := by
    rw [ofReal_integral_eq_lintegral_ofReal hCI (hC0 τ hτ), (hFact τ hτ).2]
  refine ⟨hCI,(ENNReal.ofReal_le_ofReal_iff hv).1 (he.trans_le (hUp.trans_eq hFull)),?_⟩
  intro hLe
  have hBefore' : ∀ᵐ w ∂P, (∫⁻ t in Ioi ((τ w).untopD (0 : ℝ≥0)).val, K w t ∂ν) =
      ∫⁻ t, K w t ∂ν := by
    filter_upwards [hBefore,hLe,hτ.2,hτs.2] with w hw hww hfin hsfin
    apply le_antisymm (setLIntegral_le_lintegral _ _)
    rw [← hw]
    have hnn : (τ w).untopD 0 ≤ (τs w).untopD 0 := by
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hfin
      obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hsfin
      simpa only [← ha,← hb,WithTop.untopD_coe,WithTop.coe_le_coe] using hww
    exact lintegral_mono' (Measure.restrict_mono
      (Ioi_subset_Ioi (NNReal.coe_le_coe.mpr hnn)) le_rfl) le_rfl
  have hT := he.trans ((lintegral_congr_ae hBefore').trans hFull)
  have hR := congrArg ENNReal.toReal hT
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae (hC0 τ hτ)), ENNReal.toReal_ofReal hv] using hR
