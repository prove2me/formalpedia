-- Prove2me | solution 1 for jensen_sq_condExpExceptCoord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:56:19.946688+00:00
-- url     : https://prove2.me/submissions/0c0e4a25-4c77-4524-84ed-66243e51e89e

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
import Theorems.hex_ac.hex_7f.Thm_condExpExceptCoord_expectation

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
theorem _root_.solution (j : Fin n) (g : (Fin n → Ω) → ℝ)
    (hg : Integrable g μˢ) (hg2 : Integrable (g^2) μˢ) :
    ∫ x, (condExpExceptCoord (μs := μs) j g x)^2 ∂μˢ ≤ ∫ x, (g x)^2 ∂μˢ := by
  have hcond_sq_upper : ∀ᵐ x ∂μˢ, (condExpExceptCoord (μs := μs) j g x)^2 ≤
      condExpExceptCoord (μs := μs) j (g^2) x := by
    have hf_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => g (Function.update x j y)) (μs j) := by
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2)
                 (μˢ.prod (μs j)) μˢ := by
        constructor
        · exact measurable_update' (a := j)
        · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) :=
            (measurable_update' (a := j)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2) (μˢ.prod (μs j))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1)
                (Measure.map Prod.swap (μˢ.prod (μs j))) := (Measure.map_map hh measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) ((μs j).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi j
      have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => g (Function.update p.1 j p.2)) (μˢ.prod (μs j)) :=
        hmp.integrable_comp hg.aestronglyMeasurable |>.mpr hg
      exact hg_int.prod_right_ae
    have hf2_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => (g (Function.update x j y))^2) (μs j) := by
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2)
                 (μˢ.prod (μs j)) μˢ := by
        constructor
        · exact measurable_update' (a := j)
        · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) :=
            (measurable_update' (a := j)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2) (μˢ.prod (μs j))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1)
                (Measure.map Prod.swap (μˢ.prod (μs j))) := (Measure.map_map hh measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) ((μs j).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi j
      have hg2_int : Integrable (fun p : (Fin n → Ω) × Ω => (g^2) (Function.update p.1 j p.2)) (μˢ.prod (μs j)) :=
        hmp.integrable_comp hg2.aestronglyMeasurable |>.mpr hg2
      exact hg2_int.prod_right_ae
    filter_upwards [hf_slice_ae, hf2_slice_ae] with x hslice_int hslice_sq_int
    -- Jensen: (∫ h dμ)² ≤ ∫ h² dμ for probability measure μ
    -- Equivalently: Var(h) ≥ 0 gives E[h²] ≥ (E[h])²
    have hslice_memLp : MemLp (fun y => g (Function.update x j y)) 2 (μs j) := by
      rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
      exact hslice_sq_int
    have hvar := variance_nonneg (fun y => g (Function.update x j y)) (μs j)
    rw [variance_eq_sub hslice_memLp] at hvar
    simp only [condExpExceptCoord, Pi.pow_apply] at *
    linarith
  have hcond_sq_int : Integrable (condExpExceptCoord (μs := μs) j (g^2)) μˢ := by
    have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2)
               (μˢ.prod (μs j)) μˢ := by
      constructor
      · exact measurable_update' (a := j)
      · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) :=
          (measurable_update' (a := j)).comp measurable_swap
        calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2) (μˢ.prod (μs j))
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1)
              (Measure.map Prod.swap (μˢ.prod (μs j))) := (Measure.map_map hh measurable_swap).symm
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) ((μs j).prod μˢ) := by
              rw [Measure.prod_swap]
          _ = μˢ := map_update_prod_pi j
    have hg2_int : Integrable (fun p : (Fin n → Ω) × Ω => (g^2) (Function.update p.1 j p.2)) (μˢ.prod (μs j)) :=
      hmp.integrable_comp hg2.aestronglyMeasurable |>.mpr hg2
    unfold condExpExceptCoord
    simpa [Pi.pow_apply] using hg2_int.integral_prod_left

  have hcond_int : Integrable (condExpExceptCoord (μs := μs) j g) μˢ := by
    have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2)
               (μˢ.prod (μs j)) μˢ := by
      constructor
      · exact measurable_update' (a := j)
      · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) :=
          (measurable_update' (a := j)).comp measurable_swap
        calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2) (μˢ.prod (μs j))
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1)
              (Measure.map Prod.swap (μˢ.prod (μs j))) := (Measure.map_map hh measurable_swap).symm
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) ((μs j).prod μˢ) := by
              rw [Measure.prod_swap]
          _ = μˢ := map_update_prod_pi j
    have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => g (Function.update p.1 j p.2)) (μˢ.prod (μs j)) :=
      hmp.integrable_comp hg.aestronglyMeasurable |>.mpr hg
    unfold condExpExceptCoord
    simpa [Pi.pow_apply] using hg_int.integral_prod_left

  have hcond_sq_int' : Integrable (fun x => (condExpExceptCoord (μs := μs) j g x)^2) μˢ := by
    have hf2_slice_ae' : ∀ᵐ x ∂μˢ, Integrable (fun y => (g (Function.update x j y))^2) (μs j) := by
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2)
                 (μˢ.prod (μs j)) μˢ := by
        constructor
        · exact measurable_update' (a := j)
        · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) :=
            (measurable_update' (a := j)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2) (μˢ.prod (μs j))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1)
                (Measure.map Prod.swap (μˢ.prod (μs j))) := (Measure.map_map hh measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) ((μs j).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi j
      have hg2_int : Integrable (fun p : (Fin n → Ω) × Ω => (g^2) (Function.update p.1 j p.2)) (μˢ.prod (μs j)) :=
        hmp.integrable_comp hg2.aestronglyMeasurable |>.mpr hg2
      exact hg2_int.prod_right_ae
    have hf_slice_ae' : ∀ᵐ x ∂μˢ, Integrable (fun y => g (Function.update x j y)) (μs j) := by
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2)
                 (μˢ.prod (μs j)) μˢ := by
        constructor
        · exact measurable_update' (a := j)
        · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) :=
            (measurable_update' (a := j)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2) (μˢ.prod (μs j))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1)
                (Measure.map Prod.swap (μˢ.prod (μs j))) := (Measure.map_map hh measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 j q.1) ((μs j).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi j
      have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => g (Function.update p.1 j p.2)) (μˢ.prod (μs j)) :=
        hmp.integrable_comp hg.aestronglyMeasurable |>.mpr hg
      exact hg_int.prod_right_ae
    apply Integrable.mono' hcond_sq_int
    · exact hcond_int.aestronglyMeasurable.pow 2
    · filter_upwards [hf_slice_ae', hf2_slice_ae'] with x hslice_int hslice_sq_int
      rw [Real.norm_eq_abs, abs_sq]
      have hslice_memLp : MemLp (fun y => g (Function.update x j y)) 2 (μs j) := by
        rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
        exact hslice_sq_int
      have hvar := variance_nonneg (fun y => g (Function.update x j y)) (μs j)
      rw [variance_eq_sub hslice_memLp] at hvar
      simp only [condExpExceptCoord, Pi.pow_apply] at *
      linarith

  calc ∫ x, (condExpExceptCoord (μs := μs) j g x)^2 ∂μˢ
    _ ≤ ∫ x, condExpExceptCoord (μs := μs) j (g^2) x ∂μˢ := by
        apply integral_mono_ae hcond_sq_int' hcond_sq_int hcond_sq_upper
    _ = ∫ x, (g x)^2 ∂μˢ := by
        -- Tower property: E[E^{(j)}[g²]] = E[g²]
        have htower := condExpExceptCoord_expectation (μs := μs) j (g^2) hg2
        simp only [Pi.pow_apply] at htower
        exact htower
