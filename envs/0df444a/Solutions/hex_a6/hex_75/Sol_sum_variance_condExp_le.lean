-- Prove2me | solution 1 for sum_variance_condExp_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:48.260153+00:00
-- url     : https://prove2.me/submissions/0ccf2fce-4c48-45cc-af6c-148b88075e95

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
import Theorems.hex_d5.hex_74.Thm_expectation_sq_diff_eq_expectation_condVar
import Theorems.hex_07.hex_a3.Thm_total_variance_identity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
theorem _root_.solution (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 μˢ)
    (hefron : variance f μˢ ≤ ∑ i : Fin n, ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ) :
    ∑ i : Fin n, variance (condExpExceptCoord (μs := μs) i f) μˢ ≤ (n - 1) * variance f μˢ := by
  have htotal : ∀ i, variance (condExpExceptCoord (μs := μs) i f) μˢ =
      variance f μˢ - ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by
    intro i
    have htv := total_variance_identity (μs := μs) i f hf
    have hcond_memLp : MemLp (condExpExceptCoord (μs := μs) i f) 2 μˢ := by
      have hcond_int : Integrable (condExpExceptCoord (μs := μs) i f) μˢ := by
        have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                   (μˢ.prod (μs i)) μˢ := by
          constructor
          · exact measurable_update' (a := i)
          · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
              (measurable_update' (a := i)).comp measurable_swap
            calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
              _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                  (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
              _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                  rw [Measure.prod_swap]
              _ = μˢ := map_update_prod_pi i
        have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
          hmp.integrable_comp (hf.integrable one_le_two).aestronglyMeasurable |>.mpr (hf.integrable one_le_two)
        unfold condExpExceptCoord
        simpa [Pi.pow_apply] using hg_int.integral_prod_left
      have hf2 := hf.integrable_sq
      have hcond_sq_int : Integrable (condExpExceptCoord (μs := μs) i (f ^ 2)) μˢ := by
        have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                   (μˢ.prod (μs i)) μˢ := by
          constructor
          · exact measurable_update' (a := i)
          · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
              (measurable_update' (a := i)).comp measurable_swap
            calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
              _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                  (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
              _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                  rw [Measure.prod_swap]
              _ = μˢ := map_update_prod_pi i
        have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => (f ^ 2) (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
          hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
        unfold condExpExceptCoord
        simpa [Pi.pow_apply] using hg_int.integral_prod_left
      have hf2_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y) ^ 2) (μs i) := by
        have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                   (μˢ.prod (μs i)) μˢ := by
          constructor
          · exact measurable_update' (a := i)
          · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
              (measurable_update' (a := i)).comp measurable_swap
            calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
              _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                  (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
              _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                  rw [Measure.prod_swap]
              _ = μˢ := map_update_prod_pi i
        have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => (f ^ 2) (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
          hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
        exact hg_int.prod_right_ae
      have hf_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y)) (μs i) := by
        have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                   (μˢ.prod (μs i)) μˢ := by
          constructor
          · exact measurable_update' (a := i)
          · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
              (measurable_update' (a := i)).comp measurable_swap
            calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
              _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                  (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
              _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                  rw [Measure.prod_swap]
              _ = μˢ := map_update_prod_pi i
        have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
          hmp.integrable_comp (hf.integrable one_le_two).aestronglyMeasurable |>.mpr (hf.integrable one_le_two)
        exact hg_int.prod_right_ae
      have hsq_int : Integrable (fun z => (condExpExceptCoord (μs := μs) i f z)^2) μˢ := by
        apply Integrable.mono' hcond_sq_int
        · exact hcond_int.aestronglyMeasurable.pow 2
        · filter_upwards [hf_slice_ae, hf2_slice_ae] with x hslice_int hslice_sq_int
          rw [Real.norm_eq_abs, abs_sq]
          have hslice_memLp : MemLp (fun y => f (Function.update x i y)) 2 (μs i) := by
            rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
            exact hslice_sq_int
          have hvar := variance_nonneg (fun y => f (Function.update x i y)) (μs i)
          rw [variance_eq_sub hslice_memLp] at hvar
          simp only [condExpExceptCoord, Pi.pow_apply] at *
          linarith
      rw [memLp_two_iff_integrable_sq hcond_int.aestronglyMeasurable]
      exact hsq_int
    have hdiff_memLp : MemLp (fun x => f x - condExpExceptCoord (μs := μs) i f x) 2 μˢ :=
      hf.sub hcond_memLp
    have hf2_int : Integrable (fun x => (f x - condExpExceptCoord (μs := μs) i f x)^2) μˢ :=
      hdiff_memLp.integrable_sq
    have hcondVar := expectation_sq_diff_eq_expectation_condVar (f := f) i (hf.integrable one_le_two) hf2_int
    linarith
  -- Sum: ∑ Var(E^{(i)}f) = n * Var(f) - ∑ E[(f - E^{(i)}f)²]
  have hsum_eq : ∑ i, variance (condExpExceptCoord (μs := μs) i f) μˢ =
      n * variance f μˢ - ∑ i, ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by
    simp_rw [htotal]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]
    simp only [nsmul_eq_mul]
  rw [hsum_eq]
  -- Using Efron-Stein: ∑ E[(f - E^{(i)}f)²] ≥ Var(f)
  linarith
