-- Prove2me | solution 1 for integral_mul_condExpExceptCoord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:28.731301+00:00
-- url     : https://prove2.me/submissions/b1437720-7c6c-4241-9a1f-bf065e015115

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_f3.hex_20.Thm_condExpExceptCoord_update
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
import Theorems.hex_65.hex_01.Thm_integral_update_eq_integral

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf : Integrable f μˢ) (hf2 : Integrable (f^2) μˢ) :
    ∫ x, f x * condExpExceptCoord (μs := μs) i f x ∂μˢ =
    ∫ x, (condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by
  set D := fun z : Fin n → Ω =>
    f z * condExpExceptCoord (μs := μs) i f z - (condExpExceptCoord (μs := μs) i f z)^2 with hD_def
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
      hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
    unfold condExpExceptCoord
    simpa [Pi.pow_apply] using hg_int.integral_prod_left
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
  -- A.e. slice integrability for f² (needed for Jensen bound)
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
  -- A.e. slice integrability for f (from hcond_int proof)
  have hf_slice_ae' : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y)) (μs i) := by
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
      hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
    exact hg_int.prod_right_ae
  have hsq_int : Integrable (fun z => (condExpExceptCoord (μs := μs) i f z)^2) μˢ := by
    -- Use the bound: (condExpExceptCoord i f x)² ≤ condExpExceptCoord i (f²) x
    -- This follows from Jensen: (E[X])² ≤ E[X²] applied to f(update · i ·)
    apply Integrable.mono' hcond_sq_int
    · -- AEStronglyMeasurable
      exact hcond_int.aestronglyMeasurable.pow 2
    · -- Pointwise bound from Jensen (a.e.)
      filter_upwards [hf_slice_ae', hf2_slice_ae] with x hslice_int hslice_sq_int
      rw [Real.norm_eq_abs, abs_sq]
      -- (∫ y, f(update x i y) dμ)² ≤ ∫ y, (f(update x i y))² dμ
      -- This is Jensen for convex function x² on ℝ (probability measure)
      -- Use variance_nonneg: Var(X) ≥ 0 ⟺ E[X²] ≥ (E[X])²
      have hslice_memLp : MemLp (fun y => f (Function.update x i y)) 2 (μs i) := by
        rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
        exact hslice_sq_int
      have hvar := variance_nonneg (fun y => f (Function.update x i y)) (μs i)
      rw [variance_eq_sub hslice_memLp] at hvar
      simp only [condExpExceptCoord, Pi.pow_apply] at *
      linarith
  have hprod_int : Integrable (fun z => f z * condExpExceptCoord (μs := μs) i f z) μˢ := by
    -- f ∈ L², condExpExceptCoord i f ∈ L², so product is L¹
    have hf_memLp : MemLp f 2 μˢ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
    have hcond_memLp : MemLp (condExpExceptCoord (μs := μs) i f) 2 μˢ := by
      rw [memLp_two_iff_integrable_sq hcond_int.aestronglyMeasurable]
      exact hsq_int
    exact hf_memLp.integrable_mul hcond_memLp
  have hD_int : Integrable D μˢ := hprod_int.sub hsq_int

  -- It suffices to show ∫ D = 0
  suffices h_zero : ∫ z, D z ∂μˢ = 0 by
    have : ∫ z, D z ∂μˢ = ∫ z, f z * condExpExceptCoord (μs := μs) i f z ∂μˢ -
                          ∫ z, (condExpExceptCoord (μs := μs) i f z)^2 ∂μˢ :=
      integral_sub hprod_int hsq_int
    linarith [h_zero, this]

  -- Rewrite D as E^{(i)}f * (f - E^{(i)}f)
  have hD_factor : ∀ z, D z = condExpExceptCoord (μs := μs) i f z * (f z - condExpExceptCoord (μs := μs) i f z) := by
    intro z
    simp only [hD_def, sq]
    ring

  -- Slice integrability: for a.e. x, f ∘ update x i is integrable
  -- This follows from Fubini theorem applied to the product measure
  have hf_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y)) (μs i) := by
    -- Use Fubini: if f is integrable on the product, slices are a.e. integrable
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
      hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
    exact hg_int.prod_right_ae

  -- For a.e. x, the inner integral over y is 0
  have h_inner_zero_ae : ∀ᵐ x ∂μˢ, ∫ y, D (Function.update x i y) ∂(μs i) = 0 := by
    filter_upwards [hf_slice_ae] with x hf_slice_x
    simp_rw [hD_factor]
    -- D(update x i y) = E^{(i)}f(update x i y) * (f(update x i y) - E^{(i)}f(update x i y))
    --                 = E^{(i)}f(x) * (f(update x i y) - E^{(i)}f(x))
    simp_rw [condExpExceptCoord_update]
    -- Now E^{(i)}f(x) is constant in y, so we can factor it out
    rw [integral_const_mul]
    -- Inner integral: ∫ y, (f(update x i y) - E^{(i)}f(x)) ∂μ = 0
    rw [integral_sub hf_slice_x (integrable_const _)]
    -- ∫ f(update x i y) dμ = E^{(i)}f(x) by definition
    simp only [condExpExceptCoord, integral_const, probReal_univ, one_smul]
    ring

  -- Use integral_update_eq_integral: ∫ D dμˢ = ∫ y, (∫ x, D(update x i y) dμˢ) dμ
  -- Then swap order and use h_inner_zero_ae
  have hD_uncurry_int : Integrable (Function.uncurry (fun y x => D (Function.update x i y))) ((μs i).prod μˢ) := by
    -- Transform to composition with Prod.swap
    have hmp : MeasurePreserving (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1)
               ((μs i).prod μˢ) μˢ := by
      constructor
      · exact (measurable_update' (a := i)).comp measurable_swap
      · exact map_update_prod_pi i
    exact hmp.integrable_comp hD_int.aestronglyMeasurable |>.mpr hD_int
  calc ∫ z, D z ∂μˢ
      = ∫ y, ∫ x, D (Function.update x i y) ∂μˢ ∂(μs i) := (integral_update_eq_integral i D hD_int).symm
    _ = ∫ x, ∫ y, D (Function.update x i y) ∂(μs i) ∂μˢ := by
        rw [integral_integral_swap hD_uncurry_int]
    _ = ∫ x, 0 ∂μˢ := by
        apply integral_congr_ae
        exact h_inner_zero_ae
    _ = 0 := integral_zero _ _
