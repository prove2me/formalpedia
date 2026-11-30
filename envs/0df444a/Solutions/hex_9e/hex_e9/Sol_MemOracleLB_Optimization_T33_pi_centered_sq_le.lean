-- Prove2me | solution 1 for MemOracleLB.Optimization.T33.pi_centered_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:19:35.503111+00:00
-- url     : https://prove2.me/submissions/d95b8f1a-9e69-4351-9302-278178044f0d

import Mathlib

open MeasureTheory ProbabilityTheory

theorem solution {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] (f : ∀ i, α i → ℝ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i y, |f i y| ≤ 1) :
    ∫ z, (∑ i, (f i (z i) - ∫ y, f i y ∂(ν i))) ^ 2 ∂(Measure.pi ν) ≤ Fintype.card ι := by
  classical
  set c : ι → ℝ := fun i => ∫ y, f i y ∂(ν i) with hc
  set Y : ι → (∀ i, α i) → ℝ := fun i z => f i (z i) - c i with hY
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    ((hf i).comp (measurable_pi_apply i)).sub_const _
  have hcb : ∀ i, |c i| ≤ 1 := by
    intro i
    calc |c i| = ‖∫ y, f i y ∂(ν i)‖ := rfl
      _ ≤ 1 := by
        refine norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun y => ?_)
          |>.trans (by simp)
        exact hb i y
  have hYb : ∀ i z, |Y i z| ≤ 2 := by
    intro i z
    calc |Y i z| ≤ |f i (z i)| + |c i| := abs_sub _ _
      _ ≤ 2 := by linarith [hb i (z i), hcb i]
  have hYint : ∀ i, Integrable (Y i) (Measure.pi ν) := fun i =>
    Integrable.of_bound (hYm i).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hYb i z)
  have hprodint : ∀ i j, Integrable (fun z => Y i z * Y j z) (Measure.pi ν) := fun i j =>
    Integrable.of_bound ((hYm i).mul (hYm j)).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        have := hYb i z; have := hYb j z
        nlinarith [abs_nonneg (Y i z), abs_nonneg (Y j z)])
  have hmp : ∀ i, MeasurePreserving (fun z : (∀ i, α i) => z i) (Measure.pi ν) (ν i) :=
    fun i => measurePreserving_eval ν i
  have hmean : ∀ i, ∫ z, Y i z ∂(Measure.pi ν) = 0 := by
    intro i
    have hfi : Integrable (fun z : (∀ i, α i) => f i (z i)) (Measure.pi ν) :=
      Integrable.of_bound ((hf i).comp (measurable_pi_apply i)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb i (z i))
    have h1 : ∫ z, f i (z i) ∂(Measure.pi ν) = c i := by
      show _ = ∫ y, f i y ∂(ν i)
      rw [← (hmp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (hf i).aestronglyMeasurable]
    show ∫ z, (f i (z i) - c i) ∂(Measure.pi ν) = 0
    rw [integral_sub hfi (integrable_const _), h1, integral_const]
    simp
  have hind : iIndepFun (fun i (z : ∀ i, α i) => f i (z i)) (Measure.pi ν) :=
    iIndepFun_pi (fun i => (hf i).aemeasurable)
  have hcross : ∀ i j, i ≠ j → ∫ z, Y i z * Y j z ∂(Measure.pi ν) = 0 := by
    intro i j hij
    have h1 := (hind.indepFun hij).comp (measurable_id.sub_const (c i))
      (measurable_id.sub_const (c j))
    have h2 := h1.integral_fun_mul_eq_mul_integral (hYm i).aestronglyMeasurable
      (hYm j).aestronglyMeasurable
    simp only [Function.comp_def, id] at h2
    rw [h2]
    have := hmean i
    simp only [hY] at this
    rw [this, zero_mul]
  have hdiag : ∀ i, ∫ z, Y i z * Y i z ∂(Measure.pi ν) ≤ 1 := by
    intro i
    have hsq : ∀ z, Y i z * Y i z = (f i (z i)) ^ 2 - 2 * c i * Y i z - c i ^ 2 := by
      intro z; simp only [hY]; ring
    simp_rw [hsq]
    have hf2int : Integrable (fun z : (∀ i, α i) => (f i (z i)) ^ 2) (Measure.pi ν) :=
      Integrable.of_bound (((hf i).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_pow]
          have := hb i (z i)
          nlinarith [abs_nonneg (f i (z i))])
    have hA : Integrable (fun z => (f i (z i)) ^ 2 - 2 * c i * Y i z) (Measure.pi ν) :=
      hf2int.sub ((hYint i).const_mul _)
    have hB : Integrable (fun z => 2 * c i * Y i z) (Measure.pi ν) := (hYint i).const_mul _
    rw [integral_sub hA (integrable_const _), integral_sub hf2int hB, integral_const_mul, hmean i]
    have hle : ∫ z, (f i (z i)) ^ 2 ∂(Measure.pi ν) ≤ 1 := by
      calc ∫ z, (f i (z i)) ^ 2 ∂(Measure.pi ν) ≤ ∫ z, (1 : ℝ) ∂(Measure.pi ν) := by
            refine integral_mono hf2int (integrable_const _) fun z => ?_
            have := hb i (z i)
            have h0 := abs_nonneg (f i (z i))
            nlinarith [sq_abs (f i (z i))]
        _ = 1 := by simp
    simp only [integral_const, mul_zero, sub_zero, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg (c i)]
  have hexp : (fun z : (∀ i, α i) => (∑ i, (f i (z i) - ∫ y, f i y ∂(ν i))) ^ 2) =
      fun z => ∑ i, ∑ j, Y i z * Y j z := by
    funext z; rw [sq, Finset.sum_mul_sum]
  rw [hexp]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hprodint i j))]
  calc ∑ i, ∫ z, ∑ j, Y i z * Y j z ∂(Measure.pi ν)
      = ∑ i, ∫ z, Y i z * Y i z ∂(Measure.pi ν) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum _ (fun j _ => hprodint i j)]
        rw [Finset.sum_eq_single i (fun j _ hji => hcross i j (Ne.symm hji)) (by simp)]
    _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
    _ = Fintype.card ι := by simp
