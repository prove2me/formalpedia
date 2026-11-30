-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_kl_chernoff_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:33.355491+00:00
-- url     : https://prove2.me/submissions/029f83ac-be13-496e-9edb-b4efcb03fe7c

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MKUAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma coord_integral {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    {m : ℕ} (f : X → ℝ) (hf : Measurable f) (i : Fin m) :
    ∫ S, f (S i) ∂(Measure.pi (fun _ : Fin m => D)) = ∫ x, f x ∂D := by
  have hmp := measurePreserving_eval (fun _ : Fin m => D) i
  have e := integral_map (μ := Measure.pi (fun _ : Fin m => D))
    (measurable_pi_apply (X := fun _ : Fin m => X) i).aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at e
  exact e.symm

end FoundationsML.ModelSelection.MKUAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MKUAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (q : ℝ) (hR0 : 0 < GeneralizationError D c h) (hRq : GeneralizationError D c h ≤ q)
    (hq1 : q < 1) :
    (Measure.pi (fun _ : Fin m => D) {S | q ≤ EmpiricalError S c h}).toReal ≤
      Real.exp (-(m * (q * Real.log (q / GeneralizationError D c h) +
        (1 - q) * Real.log ((1 - q) / (1 - GeneralizationError D c h))))) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A := {x | h x ≠ c x} with hAdef
  set R := GeneralizationError D c h with hR
  set f : X → ℝ := A.indicator (1 : X → ℝ) with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hf01 : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x; by_cases hx : x ∈ A <;> simp [hf, hx]
  have hRf : ∫ x, f x ∂D = R := by rw [hf, integral_indicator_one hA]; rfl
  have hRpos : 0 < R := hR0
  have hq0 : 0 < q := lt_of_lt_of_le hR0 hRq
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1q : 0 < 1 - q := by linarith
  have h1R : 0 < 1 - R := by linarith
  set t := Real.log (q / R) + Real.log ((1 - R) / (1 - q)) with ht
  have het : Real.exp t = q * (1 - R) / (R * (1 - q)) := by
    rw [ht, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    field_simp
  have ht0 : 0 ≤ t := by
    have : 1 ≤ Real.exp t := by
      rw [het, one_le_div (by positivity)]
      nlinarith
    exact Real.one_le_exp_iff.1 this
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => f (S i) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => hfm.comp (measurable_pi_apply i)
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => f x) (fun _ => hfm.aemeasurable)
  have hmgf1 : ∀ i, mgf (Z i) μ t = (1 - R) / (1 - q) := by
    intro i
    have hpt : ∀ x, Real.exp (t * f x) = 1 + (Real.exp t - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ t = 1 + (Real.exp t - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (t * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this, het]
    field_simp
    ring
  have hsumfun : ∀ S, (∑ i : Fin m, Z i) S = ∑ i : Fin m, Z i S := fun S => Finset.sum_apply _ _ _
  have hint : Integrable (fun S => Real.exp (t * (∑ i : Fin m, Z i) S)) μ := by
    refine (integrable_const (Real.exp (t * m))).mono' (by fun_prop)
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, hsumfun]
    have : ∑ i : Fin m, Z i S ≤ m := by
      calc ∑ i : Fin m, Z i S ≤ ∑ _i : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => by rcases hf01 (S i) with h0 | h0 <;> simp [hZ, h0])
        _ = m := by simp
    exact mul_le_mul_of_nonneg_left this ht0
  have hC := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i : Fin m, Z i) (t := t)
    ((m : ℝ) * q) ht0 hint
  have hmgf : mgf (∑ i : Fin m, Z i) μ t = Real.exp (m * Real.log ((1 - R) / (1 - q))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    simp_rw [hmgf1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul,
      Real.exp_log (by positivity)]
  have hev : {S | q ≤ EmpiricalError S c h} = {S | (m : ℝ) * q ≤ (∑ i : Fin m, Z i) S} := by
    ext S
    simp only [Set.mem_setOf_eq, hsumfun]
    rw [emp_eq_ind, le_div_iff₀ hmr]
    constructor <;> intro H <;> linarith
  have hneg : Real.log ((1 - R) / (1 - q)) = -Real.log ((1 - q) / (1 - R)) := by
    rw [← Real.log_inv, inv_div]
  calc (μ {S | q ≤ EmpiricalError S c h}).toReal
      = μ.real {S | (m : ℝ) * q ≤ (∑ i : Fin m, Z i) S} := by rw [hev]; rfl
    _ ≤ Real.exp (-t * ((m : ℝ) * q)) * mgf (∑ i : Fin m, Z i) μ t := hC
    _ = Real.exp (-t * ((m : ℝ) * q) + m * Real.log ((1 - R) / (1 - q))) := by
        rw [hmgf, ← Real.exp_add]
    _ = _ := by
        congr 1
        rw [ht, hneg]
        ring
