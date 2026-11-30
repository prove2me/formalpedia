-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_multiplicative_chernoff_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:49:07.19121+00:00
-- url     : https://prove2.me/submissions/115aa2e2-5e02-492a-b14e-9454ac7da6f8

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MCUAux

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

/-- `2x/(2+x) ≤ log(1+x)` for `x ≥ 0`. -/
lemma two_mul_div_le_log (x : ℝ) (hx : 0 ≤ x) : 2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let k : ℝ → ℝ := fun y => Real.log (1 + y) - 2 * y / (2 + y)
  have hderiv : ∀ y, 0 ≤ y → HasDerivAt k (y ^ 2 / ((1 + y) * (2 + y) ^ 2)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + y)) y := by
      have := ((hasDerivAt_id' y).const_add 1).log (by positivity)
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ => 2 * y / (2 + y)) (4 / (2 + y) ^ 2) y := by
      have := ((hasDerivAt_id' y).const_mul 2).div ((hasDerivAt_id' y).const_add 2)
        (by positivity)
      exact this.congr_deriv (by ring)
    have hy1 : (1 + y) ≠ 0 := by positivity
    have hy2 : (2 + y) ≠ 0 := by positivity
    exact (h1.sub h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn k (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hderiv y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hderiv y (le_of_lt hy)).deriv]
      have : 0 < 1 + y := by linarith [Set.mem_Ioi.1 hy]
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [k] at this
  simp at this
  linarith

end FoundationsML.ModelSelection.MCUAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MCUAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    (Measure.pi (fun _ : Fin m => D)
        {S | (1 + γ) * GeneralizationError D c h ≤ EmpiricalError S c h}).toReal ≤
      Real.exp (-(m * GeneralizationError D c h * γ ^ 2 / (2 + γ))) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A := {x | h x ≠ c x} with hAdef
  set R := GeneralizationError D c h with hR
  set f : X → ℝ := A.indicator (1 : X → ℝ) with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hf01 : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x; by_cases hx : x ∈ A <;> simp [hf, hx]
  have hRf : ∫ x, f x ∂D = R := by rw [hf, integral_indicator_one hA]; rfl
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set t := Real.log (1 + γ) with ht
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have hexpt : Real.exp t = 1 + γ := Real.exp_log (by linarith)
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => f (S i) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => hfm.comp (measurable_pi_apply i)
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => f x) (fun _ => hfm.aemeasurable)
  have hmgf1 : ∀ i, mgf (Z i) μ t ≤ Real.exp (γ * R) := by
    intro i
    have hpt : ∀ x, Real.exp (t * f x) = 1 + γ * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1, mul_one, hexpt]; ring
    have : mgf (Z i) μ t = 1 + γ * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (t * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (γ * R)
    linarith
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
    ((m : ℝ) * ((1 + γ) * R)) ht0 hint
  have hmgf : mgf (∑ i : Fin m, Z i) μ t ≤ Real.exp (m * (γ * R)) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ t ≤ ∏ _i : Fin m, Real.exp (γ * R) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hev : {S | (1 + γ) * R ≤ EmpiricalError S c h} =
      {S | (m : ℝ) * ((1 + γ) * R) ≤ (∑ i : Fin m, Z i) S} := by
    ext S
    simp only [Set.mem_setOf_eq, hsumfun]
    rw [emp_eq_ind, le_div_iff₀ hmr]
    constructor <;> intro H <;> linarith
  have hq := two_mul_div_le_log γ hγ
  calc (μ {S | (1 + γ) * R ≤ EmpiricalError S c h}).toReal
      = μ.real {S | (m : ℝ) * ((1 + γ) * R) ≤ (∑ i : Fin m, Z i) S} := by rw [hev]; rfl
    _ ≤ Real.exp (-t * ((m : ℝ) * ((1 + γ) * R))) * mgf (∑ i : Fin m, Z i) μ t := hC
    _ ≤ Real.exp (-t * ((m : ℝ) * ((1 + γ) * R))) * Real.exp (m * (γ * R)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t * ((m : ℝ) * ((1 + γ) * R)) + m * (γ * R)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(m * R * γ ^ 2 / (2 + γ))) := by
        apply Real.exp_le_exp.2
        have hmR : 0 ≤ (m : ℝ) * R * (1 + γ) := by positivity
        have key := mul_le_mul_of_nonneg_left hq hmR
        have e1 : (m : ℝ) * R * (1 + γ) * (2 * γ / (2 + γ)) - m * R * γ =
            m * R * γ ^ 2 / (2 + γ) := by field_simp; ring
        nlinarith [key, e1]
