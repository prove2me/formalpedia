-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_multiplicative_chernoff_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:26.04113+00:00
-- url     : https://prove2.me/submissions/ff5f1f2c-adf3-430a-ad2a-609ba3c06c26

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MCHAux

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

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
lemma exp_neg_le_quad (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)
  have hderiv : ∀ y, HasDerivAt g (-1 + y + Real.exp (-y)) y := by
    intro y
    have := (((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id' y)).add
      ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_neg' y).exp)
    exact this.congr_deriv (by norm_num)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hderiv y).deriv]
      linarith [Real.add_one_le_exp (-y)]
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [g] at this
  simp at this
  linarith

end FoundationsML.ModelSelection.MCHAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MCHAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h ≤ (1 - γ) * GeneralizationError D c h}).toReal ≤
      Real.exp (-(m * GeneralizationError D c h * γ ^ 2 / 2)) := by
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
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => f (S i) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => hfm.comp (measurable_pi_apply i)
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => f x) (fun _ => hfm.aemeasurable)
  -- one-coordinate mgf
  have hmgf1 : ∀ i, mgf (Z i) μ (-γ) ≤ Real.exp (R * (Real.exp (-γ) - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (-γ * f x) = 1 + (Real.exp (-γ) - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ (-γ) = 1 + (Real.exp (-γ) - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (-γ * f x))
        (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp (-γ) - 1))
    linarith
  have hsumfun : ∀ S, (∑ i : Fin m, Z i) S = ∑ i : Fin m, Z i S := fun S => Finset.sum_apply _ _ _
  have hsm : Measurable (∑ i : Fin m, Z i) := by fun_prop
  have hint : Integrable (fun S => Real.exp (-γ * (∑ i : Fin m, Z i) S)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, hsumfun]
    have : 0 ≤ ∑ i : Fin m, Z i S :=
      Finset.sum_nonneg (fun i _ => by rcases hf01 (S i) with h0 | h0 <;> simp [hZ, h0])
    nlinarith
  have hC := measure_le_le_exp_mul_mgf (μ := μ) (X := ∑ i : Fin m, Z i) (t := -γ)
    ((m : ℝ) * ((1 - γ) * R)) (by linarith) hint
  have hmgf : mgf (∑ i : Fin m, Z i) μ (-γ) ≤ Real.exp (m * (R * (Real.exp (-γ) - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ (-γ) ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp (-γ) - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hev : {S | EmpiricalError S c h ≤ (1 - γ) * R} =
      {S | (∑ i : Fin m, Z i) S ≤ (m : ℝ) * ((1 - γ) * R)} := by
    ext S
    simp only [Set.mem_setOf_eq, hsumfun]
    rw [emp_eq_ind, div_le_iff₀ hmr]
    constructor <;> intro H <;> linarith
  have hq := exp_neg_le_quad γ hγ
  calc (μ {S | EmpiricalError S c h ≤ (1 - γ) * R}).toReal
      = μ.real {S | (∑ i : Fin m, Z i) S ≤ (m : ℝ) * ((1 - γ) * R)} := by rw [hev]; rfl
    _ ≤ Real.exp (-(-γ) * ((m : ℝ) * ((1 - γ) * R))) * mgf (∑ i : Fin m, Z i) μ (-γ) := hC
    _ ≤ Real.exp (-(-γ) * ((m : ℝ) * ((1 - γ) * R))) *
          Real.exp (m * (R * (Real.exp (-γ) - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(-γ) * ((m : ℝ) * ((1 - γ) * R)) + m * (R * (Real.exp (-γ) - 1))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(m * R * γ ^ 2 / 2)) := by
        apply Real.exp_le_exp.2
        have hmR : 0 ≤ (m : ℝ) * R := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hq hmR]
