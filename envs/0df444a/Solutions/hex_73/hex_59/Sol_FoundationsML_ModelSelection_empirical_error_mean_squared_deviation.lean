-- Prove2me | solution 1 for FoundationsML.ModelSelection.empirical_error_mean_squared_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:08:56.54224+00:00
-- url     : https://prove2.me/submissions/45a645e3-d439-4246-9b25-09a6a82da9ac

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.VARAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

end FoundationsML.ModelSelection.VARAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.VARAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, (EmpiricalError S c h - GeneralizationError D c h) ^ 2
        ∂(Measure.pi (fun _ : Fin m => D)) =
      GeneralizationError D c h * (1 - GeneralizationError D c h) / m := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A := {x | h x ≠ c x} with hAdef
  set R := GeneralizationError D c h with hR
  set f : X → ℝ := A.indicator (1 : X → ℝ) with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hf01 : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x; by_cases hx : x ∈ A <;> simp [hf, hx]
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => f (S i) with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => hfm.comp (measurable_pi_apply i)
  have hZmem : ∀ i, MemLp (Z i) 2 μ := by
    intro i
    refine MemLp.of_bound (hZm i).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S; rcases hf01 (S i) with h' | h' <;> simp [hZ, h']
  have hint : ∀ i, Integrable (Z i) μ := fun i => (hZmem i).integrable one_le_two
  have hZint : ∀ i, ∫ S, Z i S ∂μ = R := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin m => D) i
    have : ∫ S, Z i S ∂μ = ∫ x, f x ∂D := by
      have e := integral_map (μ := μ) (measurable_pi_apply (X := fun _ : Fin m => X) i).aemeasurable
        hfm.aestronglyMeasurable
      rw [hmp.map_eq] at e
      exact e.symm
    rw [this, hf, integral_indicator_one hA]
    rfl
  -- variance of each coordinate
  have hVarZ : ∀ i, variance (Z i) μ = R * (1 - R) := by
    intro i
    rw [variance_eq_integral (hZm i).aemeasurable, hZint i]
    have hpt : (fun S => (Z i S - R) ^ 2) = fun S => (1 - 2 * R) * Z i S + R ^ 2 := by
      funext S
      rcases hf01 (S i) with h0 | h1
      · simp only [hZ, h0]; ring
      · simp only [hZ, h1]; ring
    rw [hpt, integral_add ((hint i).const_mul _) (integrable_const _), integral_const_mul,
      hZint i, integral_const]
    simp; ring
  -- independence
  have hind : iIndepFun (fun i (S : Fin m → X) => f (S i)) μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ => f) (fun _ => hfm.aemeasurable)
  have hpair : Set.Pairwise ↑(Finset.univ : Finset (Fin m)) fun i j => Z i ⟂ᵢ[μ] Z j :=
    fun i _ j _ hij => hind.indepFun hij
  have hVarSum : variance (∑ i : Fin m, Z i) μ = m * (R * (1 - R)) := by
    rw [IndepFun.variance_sum (fun i _ => hZmem i) hpair]
    simp only [hVarZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the empirical error is the scaled sum
  have hemp : (fun S => EmpiricalError S c h) = fun S => (m : ℝ)⁻¹ * (∑ i : Fin m, Z i) S := by
    funext S
    rw [emp_eq_ind, Finset.sum_apply, div_eq_inv_mul]
  have hmean : ∫ S, EmpiricalError S c h ∂μ = R := by
    rw [hemp, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    simp only [hZint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  have hEm : Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
    rw [hemp]; simp only [Finset.sum_apply]
    exact (Finset.measurable_sum _ (fun i _ => hZm i)).const_mul _
  have hV := variance_eq_integral (μ := μ) hEm.aemeasurable
  rw [hmean] at hV
  rw [← hV, hemp, variance_const_mul, hVarSum]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
