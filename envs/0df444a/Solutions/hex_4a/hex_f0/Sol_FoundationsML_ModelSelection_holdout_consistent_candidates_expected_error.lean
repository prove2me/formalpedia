-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_consistent_candidates_expected_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:59:22.720081+00:00
-- url     : https://prove2.me/submissions/a3f9befa-21e4-4191-bada-0684003dec4a

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_6d.hex_0b.Thm_FoundationsML_ModelSelection_zero_empirical_error_probability

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MCXAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_meas {X Y : Type*} [MeasurableSpace X] (c h : X → Y)
    (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  have : (fun S : Fin m → X => EmpiricalError S c h) =
      fun S => (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  rw [this]
  have hf : Measurable ({x | h x ≠ c x}.indicator (1 : X → ℝ)) := measurable_one.indicator hA
  exact (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))).div_const _

/-- `x e^{-x} ≤ e^{-1} ≤ 1/2`. -/
lemma mul_exp_neg_le_half (x : ℝ) : x * Real.exp (-x) ≤ 1 / 2 := by
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp (x - 1) * Real.exp (-x) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; linarith
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := h3
    _ ≤ 1 / 2 := h4

end FoundationsML.ModelSelection.MCXAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MCXAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, (⨆ j : Fin K, {S : Fin m → X | EmpiricalError S c (g j) = 0}.indicator
        (fun _ => GeneralizationError D c (g j)) S) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (2 * Real.log K + 1) / m := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set R : Fin K → ℝ := fun j => GeneralizationError D c (g j) with hR
  have hR0 : ∀ j, 0 ≤ R j := fun j => ENNReal.toReal_nonneg
  set E : Fin K → Set (Fin m → X) := fun j => {S | EmpiricalError S c (g j) = 0} with hE
  have hEm : ∀ j, MeasurableSet (E j) :=
    fun j => measurableSet_eq_fun (emp_meas c (g j) (hA j) m) measurable_const
  set f : Fin K → (Fin m → X) → ℝ := fun j => (E j).indicator (fun _ => R j) with hf
  set t := 2 * Real.log K / m with ht
  have ht0 : 0 ≤ t := by
    have : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
    positivity
  set B : (Fin m → X) → ℝ := fun S => t + ∑ j : Fin K, (if t < R j then f j S else 0) with hB
  have hfnn : ∀ j S, 0 ≤ f j S := fun j S => Set.indicator_nonneg (fun _ _ => hR0 j) S
  have hpt : ∀ S, (⨆ j : Fin K, f j S) ≤ B S := by
    intro S
    apply ciSup_le
    intro j
    have hsum : (if t < R j then f j S else 0) ≤ ∑ i : Fin K, (if t < R i then f i S else 0) :=
      Finset.single_le_sum (f := fun i => if t < R i then f i S else 0)
        (fun i _ => by split_ifs <;> simp [hfnn i S]) (Finset.mem_univ j)
    by_cases hj : t < R j
    · rw [if_pos hj] at hsum
      simp only [hB]; linarith
    · have : f j S ≤ R j := by
        simp only [hf, Set.indicator]; split_ifs <;> simp [hR0 j]
      have h2 : 0 ≤ ∑ i : Fin K, (if t < R i then f i S else 0) :=
        Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hfnn i S])
      simp only [hB]; push_neg at hj; linarith
  have hfi : ∀ j, Integrable (f j) μ := fun j => (integrable_const (R j)).indicator (hEm j)
  have hBi : Integrable B μ :=
    (integrable_const t).add (integrable_finset_sum _ (fun j _ => by
      split_ifs
      · exact hfi j
      · exact integrable_const 0))
  have hmono : ∫ S, (⨆ j : Fin K, f j S) ∂μ ≤ ∫ S, B S ∂μ := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun S =>
        (hfnn ⟨0, hK⟩ S).trans (le_ciSup (f := fun j => f j S) (Set.finite_range _).bddAbove _))
    · exact hBi
    · exact Filter.Eventually.of_forall hpt
  -- integral of `B`
  have hterm : ∀ j, ∫ S, (if t < R j then f j S else 0) ∂μ ≤ 1 / (m * K) := by
    intro j
    by_cases hj : t < R j
    · simp only [if_pos hj]
      rw [show (fun S => f j S) = (E j).indicator (fun _ => R j) from rfl,
        integral_indicator_const _ (hEm j), smul_eq_mul]
      have hZ := (zero_empirical_error_probability D c (g j) (hA j) m).2
      have hZ' : μ.real (E j) ≤ Real.exp (-(m * R j)) := hZ
      -- `R e^{-mR} ≤ (1/m)(mR/2 e^{-mR/2}) * 2 * e^{-mR/2} ≤ 1/(m) * e^{-mt/2}`
      have h1 : μ.real (E j) * R j ≤ R j * Real.exp (-(m * R j)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hZ' (hR0 j)
      have h2 : R j * Real.exp (-(m * R j)) =
          (2 / m) * ((m * R j / 2) * Real.exp (-(m * R j / 2))) * Real.exp (-(m * R j / 2)) := by
        rw [show -(m * R j) = -(m * R j / 2) + -(m * R j / 2) by ring, Real.exp_add]
        field_simp
      have h3 : (m * R j / 2) * Real.exp (-(m * R j / 2)) ≤ 1 / 2 := mul_exp_neg_le_half _
      have h4 : Real.exp (-(m * R j / 2)) ≤ 1 / K := by
        have : Real.exp (-(m * t / 2)) = 1 / K := by
          rw [ht, show (m : ℝ) * (2 * Real.log K / m) / 2 = Real.log K by field_simp,
            Real.exp_neg, Real.exp_log hKr, one_div]
        rw [← this]
        apply Real.exp_le_exp.2
        have : (m : ℝ) * t ≤ m * R j := mul_le_mul_of_nonneg_left hj.le hmr.le
        linarith
      have h5 : 0 ≤ (m * R j / 2) * Real.exp (-(m * R j / 2)) := by
        have := hR0 j; positivity
      calc μ.real (E j) * R j ≤ R j * Real.exp (-(m * R j)) := h1
        _ = (2 / m) * ((m * R j / 2) * Real.exp (-(m * R j / 2))) *
              Real.exp (-(m * R j / 2)) := h2
        _ ≤ (2 / m) * (1 / 2) * (1 / K) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h4
              (Real.exp_pos _).le (by positivity)
        _ = 1 / (m * K) := by field_simp
    · simp only [if_neg hj, integral_zero]; positivity
  have hBint : ∫ S, B S ∂μ ≤ t + 1 / m := by
    simp only [hB]
    rw [integral_add (integrable_const t) (integrable_finset_sum _ (fun j _ => by
      split_ifs
      · exact hfi j
      · exact integrable_const 0)), integral_const, integral_finset_sum _ (fun j _ => by
      split_ifs
      · exact hfi j
      · exact integrable_const 0)]
    have hu : μ.real Set.univ = 1 := by simp [measureReal_def]
    rw [hu, one_smul]
    have : ∑ j : Fin K, ∫ S, (if t < R j then f j S else 0) ∂μ ≤ ∑ _j : Fin K, 1 / ((m : ℝ) * K) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    have e : ∑ _j : Fin K, 1 / ((m : ℝ) * K) = 1 / m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    linarith
  calc ∫ S, (⨆ j : Fin K, f j S) ∂μ ≤ ∫ S, B S ∂μ := hmono
    _ ≤ t + 1 / m := hBint
    _ = (2 * Real.log K + 1) / m := by rw [ht, add_div]
