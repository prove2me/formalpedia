-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_expected_fast_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:51:49.871359+00:00
-- url     : https://prove2.me/submissions/01523a6f-69f0-4dd9-9b7f-0fbd40f061f4

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.FREAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_mem01 {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 := by
  classical
  refine ⟨by unfold EmpiricalError; positivity, ?_⟩
  unfold EmpiricalError
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

lemma emp_meas {X Y : Type*} [MeasurableSpace X] (c h : X → Y)
    (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  have : (fun S : Fin m → X => EmpiricalError S c h) = fun S =>
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  rw [this]
  refine Measurable.div_const (Finset.measurable_sum _ (fun i _ => ?_)) _
  exact (measurable_one.indicator hA).comp (measurable_pi_apply i)

lemma coord_integral {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    {m : ℕ} (f : X → ℝ) (hf : Measurable f) (i : Fin m) :
    ∫ S, f (S i) ∂(Measure.pi (fun _ : Fin m => D)) = ∫ x, f x ∂D := by
  have hmp := measurePreserving_eval (fun _ : Fin m => D) i
  have e := integral_map (μ := Measure.pi (fun _ : Fin m => D))
    (measurable_pi_apply (X := fun _ : Fin m => X) i).aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at e
  exact e.symm

/-- The key exponential moment: `E exp((m/2)(R − 2R̂)) ≤ 1`. -/
lemma mgf_two_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, Real.exp ((m / 2 : ℝ) * (GeneralizationError D c h - 2 * EmpiricalError S c h))
      ∂(Measure.pi (fun _ : Fin m => D)) ≤ 1 := by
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
  have hmgf1 : ∀ i, mgf (Z i) μ (-1) ≤ Real.exp (R * (Real.exp (-1) - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (-1 * f x) = 1 + (Real.exp (-1) - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ (-1) = 1 + (Real.exp (-1) - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (-1 * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp (-1) - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ (-1) ≤ Real.exp (m * (R * (Real.exp (-1) - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ (-1) ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp (-1) - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m / 2 : ℝ) * (R - 2 * EmpiricalError S c h)) =
      Real.exp (m * R / 2) * Real.exp (-1 * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (-1 * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ (-1) := rfl
  rw [h1]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; linarith
  calc Real.exp (m * R / 2) * mgf (∑ i : Fin m, Z i) μ (-1)
      ≤ Real.exp (m * R / 2) * Real.exp (m * (R * (Real.exp (-1) - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (m * R / 2 + m * (R * (Real.exp (-1) - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp (-1) - 1 / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        nlinarith
    _ = 1 := Real.exp_zero

end FoundationsML.ModelSelection.FREAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.FREAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j)) :
    ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      2 * (⨅ j, GeneralizationError D c (g j)) + 2 * Real.log K / m := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R : Fin K → ℝ := fun j => GeneralizationError D c (g j) with hR
  set E : Fin K → (Fin m → X) → ℝ := fun j S => EmpiricalError S c (g j) with hE
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hEm : ∀ j, Measurable (E j) := fun j => emp_meas c (g j) (hA j) m
  have hEb : ∀ j S, 0 ≤ E j S ∧ E j S ≤ 1 := fun j S => emp_mem01 S c (g j)
  have hR01 : ∀ j, 0 ≤ R j ∧ R j ≤ 1 := by
    intro j
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hEint : ∀ j, Integrable (E j) μ := by
    intro j
    refine Integrable.of_bound (hEm j).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hEb j S]
  have hEmean : ∀ j, ∫ S, E j S ∂μ = R j := by
    intro j
    have : (fun S => E j S) = fun S =>
        (∑ i : Fin m, {x | g j x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
      funext S; exact emp_eq_ind S c (g j)
    have hci : ∀ i : Fin m,
        ∫ S, {x | g j x ≠ c x}.indicator (1 : X → ℝ) (S i) ∂μ = R j := by
      intro i
      rw [coord_integral D _ (measurable_one.indicator (hA j)) i, integral_indicator_one (hA j)]
      rfl
    rw [this, integral_div, integral_finsetSum]
    · rw [Finset.sum_congr rfl (fun i _ => hci i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · intro i _
      exact ((integrable_const (1 : ℝ)).indicator (hA j)).comp_measurable
        (measurable_pi_apply i) |>.congr (Filter.Eventually.of_forall (fun _ => rfl))
  set Yd : Fin K → (Fin m → X) → ℝ := fun j S => R j - 2 * E j S with hYd
  set M : (Fin m → X) → ℝ := fun S => ⨆ j, Yd j S with hM
  have hYdm : ∀ j, Measurable (Yd j) := fun j => measurable_const.sub ((hEm j).const_mul 2)
  have hMm : Measurable M := Measurable.iSup hYdm
  have hYdb : ∀ j S, |Yd j S| ≤ 2 := by
    intro j S; rw [abs_le]; constructor <;> simp only [hYd] <;> linarith [hEb j S, hR01 j]
  have hle_M : ∀ j S, Yd j S ≤ M S :=
    fun j S => le_ciSup (f := fun j => Yd j S) (Set.finite_range _).bddAbove j
  have hMb : ∀ S, |M S| ≤ 2 := by
    intro S
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => Yd j S)
    simp only [hM]; rw [← hj]; exact hYdb j S
  have hMint : Integrable M μ := by
    refine Integrable.of_bound hMm.aestronglyMeasurable 2 (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs]; exact hMb S
  set t : ℝ := m / 2 with ht
  have ht0 : 0 < t := by positivity
  -- Jensen
  have hJ : Real.exp (∫ S, t * M S ∂μ) ≤ ∫ S, Real.exp (t * M S) ∂μ := by
    have hgi : Integrable (Real.exp ∘ fun S => t * M S) μ := by
      refine Integrable.of_bound (by fun_prop) (Real.exp (2 * t))
        (Filter.Eventually.of_forall ?_)
      intro S
      simp only [Function.comp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have := (abs_le.1 (hMb S)).2
      nlinarith
    exact (convexOn_exp.map_integral_le (s := Set.univ) Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
      (hMint.const_mul t) hgi)
  have hsumexp : ∀ S, Real.exp (t * M S) ≤ ∑ j, Real.exp (t * Yd j S) := by
    intro S
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => Yd j S)
    have : M S = Yd j S := hj.symm
    rw [this]
    exact Finset.single_le_sum (f := fun j => Real.exp (t * Yd j S))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
  have hexpint : ∀ j, Integrable (fun S => Real.exp (t * Yd j S)) μ := by
    intro j
    refine Integrable.of_bound (by fun_prop) (Real.exp (2 * t)) (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (abs_le.1 (hYdb j S)).2
    nlinarith
  have hbound : ∫ S, Real.exp (t * M S) ∂μ ≤ K := by
    have hMexpint : Integrable (fun S => Real.exp (t * M S)) μ := by
      refine Integrable.of_bound (by fun_prop) (Real.exp (2 * t)) (Filter.Eventually.of_forall ?_)
      intro S
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have := (abs_le.1 (hMb S)).2
      nlinarith
    calc ∫ S, Real.exp (t * M S) ∂μ ≤ ∫ S, ∑ j, Real.exp (t * Yd j S) ∂μ :=
          integral_mono hMexpint (integrable_finset_sum _ (fun j _ => hexpint j)) hsumexp
      _ = ∑ j, ∫ S, Real.exp (t * Yd j S) ∂μ :=
          integral_finset_sum _ (fun j _ => hexpint j)
      _ ≤ ∑ _j : Fin K, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro j _
          exact mgf_two_le_one D c (g j) (hA j) m hm
      _ = K := by simp
  have hEM : ∫ S, M S ∂μ ≤ 2 * Real.log K / m := by
    have h1 := hJ.trans hbound
    rw [integral_const_mul] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    rw [le_div_iff₀ hmr]
    have : t * ∫ S, M S ∂μ = (m / 2) * ∫ S, M S ∂μ := rfl
    nlinarith
  -- the selected candidate
  have hRsel_m : Measurable (fun S => R (sel S)) :=
    (Measurable.of_discrete (f := R)).comp hsel_meas
  have hRsel_int : Integrable (fun S => R (sel S)) μ := by
    refine Integrable.of_bound hRsel_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hR01 (sel S)]
  obtain ⟨jstar, hjstar⟩ := exists_eq_ciInf_of_finite (f := R)
  have hpt : ∀ S, R (sel S) ≤ M S + 2 * E jstar S := by
    intro S
    have h1 := hle_M (sel S) S
    have h2 := hsel S jstar
    simp only [hYd, hE] at h1 ⊢
    linarith
  have hint2 : Integrable (fun S => M S + 2 * E jstar S) μ := hMint.add ((hEint jstar).const_mul 2)
  calc ∫ S, GeneralizationError D c (g (sel S)) ∂μ = ∫ S, R (sel S) ∂μ := rfl
    _ ≤ ∫ S, (M S + 2 * E jstar S) ∂μ := integral_mono hRsel_int hint2 hpt
    _ = ∫ S, M S ∂μ + 2 * R jstar := by
        rw [integral_add hMint ((hEint jstar).const_mul 2), integral_const_mul, hEmean]
    _ ≤ 2 * Real.log K / m + 2 * R jstar := by linarith
    _ = 2 * (⨅ j, GeneralizationError D c (g j)) + 2 * Real.log K / m := by
        rw [← hjstar]; ring
