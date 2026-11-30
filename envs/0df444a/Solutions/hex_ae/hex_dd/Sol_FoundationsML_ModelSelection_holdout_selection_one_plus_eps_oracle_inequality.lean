-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_one_plus_eps_oracle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:59:04.447135+00:00
-- url     : https://prove2.me/submissions/1f72c681-9c05-49ce-b265-0669e43c84bf

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.EPOAux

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

/-- Generalized exponential moment: if `exp(−t a) ≤ 1 − t`, then `E exp(m t (R − a R̂)) ≤ 1`. -/
lemma mgf_gen_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t a : ℝ)
    (hta : Real.exp (-(t * a)) ≤ 1 - t) :
    ∫ S, Real.exp ((m * t : ℝ) * (GeneralizationError D c h - a * EmpiricalError S c h))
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
  set u : ℝ := -(t * a) with hu
  have hmgf1 : ∀ i, mgf (Z i) μ u ≤ Real.exp (R * (Real.exp u - 1)) := by
    intro i
    have hpt : ∀ x, Real.exp (u * f x) = 1 + (Real.exp u - 1) * f x := by
      intro x; rcases hf01 x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; ring_nf
    have : mgf (Z i) μ u = 1 + (Real.exp u - 1) * R := by
      unfold mgf
      have hc := coord_integral D (fun x => Real.exp (u * f x)) (by fun_prop) i
      simp only [hZ]
      rw [hc]
      simp_rw [hpt]
      have hfi : Integrable f D := (integrable_const (1 : ℝ)).indicator hA
      rw [integral_add (integrable_const _) (hfi.const_mul _)]
      rw [integral_const, integral_const_mul, hRf]; simp
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp u - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ u ≤ Real.exp (m * (R * (Real.exp u - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ u ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp u - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m * t : ℝ) * (R - a * EmpiricalError S c h)) =
      Real.exp (m * t * R) * Real.exp (u * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf, hu]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (u * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ u := rfl
  rw [h1]
  calc Real.exp (m * t * R) * mgf (∑ i : Fin m, Z i) μ u
      ≤ Real.exp (m * t * R) * Real.exp (m * (R * (Real.exp u - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (m * t * R + m * (R * (Real.exp u - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp u - 1 + t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by rw [hu]; linarith)
        nlinarith
    _ = 1 := Real.exp_zero

/-- Tail: `P[R − a R̂ ≥ s] ≤ exp(−m t s)` when `exp(−t a) ≤ 1 − t`, `t > 0`. -/
lemma tail_gen {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t a : ℝ)
    (ht : 0 < t) (ha : 0 ≤ a) (hta : Real.exp (-(t * a)) ≤ 1 - t) (s : ℝ) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | s ≤ GeneralizationError D c h - a * EmpiricalError S c h} ≤
      Real.exp (-(m * t * s)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := emp_meas c h hA m
  have hEb : ∀ S : Fin m → X, 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 :=
    fun S => emp_mem01 S c h
  set F : (Fin m → X) → ℝ := fun S => Real.exp ((m * t : ℝ) * (R - a * EmpiricalError S c h))
    with hF
  have hFint : Integrable F μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp ((m * t : ℝ) * R))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (hEb S).1
    have hmt : (0 : ℝ) ≤ m * t := by positivity
    have : 0 ≤ a * EmpiricalError S c h := mul_nonneg ha this
    nlinarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun S => (Real.exp_pos _).le)) hFint
    (Real.exp ((m * t : ℝ) * s))
  have h1 := mgf_gen_le_one D c h hA m hm t a hta
  have hsub : {S : Fin m → X | s ≤ R - a * EmpiricalError S c h} ⊆
      {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : μ.real {S : Fin m → X | s ≤ R - a * EmpiricalError S c h} ≤
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := measureReal_mono hsub
  have h3 : Real.exp ((m * t : ℝ) * s) *
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ 1 := hM.trans h1
  have h4 : μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ Real.exp (-(m * t * s)) := by
    set P := μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} with hP
    have e : P = Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P) := by
      rw [← mul_assoc, ← Real.exp_add]
      rw [show -(m * t * s) + (m * t : ℝ) * s = 0 by ring, Real.exp_zero, one_mul]
    rw [e]
    calc Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P)
        ≤ Real.exp (-(m * t * s)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(m * t * s)) := mul_one _
  exact h2.trans h4

/-- `exp(−x) ≤ 1 − x + x²/2` for `x ≥ 0`. -/
lemma exp_neg_le_quad (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)
  have hd : ∀ y, HasDerivAt f (-1 + y + Real.exp (-y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + y) y := by
      have := ((hasDerivAt_id y).const_sub 1).add ((hasDerivAt_pow 2 y).div_const 2)
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
      have := (hasDerivAt_neg y).exp
      exact this.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun y _ => (hd y).continuousAt.continuousWithinAt)
    · exact (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      have := Real.add_one_le_exp (-y)
      linarith
  have := hmono (Set.self_mem_Ici) hx hx
  simp only [f] at this
  simp at this
  linarith


/-- Upper-side generalized exponential moment: if `exp t ≤ 1 + t b`, `E exp(m t (R̂ − b R)) ≤ 1`. -/
lemma mgf_up_gen_le_one {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t b : ℝ)
    (htb : Real.exp t ≤ 1 + t * b) :
    ∫ S, Real.exp ((m * t : ℝ) * (EmpiricalError S c h - b * GeneralizationError D c h))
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
  have hmgf1 : ∀ i, mgf (Z i) μ t ≤ Real.exp (R * (Real.exp t - 1)) := by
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
    rw [this]
    have := Real.add_one_le_exp (R * (Real.exp t - 1))
    linarith
  have hmgf : mgf (∑ i : Fin m, Z i) μ t ≤ Real.exp (m * (R * (Real.exp t - 1))) := by
    rw [hind.mgf_sum hZm Finset.univ]
    calc ∏ i : Fin m, mgf (Z i) μ t ≤ ∏ _i : Fin m, Real.exp (R * (Real.exp t - 1)) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgf1 i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hpt : ∀ S : Fin m → X, Real.exp ((m * t : ℝ) * (EmpiricalError S c h - b * R)) =
      Real.exp (-(m * t * b * R)) * Real.exp (t * (∑ i : Fin m, Z i) S) := by
    intro S
    rw [← Real.exp_add, emp_eq_ind, Finset.sum_apply]
    congr 1
    simp only [hZ, hf]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 : ∫ S, Real.exp (t * (∑ i : Fin m, Z i) S) ∂μ = mgf (∑ i : Fin m, Z i) μ t := rfl
  rw [h1]
  calc Real.exp (-(m * t * b * R)) * mgf (∑ i : Fin m, Z i) μ t
      ≤ Real.exp (-(m * t * b * R)) * Real.exp (m * (R * (Real.exp t - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(m * t * b * R) + m * (R * (Real.exp t - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.2
        have : (m : ℝ) * R * (Real.exp t - 1 - t * b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        nlinarith
    _ = 1 := Real.exp_zero

/-- Upper tail: `P[R̂ − b R ≥ s] ≤ exp(−m t s)` when `exp t ≤ 1 + t b`, `t > 0`, `b ≥ 0`. -/
lemma tail_up_gen {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (t b : ℝ)
    (ht : 0 < t) (hb : 0 ≤ b) (htb : Real.exp t ≤ 1 + t * b) (s : ℝ) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | s ≤ EmpiricalError S c h - b * GeneralizationError D c h} ≤
      Real.exp (-(m * t * s)) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := emp_meas c h hA m
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hEb : ∀ S : Fin m → X, 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 :=
    fun S => emp_mem01 S c h
  set F : (Fin m → X) → ℝ := fun S => Real.exp ((m * t : ℝ) * (EmpiricalError S c h - b * R))
    with hF
  have hFint : Integrable F μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp ((m * t : ℝ)))
      (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have := (hEb S).2
    have hmt : (0 : ℝ) ≤ m * t := by positivity
    have : 0 ≤ b * R := mul_nonneg hb hR0
    nlinarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun S => (Real.exp_pos _).le)) hFint
    (Real.exp ((m * t : ℝ) * s))
  have h1 := mgf_up_gen_le_one D c h hA m hm t b htb
  have hsub : {S : Fin m → X | s ≤ EmpiricalError S c h - b * R} ⊆
      {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : μ.real {S : Fin m → X | s ≤ EmpiricalError S c h - b * R} ≤
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} := measureReal_mono hsub
  have h3 : Real.exp ((m * t : ℝ) * s) *
      μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ 1 := hM.trans h1
  have h4 : μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} ≤ Real.exp (-(m * t * s)) := by
    set P := μ.real {S | Real.exp ((m * t : ℝ) * s) ≤ F S} with hP
    have e : P = Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P) := by
      rw [← mul_assoc, ← Real.exp_add]
      rw [show -(m * t * s) + (m * t : ℝ) * s = 0 by ring, Real.exp_zero, one_mul]
    rw [e]
    calc Real.exp (-(m * t * s)) * (Real.exp ((m * t : ℝ) * s) * P)
        ≤ Real.exp (-(m * t * s)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(m * t * s)) := mul_one _
  exact h2.trans h4

end FoundationsML.ModelSelection.EPOAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.EPOAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, GeneralizationError D c (g (sel S)) ≤
          (1 + ε) ^ 2 * GeneralizationError D c (g j) +
            (1 + ε) * (3 + ε) * Real.log (2 * K / δ) / (2 * ε * m)}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : {S : Fin m → X | ∀ j : Fin 0, GeneralizationError D c (g (sel S)) ≤
        (1 + ε) ^ 2 * GeneralizationError D c (g j) +
          (1 + ε) * (3 + ε) * Real.log (2 * (0 : ℕ) / δ) / (2 * ε * m)} = Set.univ := by
      ext S; simp
    rw [this, measure_univ, ENNReal.toReal_one]; linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set L : ℝ := Real.log (2 * K / δ) with hL
  -- lower side parameters
  set t1 : ℝ := 2 * ε / (1 + ε) ^ 2 with ht1
  have ht10 : 0 < t1 := by positivity
  have hta : Real.exp (-(t1 * (1 + ε))) ≤ 1 - t1 := by
    have h1 := exp_neg_le_quad (t1 * (1 + ε)) (by positivity)
    have e : 1 - t1 * (1 + ε) + (t1 * (1 + ε)) ^ 2 / 2 = 1 - t1 := by
      rw [ht1]; field_simp; ring
    linarith
  set s1 : ℝ := (1 + ε) ^ 2 * L / (2 * ε * m) with hs1
  have hes1 : Real.exp (-(m * t1 * s1)) = δ / (2 * K) := by
    have : (m : ℝ) * t1 * s1 = L := by rw [ht1, hs1]; field_simp
    rw [this, hL, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- upper side parameters
  have htb : Real.exp ε ≤ 1 + ε * (1 + ε) := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := ε) (by rw [abs_of_pos hε0]; exact hε1)
    have := (abs_le.1 h).2
    nlinarith
  set s2 : ℝ := L / (ε * m) with hs2
  have hes2 : Real.exp (-(m * ε * s2)) = δ / (2 * K) := by
    have : (m : ℝ) * ε * s2 = L := by rw [hs2]; field_simp
    rw [this, hL, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  set T : Fin K → Set (Fin m → X) := fun j =>
    {S | s1 ≤ GeneralizationError D c (g j) - (1 + ε) * EmpiricalError S c (g j)} with hT
  set U : Fin K → Set (Fin m → X) := fun j =>
    {S | s2 ≤ EmpiricalError S c (g j) - (1 + ε) * GeneralizationError D c (g j)} with hU
  have hTj : ∀ j, μ (T j) ≤ ENNReal.ofReal (δ / (2 * K)) := by
    intro j
    have h := tail_gen D c (g j) (hA j) m hm t1 (1 + ε) ht10 (by linarith) hta s1
    rw [hes1] at h
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h
  have hUj : ∀ j, μ (U j) ≤ ENNReal.ofReal (δ / (2 * K)) := by
    intro j
    have h := tail_up_gen D c (g j) (hA j) m hm ε (1 + ε) hε0 (by linarith) htb s2
    rw [hes2] at h
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  have hsub : {S : Fin m → X | ∀ j : Fin K, GeneralizationError D c (g (sel S)) ≤
      (1 + ε) ^ 2 * GeneralizationError D c (g j) +
        (1 + ε) * (3 + ε) * Real.log (2 * K / δ) / (2 * ε * m)}ᶜ ⊆
      (⋃ j ∈ (Finset.univ : Finset (Fin K)), T j) ∪ (⋃ j ∈ (Finset.univ : Finset (Fin K)), U j) := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hS
    obtain ⟨j, hj⟩ := hS
    have hsum : (1 + ε) * (3 + ε) * Real.log (2 * K / δ) / (2 * ε * m) = s1 + (1 + ε) * s2 := by
      rw [hs1, hs2, hL]; field_simp; ring
    rw [hsum] at hj
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    have h1 : S ∉ T (sel S) := fun h => hno.1
      (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ _)) h)
    have h2 : S ∉ U j := fun h => hno.2
      (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ _)) h)
    simp only [hT, hU, Set.mem_setOf_eq, not_le] at h1 h2
    have h3 := hsel S j
    have h4 : (1 + ε) * EmpiricalError S c (g (sel S)) ≤ (1 + ε) * EmpiricalError S c (g j) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : (1 + ε) * EmpiricalError S c (g j) <
        (1 + ε) * ((1 + ε) * GeneralizationError D c (g j) + s2) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    nlinarith
  calc μ _ ≤ μ ((⋃ j ∈ (Finset.univ : Finset (Fin K)), T j) ∪
        (⋃ j ∈ (Finset.univ : Finset (Fin K)), U j)) := measure_mono hsub
    _ ≤ μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), T j) +
        μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), U j) := measure_union_le _ _
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin K)), μ (T j) +
        ∑ j ∈ (Finset.univ : Finset (Fin K)), μ (U j) :=
        add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal (δ / (2 * K)) +
        ∑ _j ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal (δ / (2 * K)) :=
        add_le_add (Finset.sum_le_sum (fun j _ => hTj j)) (Finset.sum_le_sum (fun j _ => hUj j))
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
