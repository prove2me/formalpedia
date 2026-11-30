-- Prove2me | solution 1 for FoundationsML.ModelSelection.selected_candidate_validation_deviation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:18:27.643371+00:00
-- url     : https://prove2.me/submissions/a385627d-45b4-450a-8439-83f8c3edcaf8

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.SELDAux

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

/-- Both one-sided Hoeffding tails for `R(h) − R̂_S(h)`. -/
lemma tails {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | ε ≤ GeneralizationError D c h - EmpiricalError S c h} ≤
      Real.exp (-2 * m * ε ^ 2) ∧
    (Measure.pi (fun _ : Fin m => D)).real
        {S | ε ≤ EmpiricalError S c h - GeneralizationError D c h} ≤
      Real.exp (-2 * m * ε ^ 2) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A := {x | h x ≠ c x} with hAdef
  set R := GeneralizationError D c h with hR
  set f : X → ℝ := A.indicator (1 : X → ℝ) with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x; by_cases hx : x ∈ A <;> simp [hf, hx]
  have hRf : ∫ x, f x ∂D = R := by rw [hf, integral_indicator_one hA]; rfl
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => R - f (S i) with hZ
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (Z i) (1 / 4) μ := by
    intro i _
    have h1 := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun S : Fin m → X => f (S i))
      (a := 0) (b := 1) (hfm.comp (measurable_pi_apply i)).aemeasurable
      (Filter.Eventually.of_forall (fun S => hf01 (S i)))
    have hE : μ[fun S : Fin m → X => f (S i)] = R := by
      rw [coord_integral D f hfm i, hRf]
    rw [hE] at h1
    have h2 := h1.neg
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
      ext; simp; norm_num
    rw [hc] at h2
    convert h2 using 1
    funext S; simp [hZ]
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => R - f x)
      (fun _ => (measurable_const.sub hfm).aemeasurable)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind hsub
  have hdev : ∀ S : Fin m → X, R - EmpiricalError S c h = (∑ i : Fin m, Z i S) / m := by
    intro S
    rw [emp_eq_ind]
    simp only [hZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    rfl
  have hc : ((∑ _i : Fin m, (1 / 4 : NNReal) : NNReal) : ℝ) = m / 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hexp : -((m : ℝ) * ε) ^ 2 / (2 * (m / 4)) = -2 * m * ε ^ 2 := by
    field_simp; ring
  constructor
  · have hT := hsum.measure_ge_le (ε := m * ε) (by positivity)
    rw [hc, hexp] at hT
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hT
    intro S hS
    simp only [Set.mem_setOf_eq] at hS ⊢
    rw [hdev, le_div_iff₀ hmr] at hS
    linarith
  · have hT := hsum.neg.measure_ge_le (ε := m * ε) (by positivity)
    rw [hc, hexp] at hT
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hT
    intro S hS
    simp only [Set.mem_setOf_eq, Pi.neg_apply] at hS ⊢
    have := hdev S
    have h3 : (∑ i : Fin m, Z i S) / m ≤ -ε := by linarith
    have h4 := (div_le_iff₀ hmr).1 h3
    nlinarith

end FoundationsML.ModelSelection.SELDAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SELDAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K) (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |EmpiricalError S c (g (sel S)) - GeneralizationError D c (g (sel S))|}).toReal ≤
      2 * K * Real.exp (-2 * m * ε ^ 2) := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set e := Real.exp (-2 * m * ε ^ 2) with he
  set U : Fin K → Set (Fin m → X) :=
    fun j => {S | ε ≤ GeneralizationError D c (g j) - EmpiricalError S c (g j)} with hU
  set L : Fin K → Set (Fin m → X) :=
    fun j => {S | ε ≤ EmpiricalError S c (g j) - GeneralizationError D c (g j)} with hL
  have hincl : {S | ε ≤ |EmpiricalError S c (g (sel S)) - GeneralizationError D c (g (sel S))|} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin K)), (U j ∪ L j) := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS
    refine Set.mem_biUnion (x := sel S) (Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    rcases le_abs'.1 hS with h1 | h1
    · left; simp only [hU, Set.mem_setOf_eq]; linarith
    · right; simp only [hL, Set.mem_setOf_eq]; linarith
  have hj : ∀ j, μ (U j ∪ L j) ≤ ENNReal.ofReal e + ENNReal.ofReal e := by
    intro j
    obtain ⟨h1, h2⟩ := tails D c (g j) (hA j) m hm ε hε
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]; exact h1
    · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]; exact h2
  have hsum : μ {S | ε ≤ |EmpiricalError S c (g (sel S)) - GeneralizationError D c (g (sel S))|} ≤
      ENNReal.ofReal (2 * K * e) := by
    calc _ ≤ μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), (U j ∪ L j)) := measure_mono hincl
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin K)), μ (U j ∪ L j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin K)), (ENNReal.ofReal e + ENNReal.ofReal e) :=
          Finset.sum_le_sum (fun j _ => hj j)
      _ = ENNReal.ofReal (2 * K * e) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rwa [ENNReal.toReal_ofReal (by positivity)] at this
