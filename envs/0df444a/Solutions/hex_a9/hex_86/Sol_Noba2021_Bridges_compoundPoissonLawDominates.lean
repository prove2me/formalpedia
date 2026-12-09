-- Prove2me | solution 1 for Noba2021.Bridges.compoundPoissonLawDominates
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:23.323878+00:00
-- url     : https://prove2.me/submissions/ce49def1-36b6-42b8-95db-2540fb091815

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ENNReal.ofReal (Real.exp (-(ν univ).toReal)) • ν ≤ μ ∧
      ∀ ξ : ℝ, charFun μ ξ = Complex.exp (charFun ν ξ - (↑(ν univ).toReal : ℂ)) := by
  let L : ℝ := (ν univ).toReal
  let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m ∗ ν) n
  have hw (n : ℕ) : W n univ = (ν univ)^n := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      change (Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((W n).prod ν)) univ = _
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,← univ_prod_univ,
        Measure.prod_prod,ih,pow_succ]
  have hW (ξ : ℝ) (n : ℕ) : charFun (W n) ξ = charFun ν ξ ^ n := by
    induction n with
    | zero => simp [W,charFun_dirac,Complex.exp_zero]
    | succ n ih =>
      change charFun (W n ∗ ν) ξ = _
      have hFn : IsFiniteMeasure (W n) := ⟨by rw [hw]; exact ENNReal.pow_lt_top (measure_lt_top ν _)⟩
      exact (@charFun_conv ℝ _ (W n) ν _ _ _ _ hFn inferInstance ξ).trans (by rw [ih,pow_succ])
  let c (n : ℕ) : ℝ := Real.exp (-L)/(n.factorial:ℝ)
  let N (n : ℕ) := ENNReal.ofReal (c n) • W n
  let μ := Measure.sum N
  have hc (n : ℕ) : 0 ≤ c n := by unfold c; positivity
  have hL : ENNReal.ofReal L = ν univ := ENNReal.ofReal_toReal (measure_ne_top ν _)
  have he (n : ℕ) : N n univ = ENNReal.ofReal (Real.exp (-L)*(L^n/(n.factorial:ℝ))) := by
    unfold N
    rw [Measure.smul_apply,smul_eq_mul,hw,← hL,← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (hc n)]
    congr 1
    unfold c
    ring
  have hmass : μ univ = 1 := by
    change (Measure.sum N) univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((NormedSpace.expSeries_div_summable L).mul_left (Real.exp (-L))),
      tsum_mul_left,← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) L,
      ← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure μ := ⟨hmass⟩
  refine ⟨μ,inferInstance,?_,?_⟩
  · have hh : N 1 ≤ μ := Measure.le_sum N 1
    have h1 : N 1 = ENNReal.ofReal (Real.exp (-L)) • ν := by
      change ENNReal.ofReal (Real.exp (-L)/(Nat.factorial 1 : ℝ)) • ((Measure.dirac 0) ∗ ν) = _
      simp
    simpa only [h1] using hh
  · intro ξ
    let j (z : ℝ) : ℂ := Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)
    have hj : Integrable j μ := by
      refine (integrable_const (1:ℝ)).mono' (show Continuous j by unfold j; fun_prop).measurable.aestronglyMeasurable ?_
      refine Eventually.of_forall (fun z => ?_)
      change ‖Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)‖ ≤ 1
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    have hji (n : ℕ) : (∫ z, j z ∂(W n)) = charFun (W n) ξ := by rw [charFun_apply_real]
    rw [charFun_apply_real]
    change (∫ z, j z ∂μ) = _
    rw [integral_sum_measure (μ := N) hj]
    have hs (n : ℕ) : (∫ z, j z ∂(N n)) =
        (↑(Real.exp (-L)) : ℂ)*(charFun ν ξ ^ n / (n.factorial:ℂ)) := by
      rw [show N n = ENNReal.ofReal (c n) • W n from rfl,integral_smul_measure,
        ENNReal.toReal_ofReal (hc n),hji,hW]
      simp only [Complex.real_smul, c,Complex.ofReal_div,Complex.ofReal_natCast]
      ring
    simp_rw [hs]
    rw [tsum_mul_left,← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) (charFun ν ξ),
      ← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_add]
    congr 1
    ring
