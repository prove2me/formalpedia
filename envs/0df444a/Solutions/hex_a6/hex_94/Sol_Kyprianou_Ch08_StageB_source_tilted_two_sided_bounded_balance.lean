-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_tilted_two_sided_bounded_balance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:37:28.369553+00:00
-- url     : https://prove2.me/submissions/43ac6bcf-8e9c-4b78-92b5-0bec231d24c0

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5a.hex_b7.Thm_Kyprianou_Ch08_StageB_source_real_tilt_density_martingale
import Theorems.hex_36.hex_b6.Thm_Kyprianou_Ch08_StageB_bounded_stopped_martingale_exponential_weight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q θ r b : ℝ) (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P)
    (n : ℝ≥0)
    (hτ : MeasureTheory.IsStoppingTime F (fun w => min (tauMinus (shifted D.X r) 0 w)
      (tauPlus (shifted D.X r) b w))) :
    let τ := fun w => min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w)
    let ρ := fun w => (min (τ w) (n : WithTop ℝ≥0)).untopD 0
    let V := fun (s : ℝ≥0) w => Real.exp (-q * (s : ℝ) + θ * (r + D.X s w))
    (∫ w, V (ρ w) w ∂P) =
      Real.exp (θ * r) + (ψ θ - q) * ∫ s in (0 : ℝ)..(n : ℝ),
        ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w}, V s.toNNReal w ∂P := by
  intro τ ρ V
  let Z := fun (s : ℝ≥0) w => Real.exp (θ * D.X s w - ψ θ * (s : ℝ))
  let k := ψ θ - q
  let c := Real.exp (θ * r)
  have hρeq (w : Ω) : (ρ w : WithTop ℝ≥0) = min (τ w) (n : WithTop ℝ≥0) := by
    have hh : min (τ w) (n : WithTop ℝ≥0) ≠ ⊤ :=
      ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hh
    unfold ρ
    rw [← ht] <;> rfl
  have hρ : MeasureTheory.IsStoppingTime F (fun w => (ρ w : WithTop ℝ≥0)) := by
    simpa only [hρeq] using hτ.min_const n
  have hρn (w : Ω) : ρ w ≤ n := WithTop.coe_le_coe.mp ((hρeq w).trans_le (min_le_right _ _))
  obtain ⟨hM, hright, hmass⟩ := source_real_tilt_density_martingale Ω P D F hF ψ hψ θ hθ
  change Martingale Z F P at hM
  change (∀ᵐ w ∂P, ∀ t : ℝ≥0,
    ContinuousWithinAt (fun s => Z s w) (Ici t) t) at hright
  change (∀ t : ℝ≥0, (∫ w, Z t w ∂P) = 1) at hmass
  have hW := bounded_stopped_martingale_exponential_weight P F Z hM hright n ρ hρ hρn k
  rw [hmass n] at hW
  have hEq (s : ℝ≥0) (w : Ω) : V s w = c * (Real.exp (k * (s : ℝ)) * Z s w) := by
    dsimp [V, c, Z, k]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = c * ∫ w, Real.exp (k * (ρ w : ℝ)) * Z (ρ w) w ∂P := by
      simp only [hEq, integral_const_mul]
    _ = _ := by
      rw [hW, mul_add, mul_one, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg n),
        intervalIntegral.integral_of_le (NNReal.coe_nonneg n),
        ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioo,
        ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have hs0 : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs.1.le
      have hsn : (s.toNNReal : WithTop ℝ≥0) < (n : WithTop ℝ≥0) :=
        WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (hs0.trans_lt hs.2))
      have hA : {w | s < (ρ w : ℝ)} = {w | (s.toNNReal : WithTop ℝ≥0) < τ w} := by
        ext w
        change s < (ρ w : ℝ) ↔ (s.toNNReal : WithTop ℝ≥0) < τ w
        have ht : s < (ρ w : ℝ) ↔ (s.toNNReal : WithTop ℝ≥0) < (ρ w : WithTop ℝ≥0) := by
          rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, hs0]
        rw [ht,hρeq,lt_min_iff, and_iff_left hsn]
      change c * (k * Real.exp (k * s) * ∫ w in {w | s < (ρ w : ℝ)}, Z s.toNNReal w ∂P) =
        k * ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w}, V s.toNNReal w ∂P
      simp only [hA, hEq, integral_const_mul, hs0]
      ring
