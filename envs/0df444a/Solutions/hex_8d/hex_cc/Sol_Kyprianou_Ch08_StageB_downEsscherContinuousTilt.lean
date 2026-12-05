-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.downEsscherContinuousTilt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:47:31.775969+00:00
-- url     : https://prove2.me/submissions/4289d40e-c340-4a8c-b685-cbff49207a64

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_13.hex_10.Thm_Kyprianou_Ch08_StageB_nonnegativeTiltNegativeSupportContinuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

private theorem discountMeas (p : ℝ) : Measurable (discountedAt p) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-p * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_coe_nnreal_real.comp (WithTop.measurable_untopD 0)))
  have hEq : discountedAt p = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-p * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

/-- The actual Esscher-weighted downward overshoot expectation is
    continuous on the nonnegative tilt half-line, including tilt zero. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (p x : ℝ) (hp : 0 ≤ p) :
    let τ := tauMinus X (-x)
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    Measurable τ →
    (∀ w, τ w ≠ ⊤ → X (r w) w ≤ -x) →
    ContinuousOn (fun b : ℝ => ∫ w, downEsscherPayoff X p b x w ∂P) (Ici 0) := by
  intro τ r hτ hDef
  let Y : Ω → ℝ := fun w => min 0 (X (r w) w + x)
  let K : Ω → ℝ := fun w => discountedAt p (τ w)
  have hr : Measurable r := hτ.untopD 0
  have hY : Measurable Y := measurable_const.min ((hJ.comp (hr.prodMk measurable_id)).add_const x)
  have hK : Measurable K := (discountMeas p).comp hτ
  have hNeg : ∀ᵐ w ∂P, Y w ≤ 0 := Eventually.of_forall fun w => min_le_left _ _
  have hBd (z : WithTop ℝ≥0) : 0 ≤ discountedAt p z ∧ discountedAt p z ≤ 1 := by
    cases z with
    | top => simp [discountedAt]
    | coe t =>
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) t.coe_nonneg)⟩
  have hPos : ∀ᵐ w ∂P, 0 ≤ K w := Eventually.of_forall fun w => (hBd (τ w)).1
  have hI : Integrable K P :=
    (integrable_const (1 : ℝ)).mono' hK.aestronglyMeasurable (Eventually.of_forall fun w => by
      dsimp only [K]
      rw [Real.norm_eq_abs,abs_of_nonneg (hBd (τ w)).1]
      exact (hBd (τ w)).2)
  refine (nonnegativeTiltNegativeSupportContinuous P Y K hY hK hNeg hPos hI).congr
    (fun b _ => integral_congr_ae (Eventually.of_forall fun w => ?_))
  symm
  change discountedAt p (τ w) * Real.exp (b*Y w) =
    (match τ w with | ⊤ => 0 | (t : ℝ≥0) => Real.exp (-p*(t : ℝ) + b*(X t w+x)))
  cases hh : τ w with
  | top => simp [hh,discountedAt]
  | coe t =>
    have hf : τ w ≠ ⊤ := by rw [hh]; exact WithTop.coe_ne_top
    have hy : Y w = X t w + x := by
      have hr' : r w = t := by change (τ w).untopD 0 = t; rw [hh,WithTop.untopD_coe]
      have hv := hDef w hf
      rw [hr'] at hv
      change min 0 (X (r w) w+x) = _
      rw [hr',min_eq_right]
      linarith
    simp only [hh,hy,discountedAt,Real.exp_add]
