-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.commonCountApproxProportional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:59:14.847466+00:00
-- url     : https://prove2.me/submissions/a36191da-c2f4-40df-a7dc-12b8400471d8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Common count approximants at two horizons determine the same deterministic ratio. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U V Y Z : Ω → ℝ)
    (hU : Integrable U P) (hV : Integrable V P)
    (hY : Integrable Y P) (hZ : Integrable Z P)
    (ha : 0 < ∫ w, U w ∂P)
    (hb : 0 < ∫ w, V w ∂P)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, ∃ N M : Ω → ℝ,
      Integrable N P ∧ Integrable M P ∧
      (∀ᵐ w ∂P, 0 ≤ a * M w ∧ 0 ≤ b * M w) ∧
      (∫ w, |a * N w - U w| ∂P) < ε ∧
      (∫ w, |b * N w - V w| ∂P) < ε ∧
      (∫ w, |a * M w - Y w| ∂P) < ε ∧
      (∫ w, |b * M w - Z w| ∂P) < ε) :
    ∀ᵐ w ∂P, Z w = ((∫ w, V w ∂P) / (∫ w, U w ∂P)) * Y w := by
  let A := ∫ w, U w ∂P
  let B := ∫ w, V w ∂P
  let D := fun w => B * Y w - A * Z w
  have hD : Integrable D P := (hY.const_mul B).sub (hZ.const_mul A)
  have hA : 0 < A := ha
  have hB : 0 < B := hb
  have hbound (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) :
      (∫ w, |D w| ∂P) ≤ ε * (A+B+ (∫ w, |Y w| ∂P) + (∫ w, |Z w| ∂P) + 2) := by
    obtain ⟨a,b,N,M,hN,hM,hn,h1,h2,h3,h4⟩ := happrox ε he
    let p := ∫ w, a * N w ∂P
    let q := ∫ w, b * N w ∂P
    have hp : |p-A| ≤ ε := by
      have h := norm_integral_le_integral_norm (f := fun w => a*N w-U w) (μ := P)
      simp only [Real.norm_eq_abs] at h
      rw [integral_sub (hN.const_mul a) hU] at h
      exact h.trans h1.le
    have hq : |q-B| ≤ ε := by
      have h := norm_integral_le_integral_norm (f := fun w => b*N w-V w) (μ := P)
      simp only [Real.norm_eq_abs] at h
      rw [integral_sub (hN.const_mul b) hV] at h
      exact h.trans h2.le
    have hcancel (w : Ω) : q*(a*M w) = p*(b*M w) := by
      dsimp [p,q]
      rw [integral_const_mul, integral_const_mul]
      ring
    have hYm : (∫ w, a*M w ∂P) ≤ (∫ w, |Y w| ∂P)+ε := by
      calc
        _ = (∫ w, (a*M w-Y w) + Y w ∂P) := by congr 1; ext w; ring
        _ = (∫ w, a*M w-Y w ∂P) + ∫ w, Y w ∂P :=
          integral_add ((hM.const_mul a).sub hY) hY
        _ ≤ _ := by
          have hh := norm_integral_le_integral_norm (f := fun w => a*M w-Y w) (μ := P)
          have hy := norm_integral_le_integral_norm (f := Y) (μ := P)
          simp only [Real.norm_eq_abs] at hh hy
          linarith [le_abs_self (∫ w, a*M w-Y w ∂P), le_abs_self (∫ w, Y w ∂P)]
    have hZm : (∫ w, b*M w ∂P) ≤ (∫ w, |Z w| ∂P)+ε := by
      calc
        _ = (∫ w, (b*M w-Z w) + Z w ∂P) := by congr 1; ext w; ring
        _ = (∫ w, b*M w-Z w ∂P) + ∫ w, Z w ∂P :=
          integral_add ((hM.const_mul b).sub hZ) hZ
        _ ≤ _ := by
          have hh := norm_integral_le_integral_norm (f := fun w => b*M w-Z w) (μ := P)
          have hz := norm_integral_le_integral_norm (f := Z) (μ := P)
          simp only [Real.norm_eq_abs] at hh hz
          linarith [le_abs_self (∫ w, b*M w-Z w ∂P), le_abs_self (∫ w, Z w ∂P)]
    have hI1 : Integrable (fun w => B*|a*M w-Y w|) P := ((hM.const_mul a).sub hY).abs.const_mul B
    have hI2 : Integrable (fun w => A*|b*M w-Z w|) P := ((hM.const_mul b).sub hZ).abs.const_mul A
    have hI3 := (hM.const_mul a).const_mul ε
    have hI4 := (hM.const_mul b).const_mul ε
    have habs4 (x y z v : ℝ) : |x+y+z+v| ≤ |x|+|y|+|z|+|v| := by
      linarith [abs_add_le (x+y+z) v, abs_add_le (x+y) z, abs_add_le x y]
    have hi : (∫ w, |D w| ∂P) ≤ ∫ w,
        B*|a*M w-Y w|+A*|b*M w-Z w|+ε*(a*M w)+ε*(b*M w) ∂P := by
      apply integral_mono_ae hD.abs (((hI1.add hI2).add hI3).add hI4)
      filter_upwards [hn] with w hw
      have heq : D w = B*(Y w-a*M w) + A*(b*M w-Z w) +
          (B-q)*(a*M w) + (p-A)*(b*M w) := by
        dsimp [D]
        linarith only [hcancel w]
      rw [heq]
      calc
        _ ≤ |B*(Y w-a*M w)|+|A*(b*M w-Z w)|+
          |(B-q)*(a*M w)|+|(p-A)*(b*M w)| :=
          habs4 _ _ _ _
        _ ≤ _ := by
          simp only [abs_mul,abs_of_nonneg hA.le,abs_of_nonneg hB.le,
            abs_of_nonneg hw.1,abs_of_nonneg hw.2,abs_sub_comm (Y w) (a*M w),
            abs_sub_comm B q]
          have hqM := mul_le_mul_of_nonneg_right hq hw.1
          have hpM := mul_le_mul_of_nonneg_right hp hw.2
          simp only [Pi.add_apply]
          linarith
    have hj := integral_add ((hI1.add hI2).add hI3) hI4
    simp only [Pi.add_apply] at hj
    rw [hj] at hi
    have hk := integral_add (hI1.add hI2) hI3
    simp only [Pi.add_apply] at hk
    rw [hk, integral_add hI1 hI2] at hi
    simp only [integral_const_mul] at hi hYm hZm
    calc
      _ ≤ _ := hi
      _ ≤ B*ε + A*ε + ε*((∫ w, |Y w| ∂P)+ε) + ε*((∫ w, |Z w| ∂P)+ε) := by gcongr
      _ ≤ _ := by nlinarith
  have hzero : (∫ w, |D w| ∂P) = 0 := by
    apply le_antisymm _ (integral_nonneg fun w => abs_nonneg _)
    let K := A+B+ (∫ w, |Y w| ∂P) + (∫ w, |Z w| ∂P) + 2
    by_contra! hpos
    let ε := min 1 ((∫ w, |D w| ∂P)/(2*(|K|+1)))
    have he : 0 < ε := lt_min (by norm_num) (div_pos hpos (by positivity))
    have hle := hbound ε he (min_le_left _ _)
    have hx := min_le_right (1:ℝ) ((∫ w, |D w| ∂P)/(2*(|K|+1)))
    have hh : ε * (2*(|K|+1)) ≤ ∫ w, |D w| ∂P :=
      (le_div_iff₀ (by positivity)).mp hx
    change (∫ w, |D w| ∂P) ≤ ε*K at hle
    nlinarith [le_abs_self K]
  have hz : (fun w => |D w|) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w => abs_nonneg (D w)) hD.abs).mp hzero
  filter_upwards [hz] with w hw
  have he : B*Y w-A*Z w = 0 := abs_eq_zero.mp hw
  change Z w = (B/A)*Y w
  field_simp
  nlinarith
