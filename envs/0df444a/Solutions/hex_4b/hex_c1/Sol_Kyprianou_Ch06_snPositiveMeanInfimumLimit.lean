-- Prove2me | solution 1 for Kyprianou.Ch06.snPositiveMeanInfimumLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:58:03.049153+00:00
-- url     : https://prove2.me/submissions/622db5e1-bef8-4387-a737-40a45d729877

import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
import Theorems.hex_8b.hex_cf.Thm_Kyprianou_Ch06_convexLaplaceExponentInfimumSlope
import Theorems.hex_ac.hex_a1.Thm_Kyprianou_Ch04_nonSingularInfimumTransform
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06 AvramDividend.Classical
set_option autoImplicit false

/-- Positive finite mean identifies the perpetual infimum transform's limiting coefficient. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F)
    (mu : ℝ) (hMean : Integrable (L.X 1) P ∧
      (∫ w, L.X 1 w ∂P) = mu ∧ 0 < mu) :
    (sInf ((fun q : ℝ => L.ψ q / q) '' Ioi 0) = mu) ∧
    (∀ q : ℝ, 0 < q → 0 < L.ψ q) ∧
    ∀ beta : ℝ, 0 < beta →
      Tendsto (fun t : NNReal => ∫ w,
        Real.exp (beta * sInf ((fun s : NNReal => L.X s w) '' Iic t)) ∂P)
        atTop (nhds (mu * beta / L.ψ beta)) := by
  have hmgf := finiteMeanRightMGFSlope P (L.X 1) hMean.1
    (by simpa using (L.laplace 1 1 zero_le_one).1)
  rw [hMean.2.1] at hmgf
  have heq (q : ℝ) (hq : 0 ≤ q) :
      (∫ w, Real.exp (q * L.X 1 w) ∂P) = Real.exp (L.ψ q) := by
    simpa [SpectrallyNegativeLevy.ψ] using (L.laplace 1 q hq).2
  have hzero : L.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hcv := levy_laplace_exponent_convexOn_nonnegative L
  obtain ⟨hl,hs⟩ := convexLaplaceExponentInfimumSlope L.ψ
    (fun q => ∫ w, Real.exp (q * L.X 1 w) ∂P) mu hzero heq hcv hmgf
  have hBdd : BddBelow ((fun q : ℝ => L.ψ q/q) '' Ioi 0) := by
    have hderiv : HasDerivWithinAt L.ψ mu (Ioi 0) 0 := by
      apply (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mpr
      convert hl using 1
      funext q
      simp [slope_def_field,hzero]
    refine ⟨mu,?_⟩
    rintro z ⟨q,hq,hqz⟩
    rw [← hqz]
    have h := hcv.le_slope_of_hasDerivWithinAt_Ioi
      (show (0:ℝ) ∈ Ici 0 by simp) (show q ∈ Ici 0 from (show 0 < q from hq).le)
      hq hderiv
    simpa [slope_def_field,hzero] using h
  have hpos (q : ℝ) (hq : 0 < q) : 0 < L.ψ q := by
    have h := csInf_le hBdd (show L.ψ q/q ∈ (fun q : ℝ => L.ψ q/q) '' Ioi 0
      from ⟨q,hq,rfl⟩)
    rw [hs] at h
    exact (div_pos_iff.mp (hMean.2.2.trans_le h)).resolve_right (fun he => not_lt_of_ge hq.le he.2) |>.1
  have hNot : ¬ (∀ᵐ w ∂P, Antitone (fun t : NNReal => L.X t w)) := by
    intro h
    have he := (integral_nonpos_of_ae (show ∀ᵐ w ∂P, L.X 1 w ≤ 0 by
      filter_upwards [h] with w hw
      have hz := hw (show (0:NNReal) ≤ 1 from zero_le)
      change L.X 1 w ≤ L.X 0 w at hz
      rw [L.X_zero] at hz
      exact hz) : (∫ w, L.X 1 w ∂P) ≤ 0)
    linarith [hMean.2.1,hMean.2.2]
  refine ⟨hs,hpos,fun beta hb => ?_⟩
  have h := Kyprianou.Ch04.nonSingularInfimumTransform P F L hNot beta hb (hpos beta hb).ne'
  rw [hs,max_eq_right hMean.2.2.le] at h
  exact h
