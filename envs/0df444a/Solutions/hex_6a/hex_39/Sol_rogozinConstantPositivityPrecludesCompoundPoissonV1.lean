-- Prove2me | solution 1 for rogozinConstantPositivityPrecludesCompoundPoissonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:21:26.289352+00:00
-- url     : https://prove2.me/submissions/c638e76b-61fd-4720-85dc-2e0c32e4422c

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

/-- A zero-drift compound Poisson process cannot have a fixed nontrivial
weak positive probability at every positive time. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (rho : ℝ) (hRho : 0 < rho ∧ rho < 1)
    (hPos : ∀ t : NNReal, 0 < t →
      P {w | 0 ≤ X t w} = ENNReal.ofReal rho) :
    ¬ IsCompoundPoissonProcess P X := by
  rintro (hz | ⟨rate,N,Y,hRate,hN,hY,hPois,hRep,_⟩)
  · have he : {w | 0 ≤ X 1 w} =ᵐ[P] (univ : Set Ω) := by
      filter_upwards [hz] with w hw
      change (0 ≤ X 1 w) = True
      simp [hw 1]
    have hx := hPos 1 (by norm_num)
    rw [measure_congr he, measure_univ] at hx
    have := congrArg ENNReal.toReal hx
    exact hRho.2.ne (by simpa [ENNReal.toReal_ofReal hRho.1.le] using this.symm)
  · let c : ℝ := -(Real.log rho) / (2 * (rate:ℝ))
    have hlog : Real.log rho < 0 := Real.log_neg hRho.1 hRho.2
    have hRateR : 0 < (rate:ℝ) := by exact_mod_cast hRate
    have hc : 0 < c := div_pos (by linarith) (by positivity)
    let t := c.toNNReal
    have ht : 0 < t := Real.toNNReal_pos.mpr hc
    have htr : (t:ℝ) = c := by
      change (c.toNNReal:ℝ) = c
      rw [Real.toNNReal_of_nonneg hc.le]; rfl
    have hN0 : P {w | N t w = 0} ≤ P {w | 0 ≤ X t w} := by
      apply measure_mono_ae
      filter_upwards [hRep] with w hw
      change N t w = 0 → 0 ≤ X t w
      intro hn
      rw [hw t, hn]
      simp
    rw [hPos t ht,hPois t 0] at hN0
    have hp0 : ProbabilityTheory.poissonMeasure (rate*t) ({0}:Set ℕ) =
        ENNReal.ofReal (Real.exp (-((rate*t:NNReal):ℝ))) := by
      first
      | simp [ProbabilityTheory.poissonMeasure_apply_singleton]
      | simp [ProbabilityTheory.poissonMeasure_singleton]
      | simp [ProbabilityTheory.poissonMeasure_apply]
    rw [hp0] at hN0
    have hbad := (ENNReal.ofReal_le_ofReal_iff hRho.1.le).mp hN0
    have hEq : -((rate*t:NNReal):ℝ) = Real.log rho / 2 := by
      rw [NNReal.coe_mul,htr]
      unfold c
      field_simp [hRateR.ne']
      <;> ring
    rw [hEq] at hbad
    have he : rho < Real.exp (Real.log rho/2) := calc
      _ = Real.exp (Real.log rho) := (Real.exp_log hRho.1).symm
      _ < _ := Real.exp_lt_exp.mpr (by linarith)
    exact he.not_ge hbad
