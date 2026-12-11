-- Prove2me | solution 1 for Mata2024.Bridges.clockSignedReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:41.749991+00:00
-- url     : https://prove2.me/submissions/78c459db-3b9d-449d-b2e5-c787b74d3b43

import Theorems.hex_51.hex_1c.Thm_Mata2024_Bridges_clockDiscountedProductKernel
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (T : Ω → ℝ≥0)
    (hX : Measurable X) (hT : Measurable T) (hI : IndepFun T X P)
    (q r : ℝ) (hr : 0 < r) (hLaw : P.map (fun ω => (T ω:ℝ)) = expMeasure r)
    (Y : ℝ≥0 → Ω → ℝ) (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = g (t,X ω)) :
    ((∫⁻ ω, ENNReal.ofReal (Real.exp (-q*(T ω:ℝ))*Y (T ω) ω) ∂P) : EReal) -
      ((∫⁻ ω, ENNReal.ofReal (-(Real.exp (-q*(T ω:ℝ))*Y (T ω) ω)) ∂P) : EReal) =
    (r : EReal)*(((∫⁻ ω, (∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (Real.exp (-(q+r)*t)*Y t.toNNReal ω)) ∂P) : EReal) -
      ((∫⁻ ω, (∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (-(Real.exp (-(q+r)*t)*Y t.toNNReal ω))) ∂P) : EReal)) := by
  let R (ω : Ω) : ℝ := T ω
  have hmR : Measurable R := measurable_coe_nnreal_real.comp hT
  have hIR : IndepFun R X P := hI.comp measurable_coe_nnreal_real measurable_id
  have H (V : ℝ≥0 → Ω → ℝ) (v : ℝ≥0×U → ℝ) (hv : Measurable v)
      (hV : ∀ᵐ ω ∂P, ∀ t, V t ω = v (t,X ω)) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-q*(T ω:ℝ))*V (T ω) ω) ∂P) =
      ENNReal.ofReal r*(∫⁻ ω, (∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (Real.exp (-(q+r)*t)*V t.toNNReal ω)) ∂P) := by
    have H₀ := Mata2024.Bridges.clockDiscountedProductKernel P X R hX hmR hIR q r hr hLaw
      (fun z => ENNReal.ofReal (v z)) (ENNReal.measurable_ofReal.comp hv)
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-q*R ω))*ENNReal.ofReal (v ((R ω).toNNReal,X ω)) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hV] with ω h
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _),h (T ω)]
        simp [R]
      _ = _ := H₀.trans (congrArg (fun n => ENNReal.ofReal r*n) (lintegral_congr_ae
        (hV.mono (fun ω h => setLIntegral_congr_fun measurableSet_Ici (fun t _ => by
          rw [ENNReal.ofReal_mul (Real.exp_nonneg _),h t.toNNReal])))))
  have hp := H Y g hg he
  have hn := H (fun t ω => -Y t ω) (fun z => -g z) hg.neg
    (he.mono (fun ω h t => congrArg Neg.neg (h t)))
  simp only [mul_neg] at hn
  rw [hp,hn,EReal.coe_ennreal_mul,EReal.coe_ennreal_mul,EReal.coe_ennreal_ofReal,
    max_eq_left hr.le,EReal.mul_sub_of_nonneg_of_ne_top
      (show 0 ≤ (r:EReal) by exact_mod_cast hr.le) (EReal.coe_ne_top r)]
