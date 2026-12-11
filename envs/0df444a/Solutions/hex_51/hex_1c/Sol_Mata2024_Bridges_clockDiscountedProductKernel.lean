-- Prove2me | solution 1 for Mata2024.Bridges.clockDiscountedProductKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:50:10.590025+00:00
-- url     : https://prove2.me/submissions/645f88ff-89aa-411d-b9a2-559f3d14c08a

import Theorems.hex_2a.hex_b5.Thm_Mata2024_Bridges_independentSegmentTonelli
import Theorems.hex_7e.hex_f0.Thm_Mata2024_Bridges_exponentialDiscountedKernel
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (T : Ω → ℝ)
    (hX : Measurable X) (hT : Measurable T) (hI : IndepFun T X P)
    (q r : ℝ) (hr : 0 < r) (hLaw : P.map T = expMeasure r)
    (g : ℝ≥0×U → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-q*T ω))*g ((T ω).toNNReal,X ω) ∂P) =
      ENNReal.ofReal r*(∫⁻ ω,(∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (Real.exp (-(q+r)*t))*g (t.toNNReal,X ω)) ∂P) := by
  let F (z : U×ℝ) := ENNReal.ofReal (Real.exp (-q*z.2))*g (z.2.toNNReal,z.1)
  have he (v : ℝ) : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-v*t))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hmF : Measurable F := ((he q).comp measurable_snd).mul
    (hg.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
  have H := Mata2024.Bridges.independentSegmentTonelli P T X hT hX hI (fun _ => 1) measurable_const F hmF
  simp only [one_mul] at H
  change (∫⁻ ω,F (X ω,T ω) ∂P) = _
  rw [H,hLaw]
  have hi (u : U) : (∫⁻ t,F (u,t) ∂expMeasure r) =
      ENNReal.ofReal r*(∫⁻ t in Ici (0:ℝ),ENNReal.ofReal (Real.exp (-(q+r)*t))*g (t.toNNReal,u)) :=
    Mata2024.Bridges.exponentialDiscountedKernel q r hr (fun t => g (t,u))
      (hg.comp (measurable_id.prodMk measurable_const))
  simp_rw [hi]
  let K (z : U×ℝ) := ENNReal.ofReal (Real.exp (-(q+r)*z.2))*g (z.2.toNNReal,z.1)
  have hmK : Measurable K := ((he (q+r)).comp measurable_snd).mul
    (hg.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
  have hm : Measurable (fun ω => ∫⁻ t in Ici (0:ℝ),K (X ω,t)) :=
    hmK.lintegral_prod_right'.comp hX
  exact lintegral_const_mul _ hm
