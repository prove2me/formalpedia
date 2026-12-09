-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveScaleHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:19:54.802617+00:00
-- url     : https://prove2.me/submissions/d1abd880-8037-4b43-8008-513884953f08

import Theorems.hex_71.hex_7c.Thm_Renaud2019_Parisian_Bridges_riskRootScaleDomain
import Theorems.hex_ae.hex_7f.Thm_Renaud2019_Parisian_Bridges_expWeightedScalePrimitive
import Theorems.hex_1d.hex_6e.Thm_Renaud2019_Parisian_Bridges_scalePrimitiveGeneratorOfDomain
import Theorems.hex_4e.hex_ed.Thm_Renaud2019_Parisian_Bridges_causalScaleConvolutionOfPrimitive
import Theorems.hex_13.hex_f2.Thm_Renaud2019_Parisian_Bridges_parisianScaleHarmonicOfPrimitive
import Theorems.hex_73.hex_23.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_nonnegative_discount
import Mathlib.Analysis.Calculus.Deriv.Mul
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

open Renaud2019.Parisian Renaud2019.Parisian.Bridges

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hθ : 0 ≤ phi L (p+q)) (hψ : L.ψ (phi L (p+q)) = p+q)
    (hW1 : ContDiffOn ℝ 1 W (Ioi 0)) :
    let Z := parisianScale L p q W
    ∀ x > 0, L.GeneratorIntegrable Z x ∧ L.generator Z x = q*Z x := by
  dsimp only
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let E (y : ℝ) := Real.exp (θ*y)
  have he (y : ℝ) : HasDerivAt E (θ*E y) y := by
    simpa [E, mul_comm (Real.exp _) θ] using (((hasDerivAt_id y).const_mul θ).exp)
  have hEc : Continuous E := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hW0 : 0 < L.σ → W 0 = 0 := by
    intro hσ
    exact unbounded_scale_zero_origin_nonnegative_discount L
      (fun h => hσ.ne' h.1) q hq W hW
  have hDom := riskRootScaleDomain L hL q hq
  have hU := scalePrimitiveGeneratorOfDomain L q (phi L q) hpositiveRoot.le
    (fun t ht => (hDom.2 t (hpositiveRoot.le.trans ht.le)).1 ht) W hW0 hW hW1
  have hC (s : ℝ) (hs : 0 < s) :=
    (causalScaleConvolutionOfPrimitive L q W hW hW1 hW0 hU E
      (fun y => θ*E y) hEc.measurable (fun y _ => (Real.exp_pos _).le)
      (fun y _ => he y) (continuous_const.mul hEc).continuousOn s hs).2
  have hZG := parisianScaleHarmonicOfPrimitive L p q W hW hW1 hθ hψ
    (expWeightedScalePrimitive L p q W hW hψ) hU hC
  intro x hx
  obtain ⟨hi,he⟩ := hZG x hx
  exact ⟨hi,sub_eq_zero.mp he⟩
