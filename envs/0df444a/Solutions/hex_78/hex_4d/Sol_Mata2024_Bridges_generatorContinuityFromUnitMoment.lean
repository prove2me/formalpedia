-- Prove2me | solution 1 for Mata2024.Bridges.generatorContinuityFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:00:41.642024+00:00
-- url     : https://prove2.me/submissions/c2dcdd06-7124-4d66-9fa8-86ca7e140b48

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_1f.hex_1d.Thm_Noba2021_Bridges_jumpIntegralContinuityFromEnvelope
import Theorems.hex_dc.hex_97.Thm_Noba2021_Bridges_uniformQuadraticJumpRemainder
import Theorems.hex_d6.hex_89.Thm_Noba2021_Bridges_localDensityIncrementBound
import Theorems.hex_7c.hex_26.Thm_Noba2021_Bridges_smallJumpVariationCriterion
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Noba2021.Model P F)
    (hM : Integrable (M.X 1) P) (f d e : ℝ → ℝ) (h : Noba2021.Cline1 f d)
    (h2 : ¬ Noba2021.BV M → Noba2021.Cline2 f d e) :
    (Noba2021.BV M → ContinuousOn (fun x => ∫ z, f (x+z)-f x ∂M.ν) (Ioi 0)) ∧
      (¬ Noba2021.BV M → ContinuousOn (fun x => ∫ z, Noba2021.jumpIntegrand f d x z ∂M.ν) (Ioi 0)) := by
  have hn : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
  have hlarge : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr
        (Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F M hM)⟩
  have hm (r : ℝ) : MeasurableSet {z : ℝ | |z| < r} := measurableSet_lt measurable_abs measurable_const
  constructor
  · intro hb
    have hc : ContinuousOn (fun x => ∫ z, jumpIntegrand f (fun _ => 0) x z ∂M.ν) (Ioi 0) :=
      Noba2021.Bridges.jumpIntegralContinuityFromEnvelope M.ν hn f d (fun _ => 0)
        (fun z => |z|) h continuous_const.continuousOn
        (fun _ _ => ⟨1,0,zero_lt_one,fun _ _ => by simp⟩) hlarge (by
          intro x₀ hx₀
          obtain ⟨ε,C,hε,hC,hLip⟩ :=
            Noba2021.Bridges.localDensityIncrementBound f d h.2.1 x₀ hx₀
          let r := min 1 (ε/3)
          have hr : 0 < r := lt_min zero_lt_one (by positivity)
          have hre : r ≤ ε/3 := min_le_right _ _
          have hr1 : r ≤ 1 := min_le_left _ _
          have hg := (Noba2021.Bridges.smallJumpVariationCriterion M.ν hn).mp hb.2
          have hg' : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | |z| < r} M.ν := by
            refine hg.restrict.congr ?_
            filter_upwards [ae_restrict_mem (hm r)] with z hz
            exact min_eq_right (hz.le.trans hr1)
          refine ⟨r,C,hr,hC,hg',?_⟩
          intro x z hx hz
          have hh := abs_lt.mp hx
          have hj := abs_lt.mp hz
          have hx' : x ∈ Ioo (x₀-ε) (x₀+ε) := ⟨by linarith [hh.1],by linarith [hh.2]⟩
          have hz' : x+z ∈ Ioo (x₀-ε) (x₀+ε) :=
            ⟨by linarith [hh.1,hj.1],by linarith [hh.2,hj.2]⟩
          simpa [jumpIntegrand] using hLip x (x+z) hx' hz')
    simpa [jumpIntegrand] using hc
  · intro hb
    have hC := h2 hb
    refine Noba2021.Bridges.jumpIntegralContinuityFromEnvelope M.ν hn f d d
      (fun z => z^2) h hC.2.1 h.2.1.2.1 hlarge ?_
    intro x₀ hx₀
    obtain ⟨r,C,hr,hr1,hC0,hb⟩ := Noba2021.Bridges.uniformQuadraticJumpRemainder f d e hC x₀ hx₀
    have hmin : Integrable (fun z : ℝ => min 1 (z^2)) M.ν :=
      ⟨(show Measurable (fun z : ℝ => min 1 (z^2)) by fun_prop).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
          (fun z => le_min zero_le_one (sq_nonneg z)))).mpr hn.2⟩
    refine ⟨r,C,hr,hC0,?_ ,hb⟩
    refine hmin.restrict.congr ?_
    filter_upwards [ae_restrict_mem (hm r)] with z hz
    have hz' := abs_lt.mp (hz.trans_le hr1)
    exact min_eq_right (by nlinarith [hz'.1,hz'.2])
