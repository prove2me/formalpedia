-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actualScalePrimitiveJumpDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:55:30.473326+00:00
-- url     : https://prove2.me/submissions/96b3507e-8fb8-43dc-b6ef-878285a5b684

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Theorems.hex_f2.hex_97.Thm_Noba2018_Periodic_Bridges_primitiveJumpDifferentiateOfLocalLipschitz
import Theorems.hex_ec.hex_d9.Thm_Noba2018_Periodic_Bridges_primitiveJumpLipschitzBand
import Theorems.hex_ae.hex_18.Thm_Noba2018_Periodic_Bridges_scalePrimitiveLipschitzOnIic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hν : L.ν ≪ volume) (A : ℝ → ℝ)
    (hA0 : ∀ t < 0, A t = 0) (hAm : Monotone A) (hn : ∀ t, 0 ≤ A t)
    (hAC : ContinuousOn A (Ici 0)) (hA2 : ContDiffOn ℝ 2 A (Ioi 0))
    (hU0 : ∀ t < 0, Wbar A t = 0) (hU : Continuous (Wbar A))
    (hU2 : ContDiffOn ℝ 2 (Wbar A) (Ioi 0))
    (hUD : ∀ t ≠ 0, HasDerivAt (Wbar A) (A t) t) (x : ℝ) (hx : 0 < x) :
    L.GeneratorIntegrable A x ∧
    HasDerivAt (fun t => ∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand (Wbar A) t z ∂L.ν)
      (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand A x z ∂L.ν) x := by
  let U := Wbar A
  let ν := L.ν.restrict (Iio (0 : ℝ))
  let l := x/2
  let u := x+1
  let δ := min (l/2) (1/2)
  have hl : 0 < l := half_pos hx
  have hlx : l < x := half_lt_self hx
  have hxu : x < u := by dsimp [u]; linarith
  have hlu := (hlx.trans hxu).le
  have hxS : x ∈ Icc l u := ⟨hlx.le,hxu.le⟩
  have hδ : 0 < δ := lt_min (half_pos hl) (by norm_num)
  have hδl : δ < l := (min_le_left _ _).trans_lt (half_lt_self hl)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hA1 (t : ℝ) (ht : 0 < t) : HasDerivAt A (deriv A t) t :=
    (((hA2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn_one t ht).differentiableAt
      (Ioi_mem_nhds ht)).hasDerivAt
  have hAc := hA2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hAc.mono (show Icc l u ⊆ Ioi 0 from fun _ ht => hl.trans_le ht.1))
  let N := Real.toNNReal (max 0 M)
  have hAL : LipschitzOnWith N A (Icc l u) := by
    refine (convex_Icc l u).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hA1 t (hl.trans_le ht.1)).hasDerivWithinAt) ?_
    intro t ht
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    have hN0 : (N : ℝ) = max 0 M := Real.coe_toNNReal _ (le_max_left _ _)
    rw [hN0]
    exact (hM t ht).trans (le_max_right _ _)
  obtain ⟨C₀,hC₀,hE₀⟩ := generator_integrand_negative_compact_envelope A hA0 hAC
    l u hl hlu (hA2.of_le (by norm_num)) 2 (Or.inr rfl) (fun _ => hA2)
  obtain ⟨C,hC,hLip⟩ := Noba2018.Periodic.Bridges.primitiveJumpLipschitzBand A U l u δ C₀
    hl hlu hδ hδl hδ1 hC₀ (Real.toNNReal (A u)) N
    (Noba2018.Periodic.Bridges.scalePrimitiveLipschitzOnIic A hAm hn u) hAL
    (fun t ht => hUD t ht.ne') hA1
    (by simpa only [sq_abs] using hE₀)
  obtain ⟨D,hD,hEnv⟩ := generator_integrand_negative_compact_envelope U hU0 hU.continuousOn
    l u hl hlu (hU2.of_le (by norm_num)) 2 (Or.inr rfl) (fun _ => hU2)
  have hq : Integrable (fun z : ℝ => min 1 (z^2)) L.ν := by
    refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 L.ν_integrable⟩
    intro z
    positivity
  have hNeg : ∀ᵐ z ∂ν, z < 0 := ae_restrict_mem measurableSet_Iio
  have hJu : Integrable (SpectrallyNegativeLevy.generatorIntegrand U x) ν := by
    apply (hq.integrableOn.const_mul D).mono'
    · have hI : Measurable ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
        (show Measurable (1 : ℝ → ℝ) from measurable_const).indicator measurableSet_Ioo
      exact (((hU.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).sub
        ((measurable_const.mul measurable_id).mul hI)).aestronglyMeasurable
    · exact hNeg.mono fun z hz => by simpa only [sq_abs] using hEnv x hxS z hz
  have hatom : ν {-x} = 0 := by
    apply le_antisymm _ bot_le
    exact (Measure.restrict_le_self (s := Iio (0:ℝ)) (μ := L.ν) {-x}).trans
      (show L.ν {-x} ≤ 0 from le_of_eq (hν (by simp)))
  exact Noba2018.Periodic.Bridges.primitiveJumpDifferentiateOfLocalLipschitz ν U A hU.measurable
    hAm.measurable hUD x hx (hA1 x hx) hatom (Icc l u) (Icc_mem_nhds hlx hxu)
    (fun z => C*min 1 (z^2)) (hq.integrableOn.const_mul C) (hNeg.mono hLip) hJu
