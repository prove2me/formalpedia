-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.stoppedInfimumReflectedOccupationSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:39:28.033735+00:00
-- url     : https://prove2.me/submissions/797c3bae-bef9-4627-9a84-e5efeb0e29f3

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_80.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceJointMeasurableInfimumReflectionVersionV1
import Theorems.hex_ac.hex_9a.Thm_Kyprianou_Ch08_StageB_probabilityClockOccupationMeasurePrePostSplitV1
import Theorems.hex_60.hex_79.Thm_Kyprianou_Ch08_StageB_normalizedDiscountedPositiveTimeProbabilityV1
import Theorems.hex_fa.hex_b4.Thm_Kyprianou_Ch08_StageB_postStopOccupationAtNormalizedDiscountClockV1
import Theorems.hex_aa.hex_87.Thm_Kyprianou_Ch08_StageB_levyRestartInfimumOccupationLIntegralFactorV1
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem upperSplitDiscountMeas (q : ℝ) : Measurable (discountedAt q : WithTop ℝ≥0 → ℝ) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0)))
  have hEq : discountedAt q = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe t => rw [if_neg (show (t : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

private theorem upperSplitDiscountUnit (q : ℝ) (hq : 0 ≤ q) (z : WithTop ℝ≥0) :
    0 ≤ discountedAt q z ∧ discountedAt q z ≤ 1 := by
  cases z with
  | top => simp [discountedAt]
  | coe t =>
    change 0 ≤ Real.exp (-q * (t : ℝ)) ∧ Real.exp (-q * (t : ℝ)) ≤ 1
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.coe_nonneg)⟩

private theorem upperSplitBdd (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = f s} := by
  have hn : IsCadlag (fun s => -f s) := by
    intro t
    obtain ⟨y, hy⟩ := (hf t).2
    exact ⟨(hf t).1.neg, ⟨-y, hy.neg⟩⟩
  obtain ⟨b, hb⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -f s) hn T
  refine ⟨-b, ?_⟩
  rintro z ⟨s, hs, rfl⟩
  have h : -f s ≤ b := hb ⟨s, hs, rfl⟩
  linarith only [h]

theorem solution
    (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (F : Filtration ℝ≥0 m) (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hXm : ∀ t, Measurable (X t)) (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ)
    (q x z : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hz : 0 ≤ z) (C : Set ℝ) (hC : MeasurableSet C)
    (hSuppSource : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → reflectAtInf X x t ω ∈ C)
    (hRestartSource : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) → ∀ t : ℝ≥0,
      reflectAtInf X x (r+t) ω = reflectAtInf (fun s w => X (r+s) w - X r w) z t ω)
    (Vz : Measure ℝ) (hVz : IsResolvent P (reflectAtInf X z) q Vz) :
    Integrable (fun ω => discountedAt q (τ ω)) P ∧
    ∃ U : Measure ℝ,
      (∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
          P {ω | (t : WithTop ℝ≥0) < τ ω ∧ reflectAtInf X x t ω ∈ B} ∂positiveTimeLebesgue) ∧
      U Set.univ < ⊤ ∧ U Cᶜ = 0 ∧
      ∀ B : Set ℝ, MeasurableSet B →
        (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
          P {ω | reflectAtInf X x t ω ∈ B} ∂positiveTimeLebesgue) =
          U B + ENNReal.ofReal (∫ ω, discountedAt q (τ ω) ∂P) * Vz B := by
  classical
  have hHmeas : Measurable (fun ω => discountedAt q (τ ω)) :=
    (upperSplitDiscountMeas q).comp hτ.measurable'
  refine ⟨(integrable_const (1 : ℝ)).mono' hHmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_),?_⟩
  · obtain ⟨hh0,hh1⟩ := upperSplitDiscountUnit q hq.le (τ ω)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hh0] using hh1
  obtain ⟨Y, hY, hYE⟩ := sourceJointMeasurableInfimumReflectionVersionV1 P X hX x hx
  obtain ⟨Ya, hYa, hYaE⟩ := sourceJointMeasurableInfimumReflectionVersionV1 P X hX z hz
  obtain ⟨ν, hνP, hν⟩ := normalizedDiscountedPositiveTimeProbabilityV1 q hq
  letI : IsProbabilityMeasure ν := hνP
  have hSupp : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Y t ω ∈ C := by
    filter_upwards [hSuppSource, hYE] with ω hg hy
    exact fun t ht => (hy t).symm ▸ hg t ht
  obtain ⟨U₁,hU₁,hSup,hPart⟩ :=
    probabilityClockOccupationMeasurePrePostSplitV1 P ν τ hτ.measurable' Y hY C hC hSupp
  let c := ENNReal.ofReal q
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let U : Measure ℝ := c⁻¹ • U₁
  have hUfin : U univ < ⊤ := by
    change c⁻¹ * U₁ univ < ⊤
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hq)) (hU₁.trans_lt ENNReal.one_lt_top)
  have hUsupp : U Cᶜ = 0 := by
    change c⁻¹ * U₁ Cᶜ = 0
    rw [hSup, mul_zero]
  have hYwhole (Y' : ℝ≥0 → Ω → ℝ) (hY' : Measurable (Function.uncurry Y'))
      (z : ℝ) (hzY : ∀ᵐ ω ∂P, ∀ t, Y' t ω = reflectAtInf X z t ω)
      (B : Set ℝ) (hB : MeasurableSet B) :
      (∫⁻ t, P {ω | Y' t ω ∈ B} ∂ν) = c *
        ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
          P {ω | reflectAtInf X z t ω ∈ B} ∂positiveTimeLebesgue := by
    have hM : Measurable (fun t => P {ω | Y' t ω ∈ B}) := measurable_measure_prodMk_left (hY' hB)
    rw [hν _ hM]
    congr 1
    apply lintegral_congr
    intro t
    apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
    apply measure_congr
    filter_upwards [hzY] with ω hω
    change (Y' t ω ∈ B) = (reflectAtInf X z t ω ∈ B)
    rw [hω t]
  have hPred (B : Set ℝ) (hB : MeasurableSet B) :
      U B = ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
        P {ω | (t : WithTop ℝ≥0) < τ ω ∧ reflectAtInf X x t ω ∈ B} ∂positiveTimeLebesgue := by
    have hMe : Measurable (fun t : ℝ≥0 => P {ω | (t : WithTop ℝ≥0) < τ ω ∧ Y t ω ∈ B}) :=
      measurable_measure_prodMk_left ((measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
        (hτ.measurable'.comp measurable_snd)).inter (hY hB))
    change c⁻¹ * U₁ B = _
    rw [(hPart B hB).1,hν _ hMe]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul]
    apply lintegral_congr
    intro t
    apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
    apply measure_congr
    filter_upwards [hYE] with ω hω
    change ((t : WithTop ℝ≥0) < τ ω ∧ Y t ω ∈ B) =
      ((t : WithTop ℝ≥0) < τ ω ∧ reflectAtInf X x t ω ∈ B)
    rw [hω t]
  refine ⟨U,hPred,hUfin,hUsupp,?_⟩
  intro B hB
  let H := fun ω => discountedAt q (τ ω)
  let r := fun ω => (τ ω).untopD 0
  let Z (t : ℝ≥0) (ω : Ω) :=
    reflectAtInf (fun s w => X (r ω+s) w - X (r ω) w) z t ω
  let d := TopologicalSpace.denseSeq ℝ≥0
  obtain ⟨E,hEm,hES⟩ := borelInfimumReflectedStateFromDenseSamplesV1 d
    (TopologicalSpace.denseRange_denseSeq _) z hz
  have hPost : ∀ᵐ ω ∂P, Measurable (fun t => Z t ω) ∧
    ∀ u : ℝ≥0, τ ω = (u : WithTop ℝ≥0) → ∀ t, Y (u+t) ω = Z t ω := by
    filter_upwards [hX.cadlag_ae,hRestartSource,hYE] with ω hc hg he
    let f (s : ℝ≥0) := X (r ω+s) ω - X (r ω) ω
    have hf (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t :=
      ((hc (r ω+t)).1.comp (continuous_const.add continuous_id).continuousWithinAt
        (fun s hs => add_le_add le_rfl (show t ≤ s from hs))).sub continuousWithinAt_const
    have hb (T : ℝ≥0) : BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = f s} := by
      obtain ⟨b,hb⟩ := upperSplitBdd (fun s => X s ω) hc (r ω+T)
      refine ⟨b - X (r ω) ω, ?_⟩
      rintro z ⟨s,hs,rfl⟩
      exact sub_le_sub_right (hb ⟨r ω+s,add_le_add le_rfl hs,rfl⟩) _
    have hEq : (fun t => Z t ω) = fun t => E (t, fun k => f (d k)) :=
      funext fun t => (hES f hf hb t).symm
    refine ⟨hEq.symm ▸ hEm.comp (measurable_id.prodMk measurable_const), ?_⟩
    intro u hu t
    have hru : r ω = u := by simp only [r, hu, WithTop.untopD_coe]
    rw [he]
    simpa only [Z,hru] using hg u hu t
  have hRestart := levyRestartInfimumOccupationLIntegralFactorV1 P F X hX hF hXm τ hτ
    H ((upperSplitDiscountMeas q).comp hτ.measurable) (fun ω => upperSplitDiscountUnit q hq.le _)
    (fun ω h => by simp [H,h,discountedAt]) ν z hz B hB
  have hPostCalc := postStopOccupationAtNormalizedDiscountClockV1 P ν q hν τ hτ.measurable'
    Y Z hY B hB hPost
  rw [hRestart] at hPostCalc
  have hFuture : (∫⁻ ω, ν {t | reflectAtInf X z t ω ∈ B} ∂P) = c * Vz B := by
    calc
      _ = ∫⁻ ω, ν {t | Ya t ω ∈ B} ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hYaE] with ω hω
        simp only [hω]
      _ = (ν.prod P) (Function.uncurry Ya ⁻¹' B) := (Measure.prod_apply_symm (hYa hB)).symm
      _ = ∫⁻ t, P {ω | Ya t ω ∈ B} ∂ν := Measure.prod_apply (hYa hB)
      _ = c * Vz B := by rw [hYwhole Ya hYa z hYaE B hB, ← hVz.2 B hB]
  rw [hFuture] at hPostCalc
  have hAll := (hPart B hB).2
  rw [hYwhole Y hY x hYE B hB, hPostCalc] at hAll
  apply (ENNReal.mul_right_inj hc0 hcT).1
  rw [hAll,mul_add]
  change _ = c * (c⁻¹ * U₁ B) + c * (ENNReal.ofReal (∫ ω, H ω ∂P) * Vz B)
  rw [ENNReal.mul_inv_cancel_left hc0 hcT]
  ac_rfl
