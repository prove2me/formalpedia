-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.barrierCashInLevels
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:36:21.413854+00:00
-- url     : https://prove2.me/submissions/f2729b9d-0628-4a36-b4f3-9cf37422efa0

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e9.hex_9b.Thm_Renaud2019_Parisian_Bridges_recordCashInverseIntegral
import Theorems.hex_a0.hex_1b.Thm_Renaud2019_Parisian_Bridges_recordClockJointMeasurable
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Theorems.hex_39.hex_bb.Thm_Renaud2019_Parisian_Bridges_occupationDiscountOrder
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q x b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hxb : x ≤ b)
    (hP : IsParisianPolicy L x (barrierStrategy L x b)) :
    let K (y : ℝ) := ∫⁻ ω,
      let T := firstUp L 0 y ω
      if T < ⊤ then ENNReal.ofReal
        (Real.exp (-q*T.toReal-p*(negativeOccupation
          (riskProcess L x (barrierStrategy L x b)) T.toNNReal ω).toReal))
      else 0 ∂P
    AntitoneOn K (Ici 0) ∧ occupationPolicyValue L p q x (barrierStrategy L x b) =
      ∫⁻ y in Ioi (0 : ℝ), K (b-x+y) := by
  let D := barrierStrategy L x b
  let U := riskProcess L x D
  let K (y : ℝ) := ∫⁻ ω,
    let T := firstUp L 0 y ω
    if T < ⊤ then ENNReal.ofReal
      (Real.exp (-q*T.toReal-p*(negativeOccupation U T.toNNReal ω).toReal)) else 0 ∂P
  change AntitoneOn K (Ici 0) ∧ occupationPolicyValue L p q x D =
      ∫⁻ y in Ioi (0 : ℝ), K (b-x+y)
  constructor
  · intro a ha c hc hac
    apply lintegral_mono
    intro ω
    have H : firstUp L 0 a ω ≤ firstUp L 0 c ω := by
      have ha' : 0 ≤ a := ha
      have hc' : 0 ≤ c := hc
      simp only [firstUp,if_pos ha',if_pos hc',sub_zero,twoSidedExitUpTimeCorrected]
      exact le_iInf fun t => le_iInf fun h =>
        iInf_le_of_le t (iInf_le_of_le (hac.trans_lt h) le_rfl)
    by_cases h : firstUp L 0 c ω < ⊤
    · simp only [h, H.trans_lt h,if_true]
      let s := (firstUp L 0 a ω).toNNReal
      let t := (firstUp L 0 c ω).toNNReal
      have hs : (s:ℝ≥0∞) = firstUp L 0 a ω := ENNReal.coe_toNNReal (H.trans_lt h).ne
      have ht : (t:ℝ≥0∞) = firstUp L 0 c ω := ENNReal.coe_toNNReal h.ne
      have hst : s ≤ t := ENNReal.coe_le_coe.mp (by rwa [hs,ht])
      simpa only [s,t,ENNReal.coe_toNNReal_eq_toReal] using
        Bridges.occupationDiscountOrder U U ω p q hp hq s t hst (fun _ _ => le_rfl)
    · simp [h]
  · have hOcc := (Bridges.occupationCashMeasurable L D x hP).1
    let τ (z : ℝ × Ω) := firstUp L 0 (max 0 (b-x+z.1)) z.2
    have hτ : Measurable τ := (Bridges.recordClockJointMeasurable L).2.comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd)
    let w (ω : Ω) (r : ℝ) := ENNReal.ofReal (Real.exp
      (-q*r-p*(negativeOccupation U r.toNNReal ω).toReal))
    have hW (ω : Ω) : Measurable (w ω) := by
      have hI : Measurable (fun r : ℝ => (negativeOccupation U r.toNNReal ω).toReal) :=
        (hOcc.comp (measurable_real_toNNReal.prodMk measurable_const)).ennreal_toReal
      exact (((measurable_const.mul measurable_id).sub (measurable_const.mul hI)).exp).ennreal_ofReal
    let f (z : ℝ × Ω) := if τ z < ⊤ then w z.2 (τ z).toReal else 0
    have hf : Measurable f := by
      have hI : Measurable (fun z : ℝ × Ω => (negativeOccupation U (τ z).toReal.toNNReal z.2).toReal) :=
        (hOcc.comp ((measurable_real_toNNReal.comp hτ.ennreal_toReal).prodMk measurable_snd)).ennreal_toReal
      exact Measurable.ite (measurableSet_lt hτ measurable_const)
        (((measurable_const.mul hτ.ennreal_toReal).sub (measurable_const.mul hI)).exp).ennreal_ofReal
        measurable_const
    have hτ' (y : ℝ) (hy : 0 < y) (ω : Ω) : τ (y,ω) = firstUp L 0 (b-x+y) ω := by
      simp [τ,max_eq_right (by linarith : 0 ≤ b-x+y)]
    have hShift (ω : Ω) : (∫⁻ r in Ici (0:ℝ), w ω r ∂dividendMeasure D ω) =
        ∫⁻ y in Ioi (0 : ℝ), f (y,ω) := by
      rw [Bridges.recordCashInverseIntegral L x b hxb ω (w ω) (hW ω)]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [f,hτ' y hy ω]
    unfold occupationPolicyValue
    change (∫⁻ ω, ∫⁻ r in Ici (0:ℝ), w ω r ∂dividendMeasure D ω ∂P) = _
    simp_rw [hShift]
    letI : IsProbabilityMeasure P := L.isProbability
    rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioi (0:ℝ))) (f := fun ω y => f (y,ω))
      (hf.comp measurable_swap).aemeasurable]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    apply lintegral_congr
    intro ω
    simp only [f,hτ' y hy ω,w,K,ENNReal.toNNReal_toReal_eq]
