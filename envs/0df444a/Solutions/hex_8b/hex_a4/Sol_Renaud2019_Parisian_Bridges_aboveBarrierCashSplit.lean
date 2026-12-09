-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.aboveBarrierCashSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:22:05.106575+00:00
-- url     : https://prove2.me/submissions/7fcda134-93f8-4462-bd47-0941b01fe5aa

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_19.hex_6b.Thm_Renaud2019_Parisian_Bridges_initialShiftStieltjes
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An initial reserve at or above the barrier adds exactly the immediate
funded cash, while the subsequent occupation clock and cash are unchanged. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q b x : ℝ) (hbx : b ≤ x)
    (hx : IsDividendStrategy 𝓕 (barrierStrategy L x b))
    (hb : IsDividendStrategy 𝓕 (barrierStrategy L b b)) :
    occupationPolicyValue L p q x (barrierStrategy L x b) =
      ENNReal.ofReal (x-b) + occupationPolicyValue L p q b (barrierStrategy L b b) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let E := barrierStrategy L x b
  let D := barrierStrategy L b b
  let c := x-b
  have hc : 0 ≤ c := sub_nonneg.mpr hbx
  have hShift (s : ℝ≥0) (hs : 0 < s) (ω : Ω) : E s ω = c+D s ω := by
    have H := runningSup_eq_rawSup_nonneg L s ω
    simp only [E,D,barrierStrategy,if_neg hs.ne',←H.1,sub_self,zero_add]
    rw [max_eq_right H.2,max_eq_right (add_nonneg hc H.2)]
  have hμ (ω : Ω) : dividendMeasure E ω = dividendMeasure D ω +
      ENNReal.ofReal c • Measure.dirac (0 : ℝ) := by
    let F (t : ℝ) := E t.toNNReal ω
    let G (t : ℝ) := D t.toNNReal ω
    have hmF : Monotone F := (hx.2.1 ω).comp (fun _ _ h => Real.toNNReal_mono h)
    have hmG : Monotone G := (hb.2.1 ω).comp (fun _ _ h => Real.toNNReal_mono h)
    have h0 (t : ℝ) (ht : t ≤ 0) : F t = 0 ∧ G t = 0 := by
      simp only [F,G,Real.toNNReal_eq_zero.mpr ht]
      exact ⟨hx.1 ω,hb.1 ω⟩
    have hp (t : ℝ) (ht : 0 < t) : F t = c+G t := hShift _ (Real.toNNReal_pos.mpr ht) ω
    rw [dividendMeasure,dif_pos (show Monotone (fun t : ℝ => E t.toNNReal ω) from hmF),
      dividendMeasure,dif_pos (show Monotone (fun t : ℝ => D t.toNNReal ω) from hmG)]
    exact Bridges.initialShiftStieltjes F G hmF hmG c hc h0 hp
  have hOcc (ω : Ω) (s : ℝ≥0) :
      negativeOccupation (riskProcess L x E) s ω = negativeOccupation (riskProcess L b D) s ω := by
    unfold negativeOccupation
    congr 1
    ext t
    simp only [mem_setOf_eq]
    by_cases ht : 0 < t
    · have h' := hShift t.toNNReal (Real.toNNReal_pos.mpr ht) ω
      have he : riskProcess L x E t.toNNReal ω = riskProcess L b D t.toNNReal ω := by
        unfold riskProcess
        rw [h']
        dsimp [c]
        ring
      rw [he]
    · simp [ht]
  let f (ω : Ω) (s : ℝ) := ENNReal.ofReal (Real.exp (-q*s-p*(negativeOccupation
    (riskProcess L b D) s.toNNReal ω).toReal))
  have hF0 (ω : Ω) : f ω 0 = 1 := by
    have he : negativeOccupation (riskProcess L b D) 0 ω = 0 := by
      unfold negativeOccupation
      have hs : {s : ℝ | 0 < s ∧ s ≤ ((0 : ℝ≥0) : ℝ) ∧
          riskProcess L b D s.toNNReal ω < 0} = ∅ := by
        ext s
        simp only [NNReal.coe_zero,mem_setOf_eq,mem_empty_iff_false,iff_false]
        exact fun h => h.1.not_ge h.2.1
      rw [hs,measure_empty]
    simp [f,he]
  have hCash (ω : Ω) : (∫⁻ s in Ici (0 : ℝ), f ω s ∂dividendMeasure E ω) =
      ENNReal.ofReal c + (∫⁻ s in Ici (0 : ℝ), f ω s ∂dividendMeasure D ω) := by
    rw [hμ ω,Measure.restrict_add,lintegral_add_measure,Measure.restrict_smul,lintegral_smul_measure,
      restrict_dirac, if_pos (show (0 : ℝ) ∈ Ici 0 by simp),lintegral_dirac,hF0,smul_eq_mul,mul_one,add_comm]
  change (∫⁻ ω, ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (Real.exp
    (-q*s-p*(negativeOccupation (riskProcess L x E) s.toNNReal ω).toReal)) ∂dividendMeasure E ω ∂P) =
    ENNReal.ofReal c + ∫⁻ ω, ∫⁻ s in Ici (0 : ℝ), f ω s ∂dividendMeasure D ω ∂P
  simp_rw [hOcc]
  change (∫⁻ ω, ∫⁻ s in Ici (0 : ℝ), f ω s ∂dividendMeasure E ω ∂P) = _
  simp_rw [hCash]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
