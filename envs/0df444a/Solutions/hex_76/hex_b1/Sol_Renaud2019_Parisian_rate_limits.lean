-- Prove2me | solution 1 for Renaud2019.Parisian.rate_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:56:37.193286+00:00
-- url     : https://prove2.me/submissions/084b094e-7aa5-4d03-a072-70ec627ff50d

import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Theorems.hex_59.hex_71.Thm_Renaud2019_Parisian_Bridges_occupationDiscountLowRateLimit
import Theorems.hex_2e.hex_59.Thm_Renaud2019_Parisian_Bridges_occupationDiscountHighRateLimit
import Theorems.hex_de.hex_d3.Thm_Renaud2019_Parisian_Bridges_classicalRuinOccupation

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsParisianPolicy L x D) :
    Tendsto (fun p : ℝ => clockPolicyValue L p q x D) (𝓝[>] 0)
      (𝓝 (noRuinValue L q x D)) ∧
    (noRuinValue L q x D < ⊤ → Tendsto (fun p : ℝ => clockPolicyValue L p q x D) atTop
      (𝓝 (classicalPolicyValue L q x D))) := by
  let A (ω : Ω) (t : ℝ) := (negativeOccupation (riskProcess L x D) t.toNNReal ω).toReal
  let B (_ : Ω) (t : ℝ) := -q*t
  let ν (ω : Ω) := (dividendMeasure D ω).restrict (Ici 0)
  obtain ⟨hA, hpay⟩ := Bridges.occupationCashMeasurable L D x hD
  have hmA (ω : Ω) : Measurable (A ω) :=
    (hA.comp (measurable_real_toNNReal.prodMk measurable_const)).ennreal_toReal
  have hmB (ω : Ω) : Measurable (B ω) := by dsimp [B]; fun_prop
  have hm (p : ℝ) : AEMeasurable (fun ω =>
      ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω) P :=
    (hpay p q (Ici 0) measurableSet_Ici).aemeasurable
  have hc {p : ℝ} (hp : 0 < p) :
      clockPolicyValue L p q x D = occupationPolicyValue L p q x D :=
    (occupation_discount L hL p q hp hq).2 x D hD
  have hno : noRuinValue L q x D =
      ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t)) ∂ν ω ∂P := by
    simp [noRuinValue, occupationPolicyValue, ν, B]
  have hlow := Bridges.occupationDiscountLowRateLimit P ν A B
    (fun _ _ => ENNReal.toReal_nonneg) hmA hmB hm
  constructor
  · rw [hno]
    apply hlow.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hc (show 0 < p from hp)).symm
  · intro hn
    have hhigh := Bridges.occupationDiscountHighRateLimit P ν A B
      (fun _ _ => ENNReal.toReal_nonneg) hmA hmB hm (by rw [← hno]; exact hn.ne)
    have hterm : (∫⁻ ω, ∫⁻ t,
        (if A ω t = 0 then ENNReal.ofReal (Real.exp (B ω t)) else 0) ∂ν ω ∂P)
        = classicalPolicyValue L q x D := by
      unfold classicalPolicyValue
      apply lintegral_congr
      intro ω
      let S : Set ℝ := {s | ENNReal.ofReal s ≤ ruinTime L x D ω}
      have hs : MeasurableSet S := measurableSet_le ENNReal.measurable_ofReal measurable_const
      have hh : {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ ruinTime L x D ω} =
          S ∩ Ici 0 := by ext s; exact and_comm
      rw [hh]
      change _ = ∫⁻ t in S ∩ Ici 0, ENNReal.ofReal (Real.exp (B ω t)) ∂dividendMeasure D ω
      rw [← setLIntegral_indicator hs]
      apply setLIntegral_congr_fun measurableSet_Ici
      intro t ht
      have hfinite : negativeOccupation (riskProcess L x D) t.toNNReal ω ≠ ⊤ := by
        apply ne_of_lt
        refine lt_of_le_of_lt (measure_mono (show
          {s : ℝ | 0 < s ∧ s ≤ (t.toNNReal : ℝ) ∧ riskProcess L x D s.toNNReal ω < 0}
            ⊆ Ioc 0 (t.toNNReal : ℝ) from fun s h => ⟨h.1,h.2.1⟩)) ?_
        simp [Real.volume_Ioc]
      have hiff : A ω t = 0 ↔ t ∈ S := by
        change (negativeOccupation (riskProcess L x D) t.toNNReal ω).toReal = 0 ↔ _
        rw [ENNReal.toReal_eq_zero_iff, or_iff_left hfinite]
        rw [Bridges.classicalRuinOccupation L x D ω (hD.1.2.1 ω) t.toNNReal]
        change ((t.toNNReal : ℝ≥0∞) ≤ ruinTime L x D ω) ↔
          ENNReal.ofReal t ≤ ruinTime L x D ω
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ht]
      change (if A ω t = 0 then ENNReal.ofReal (Real.exp (B ω t)) else 0) =
        S.indicator (fun t => ENNReal.ofReal (Real.exp (B ω t))) t
      simp only [hiff, Set.indicator]
    rw [← hterm]
    apply hhigh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact (hc hp).symm
