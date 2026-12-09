-- Prove2me | solution 1 for Renaud2019.Parisian.no_ruin_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:19:22.669716+00:00
-- url     : https://prove2.me/submissions/1ee9c4c5-682e-42c4-93c8-e0c1a0b6b81f

import Theorems.hex_7b.hex_61.Thm_Renaud2019_Parisian_Bridges_runningSupDiscountBound
import Theorems.hex_86.hex_8d.Thm_Renaud2019_Parisian_Bridges_discountedCumulativeOrder
import Theorems.hex_fa.hex_23.Thm_Renaud2019_Parisian_Bridges_fundedPaymentCap
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_8f.hex_7a.Thm_AvramDividend_Classical_runningSup_isDividendStrategy

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) (hroot : 0 < phi L q) :
    ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      noRuinValue L q x D ≤ ENNReal.ofReal (max 0 x+1/phi L q) ∧
      noRuinValue L q x D < ⊤ := by
  letI : IsProbabilityMeasure P := L.isProbability
  intro x D hD
  let c := max 0 x
  let w (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  have hc : 0 ≤ c := le_max_left _ _
  have hμ (D : ℝ≥0 → Ω → ℝ) (ω : Ω) : SFinite (dividendMeasure D ω) := by
    unfold dividendMeasure
    split <;> infer_instance
  have hω (ω : Ω) :
      (∫⁻ t in Ici (0 : ℝ), w t ∂dividendMeasure D ω) ≤
        ENNReal.ofReal c + (∫⁻ t in Ici (0 : ℝ), w t ∂dividendMeasure (runningSup L) ω) := by
    let B : Measure ℝ := ENNReal.ofReal c • Measure.dirac (0 : ℝ)
    let M := dividendMeasure (runningSup L) ω
    letI : SFinite (dividendMeasure D ω) := hμ D ω
    letI : SFinite M := hμ (runningSup L) ω
    letI : SFinite B := by dsimp [B]; infer_instance
    have hrun := runningSup_isDividendStrategy L
    have ⟨hm, hp⟩ := runningSup_monotone_and_path_le L ω
    have hcap (t : ℝ≥0) : rightLimit D t ω ≤ c + runningSup L t ω := by
      have hnon : 0 ≤ runningSup L t ω := by
        have h0 := hp 0
        rw [L.X_zero] at h0
        exact h0.trans (hm zero_le)
      have hright : ∀ s ≤ t, x + L.X s ω ≤ c + runningSup L t ω :=
        fun s hs => add_le_add (le_max_right _ _) ((hp s).trans (hm hs))
      exact Bridges.fundedPaymentCap L x D hD ω t (c + runningSup L t ω) (add_nonneg hc hnon) hright
    have hre (t : ℝ≥0) : runningSup L t ω ≤ rightLimit (runningSup L) t ω :=
      le_csInf (Set.range_nonempty _) (fun y ⟨r, hr⟩ => hr ▸ hm r.2.le)
    have hcc (t : ℝ) (ht : 0 ≤ t) : dividendMeasure D ω (Icc 0 t) ≤ (B+M) (Icc 0 t) := by
      let u := t.toNNReal
      have hu : (u : ℝ) = t := Real.coe_toNNReal _ ht
      rw [← hu, Measure.add_apply,
        avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD.1,
        show M (Icc 0 (u : ℝ)) = ENNReal.ofReal (rightLimit (runningSup L) u ω) from
          avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit _ hrun _ _]
      have hB : B (Icc 0 (u : ℝ)) = ENNReal.ofReal c := by
        simp [B, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc]
      rw [hB, ← ENNReal.ofReal_add hc]
      · exact ENNReal.ofReal_le_ofReal ((hcap u).trans (add_le_add_right (hre u) c))
      · exact (show 0 ≤ runningSup L u ω by
          have h0 := hp 0
          rw [L.X_zero] at h0
          exact h0.trans (hm zero_le)).trans (hre u)
    have hh := Bridges.discountedCumulativeOrder (dividendMeasure D ω) (B+M) q hq hcc
    refine hh.trans_eq ?_
    have hBi : (∫⁻ t in Ici (0 : ℝ), w t ∂B) = ENNReal.ofReal c := by
      change (∫⁻ t in Ici (0 : ℝ), w t ∂(ENNReal.ofReal c • Measure.dirac (0 : ℝ))) = _
      rw [Measure.restrict_smul, lintegral_smul_measure]
      have hdir : (Measure.dirac (0 : ℝ)).restrict (Ici 0) = Measure.dirac 0 := by
        classical
        rw [restrict_dirac, if_pos (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)]
      rw [hdir, lintegral_dirac]
      simp [w]
    rw [Measure.restrict_add, lintegral_add_measure, hBi]
  have hval : noRuinValue L q x D ≤ ENNReal.ofReal (c+1/phi L q) := by
    unfold noRuinValue occupationPolicyValue
    simp only [zero_mul, sub_zero]
    refine (lintegral_mono hω).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add hc (one_div_nonneg.mpr hroot.le)]
    exact add_le_add_right (Bridges.runningSupDiscountBound L hL q hq hroot) _
  exact ⟨hval,hval.trans_lt ENNReal.ofReal_lt_top⟩
