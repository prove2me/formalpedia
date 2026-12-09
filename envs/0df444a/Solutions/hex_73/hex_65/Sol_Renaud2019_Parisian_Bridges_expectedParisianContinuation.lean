-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expectedParisianContinuation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:15:53.943676+00:00
-- url     : https://prove2.me/submissions/f398b8c7-5b97-4cb2-b735-c5590e2c0a71

import Theorems.hex_44.hex_21.Thm_Renaud2019_Parisian_Bridges_measurableKilledPathPayoff
import Theorems.hex_3b.hex_96.Thm_Renaud2019_Parisian_Bridges_deterministicPathPayoffRestart
import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q a : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ (F : ℝ → ℝ≥0∞) (G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞), Measurable F ∧ Measurable G ∧
      (∀ y ≤ a, F y = killedUpValue L p q y a) ∧ (∀ y, F y ≤ 1) ∧
      (∀ (y : ℝ) (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
        let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < y+f t), (t : ℝ≥0∞)
        G (y,f) = if T = ⊤ then 0 else
          ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
            {s : ℝ | 0 < s ∧ s ≤ T.toReal ∧ y+f s.toNNReal < 0}).toReal))) ∧
      ∀ x ≤ a, ∀ s : ℝ≥0,
        let T := firstUp L x a
        let Y (w : Ω) := x+L.X s w
        (∫⁻ w, if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then
          G (Y w,fun u => L.X (s+u) w - L.X s w) else 0 ∂P) =
            ∫⁻ w, if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then F (Y w) else 0 ∂P := by
  classical
  obtain ⟨G,hG,hId⟩ := Bridges.measurableKilledPathPayoff p q a
  let W (w : Ω) := fun t => L.X t w
  have hmX (t : ℝ≥0) : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
  have hW : Measurable W := measurable_pi_lambda W hmX
  let F (y : ℝ) := ∫⁻ w, G (y,W w) ∂P
  letI : IsProbabilityMeasure P := L.isProbability
  have hFm : Measurable F := (hG.comp (measurable_fst.prodMk (hW.comp measurable_snd))).lintegral_prod_right'
  refine ⟨F,G,hFm,hG,?_,?_,hId,?_⟩
  · intro y hy
    apply lintegral_congr
    intro w
    have H := hId y (W w) (L.rightCont w)
    have hT : (⨅ (t : ℝ≥0) (_ : a < y+W w t), (t : ℝ≥0∞)) = firstUp L y a w := by
      unfold firstUp twoSidedExitUpTimeCorrected W
      rw [if_pos hy]
      simp only [sub_lt_iff_lt_add',add_comm y]
    rw [hT] at H
    simpa only [negativeOccupation, ENNReal.coe_toNNReal_eq_toReal, W] using H
  · intro y
    calc
      F y ≤ ∫⁻ _ : Ω, 1 ∂P := by
        apply lintegral_mono
        intro w
        change G (y,W w) ≤ 1
        rw [hId y (W w) (L.rightCont w)]
        split
        · exact zero_le
        · rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_one_iff.mpr
          exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq)
            ENNReal.toReal_nonneg).trans (mul_nonneg hp ENNReal.toReal_nonneg))
      _ = 1 := by simp
  · intro x hx s
    dsimp only
    let T := firstUp L x a
    let Y (w : Ω) := x+L.X s w
    let A : Set Ω := {w | (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w}
    have hFrc : 𝓕.rightCont = 𝓕 := by
      ext t
      rw [Filtration.rightCont_eq_of_neBot_nhdsGT,hL.2.1 t,iInf_subtype]
      rfl
    have hStop : IsStoppingTime 𝓕 T := by
      have hh := upperPassage_stopping_rightCont_filtration L (a-x)
      rw [hFrc] at hh
      have e : T = twoSidedExitUpTime L (a-x) := by
        funext w
        simp only [T,firstUp,if_pos hx]
        rfl
      rw [e]
      exact hh
    have hY : Measurable[𝓕 s] Y := measurable_const.add (L.adapted s)
    have hA : MeasurableSet[𝓕 s] A := (hStop.measurableSet_gt s).inter (measurableSet_le measurable_const hY)
    let H (w : Ω) := (Y w,A.indicator (fun _ => (1:ℝ)) w)
    let J (z : (ℝ × ℝ) × (ℝ≥0 → ℝ)) : ℝ≥0∞ :=
      if z.1.2 = 1 then G (z.1.1,z.2) else 0
    have hH : Measurable[𝓕 s] H := hY.prodMk (measurable_const.indicator hA)
    have hJ : Measurable J := Measurable.ite
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const)
      (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
    have e (w : Ω) (f : ℝ≥0 → ℝ) :
        J (H w,f) = if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then G (Y w,f) else 0 := by
      by_cases h : w ∈ A
      · have hh : (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w := h
        simp [J,H,h,hh]
      · have hh : ¬((s:ℝ≥0∞) < T w ∧ 0 ≤ Y w) := h
        simp [J,H,h,hh]
    have hr := Bridges.deterministicPathPayoffRestart L s H hH J hJ
    simp_rw [e] at hr
    refine hr.trans (lintegral_congr (fun w => ?_))
    change (∫⁻ z, if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then G (Y w,W z) else 0 ∂P) = _
    by_cases h : (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w
    · change (∫⁻ z, if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then G (Y w,W z) else 0 ∂P) =
        if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then F (Y w) else 0
      simp only [if_pos h,F]
    · change (∫⁻ z, if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then G (Y w,W z) else 0 ∂P) =
        if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y w then F (Y w) else 0
      simp only [if_neg h,lintegral_zero]
