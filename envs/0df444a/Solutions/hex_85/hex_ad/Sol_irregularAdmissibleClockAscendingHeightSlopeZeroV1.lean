-- Prove2me | solution 1 for irregularAdmissibleClockAscendingHeightSlopeZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:52:51.044419+00:00
-- url     : https://prove2.me/submissions/7406e80d-765e-4bbd-9eed-3d829fc4fe3c

import Mathlib
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_8f.hex_c0.Thm_Kyprianou_Ch06_WorkerC_inverseMeshRunningMaximumMeasurableVersion
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem realKilledLaplaceSlopeZeroFromSurvivingZeroAtomV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A S : Set Ω) (hA : MeasurableSet A) (hS : MeasurableSet S) (hAS : A ⊆ S)
    (hPos : 0 < P A) (Y : Ω → ℝ) (hYm : AEMeasurable Y P)
    (hY : ∀ᵐ w ∂P, 0 ≤ Y w) (hZero : ∀ w ∈ A, Y w = 0)
    (κ : ℝ → ℝ) (hLaw : ∀ q : ℝ, 0 ≤ q →
      (∫ w, S.indicator (fun z => Real.exp (-q * Y z)) w ∂P) = Real.exp (-κ q)) :
    Tendsto (fun q : ℝ => κ q / q) atTop (𝓝 0) := by
  classical
  let c := (P A).toReal
  have hc : 0 < c := ENNReal.toReal_pos hPos.ne' (measure_ne_top P A)
  have hBounds (q : ℝ) (hq : 0 ≤ q) : 0 ≤ κ q ∧ κ q ≤ -Real.log c := by
    let f := S.indicator (fun z => Real.exp (-q * Y z))
    have hm : AEStronglyMeasurable f P :=
      (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hYm)).aestronglyMeasurable.indicator hS
    have hb : ∀ᵐ w ∂P, ‖f w‖ ≤ (1 : ℝ) := by
      filter_upwards [hY] with w hw
      by_cases hs : w ∈ S
      · rw [show f w = Real.exp (-q * Y w) by simp [f,hs],Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw)
      · simp [f,hs]
    have hi : Integrable f P := Integrable.of_bound hm 1 hb
    have hupper : (∫ w, f w ∂P) ≤ 1 := by
      have hu : ∫ w, f w ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
        apply integral_mono_ae hi (integrable_const _)
        filter_upwards [hb] with w hw
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hw)
      simpa using hu
    have hlower : c ≤ ∫ w, f w ∂P := by
      have hiA : Integrable (A.indicator (fun _ => (1:ℝ))) P :=
        (integrable_const _).indicator hA
      have hl : ∫ w, A.indicator (fun _ => (1:ℝ)) w ∂P ≤ ∫ w, f w ∂P := by
        apply integral_mono_ae hiA hi
        filter_upwards with w
        by_cases ha : w ∈ A
        · simp [ha,f,hAS ha,hZero w ha]
        · by_cases hs : w ∈ S <;> simp [ha,hs,f,Real.exp_nonneg]
      simpa [c,integral_indicator hA,measureReal_def] using hl
    change c ≤ (∫ w, S.indicator (fun z => Real.exp (-q * Y z)) w ∂P) at hlower
    change (∫ w, S.indicator (fun z => Real.exp (-q * Y z)) w ∂P) ≤ 1 at hupper
    rw [hLaw q hq] at hlower hupper
    have hlow := Real.exp_le_exp.mp ((Real.exp_log hc).trans_le hlower)
    exact ⟨by linarith [Real.exp_le_one_iff.mp hupper],by linarith⟩
  have hup : Tendsto (fun q : ℝ => -Real.log c / q) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := -Real.log c)).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact div_nonneg (hBounds q hq.le).1 hq.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact div_le_div_of_nonneg_right (hBounds q hq.le).2 hq.le

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hI : IsIrregularFor P X 0 (Ici 0))
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)) :
    Tendsto (fun q : ℝ => (κ 0 (q : ℂ)).re / q) atTop (𝓝 0) := by
  classical
  have hreal : ∀ q : ℝ, 0 ≤ q →
      (∫ w, let tau := inverseLocalTime L 1 w
        if tau = ⊤ then (0:ℝ) else Real.exp (-q * runningMaximum X (tau.untopD 0) w) ∂P) =
      Real.exp (-(κ 0 (q : ℂ)).re) := by
    have h := actualKilledHeightComplexLawRealRay P X L (κ 0) (by
      intro t b hb
      simpa using hκ 0 b (by simp) hb t)
    intro q hq
    simpa using (h q hq).2 1
  obtain ⟨M,hM,hMpath⟩ := WorkerC.inverseMeshRunningMaximumMeasurableVersion P X hX
  have hLM (t : NNReal) : Measurable (L t) := (hL.2.2.1 t).mono (hL.1.2 t) le_rfl
  obtain ⟨G,hG,hGpath⟩ := WorkerC.measurableInverseEvaluation (fun t w => M w t) L
    (fun t => (measurable_pi_apply t).comp hM) hLM 1
  have hpath : ∀ᵐ w ∂P, (G w).1 = inverseLocalTime L 1 w ∧
      ∀ t : NNReal, inverseLocalTime L 1 w = (t : WithTop NNReal) →
        (G w).2 = runningMaximum X t w := by
    filter_upwards [hMpath,hL.2.2.2.1] with w hw hl
    have hR : ∀ t, ContinuousWithinAt (M w) (Ici t) t := by rw [hw.1]; exact hw.2
    simpa only [hw.1] using hGpath w hl.2.1 hR
  let S : Set Ω := {w | (G w).1 ≠ ⊤}
  have hSM : MeasurableSet S := (measurableSet_eq_fun hG.fst measurable_const).compl
  let Y : Ω → ℝ := S.indicator (fun w => (G w).2)
  have hYM : Measurable Y := hG.snd.indicator hSM
  have hYN : ∀ᵐ w ∂P, 0 ≤ Y w := by
    filter_upwards [hpath,hX.2.1,hX.2.2.2.2] with w hw hzero hx
    by_cases hs : w ∈ S
    · have hT : inverseLocalTime L 1 w ≠ ⊤ := hw.1.symm ▸ hs
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hT
      rw [show Y w = (G w).2 by simp [Y,hs],hw.2 t ht.symm]
      unfold runningMaximum
      have hbound : BddAbove ((fun u => X u w) '' Icc 0 t) := by
        obtain ⟨z,hz⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
          (fun r => X r w) (fun r => (hx r).1)
          (fun r => by
            rcases (hx r).2 with h | h
            · subst r; exact ⟨X 0 w,by simp⟩
            · exact h) t
        exact ⟨z,fun y ⟨r,hr,he⟩ => he ▸ hz ⟨⟨r,hr⟩,rfl⟩⟩
      rw [← hzero]
      exact le_csSup hbound ⟨0,⟨le_rfl,(show (0 : NNReal) ≤ t from bot_le)⟩,rfl⟩
    · simp [Y,hs]
  obtain ⟨rate,hrate,mark,hm,hTail,_,_,hCount⟩ := hL.2.2.2.2.2.2.2 hI
  let A := {w | (1 : NNReal) < mark 0 w} ∩ (S ∩ {w | Y w = 0})
  have hAM : MeasurableSet A :=
    (measurableSet_lt measurable_const (hm 0)).inter (hSM.inter (measurableSet_eq_fun hYM measurable_const))
  have hAeq : A =ᵐ[P] {w | (1 : NNReal) < mark 0 w} := by
    filter_upwards [hpath,hX.2.1,hCount] with w hw h0 hC
    change (w ∈ A) = ((1:NNReal) < mark 0 w)
    apply propext
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    have hL0 : L 0 w = mark 0 w := by
      obtain ⟨hf,hh⟩ := hC 0
      rw [← Set.ncard_eq_toFinset_card _ hf] at hh
      have he : {u : NNReal | 0 < u ∧ u ≤ 0 ∧ X u w = runningMaximum X u w} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
        exact fun h => (not_lt_of_ge h.2.1) h.1
      rw [he] at hh
      simpa using hh
    have hInv : inverseLocalTime L 1 w = (0 : WithTop NNReal) := by
      apply le_antisymm _ bot_le
      exact sInf_le ⟨0,by simpa [hL0] using h,rfl⟩
    have hs : w ∈ S := by
      change (G w).1 ≠ ⊤
      rw [hw.1,hInv]
      exact WithTop.coe_ne_top
    exact ⟨hs,by simp [Y,hs,hw.2 0 hInv,runningMaximum,h0]⟩
  have hAP : 0 < P A := by
    rw [measure_congr hAeq,hTail 0 1,ENNReal.ofReal_pos]
    exact Real.exp_pos _
  apply realKilledLaplaceSlopeZeroFromSurvivingZeroAtomV1 P A S hAM hSM
    (fun _ hw => hw.2.1) hAP Y hYM.aemeasurable hYN (fun _ hw => hw.2.2)
  intro q hq
  rw [← hreal q hq]
  apply integral_congr_ae
  filter_upwards [hpath] with w hw
  by_cases hs : w ∈ S
  · have hT : inverseLocalTime L 1 w ≠ ⊤ := hw.1.symm ▸ hs
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hT
    rw [Set.indicator_of_mem hs, show Y w = (G w).2 by simp [Y,hs], hw.2 t ht.symm,← ht]
    simp only [WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
  · have hT : inverseLocalTime L 1 w = ⊤ := by
      simpa [S,hw.1] using hs
    simp [Set.indicator_of_notMem hs,hT]

