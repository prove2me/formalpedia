-- Prove2me | solution 1 for RefractedLevy2010.Bridges.unboundedJumpCompensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:47:42.47101+00:00
-- url     : https://prove2.me/submissions/2cd288c3-2b24-4a25-b98e-92f31ee29a8a

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_bc.hex_36.Thm_RefractedLevy2010_Bridges_physicalJumpCompensation
import Theorems.hex_eb.hex_35.Thm_AvramDividend_Classical_avram_wave5_02a_actual_source_intrinsic_sfinite_kernel

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Kyprianou.Ch08
open scoped NNReal ENNReal
noncomputable section

private theorem positiveClockRestrict (T : ℝ≥0) :
    positiveTimeLebesgue.restrict (Iic T) =
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) (T : ℝ))).map Real.toNNReal := by
  ext B hB
  unfold positiveTimeLebesgue
  rw [Measure.restrict_apply hB,Measure.map_apply measurable_real_toNNReal (hB.inter measurableSet_Iic),
    Measure.map_apply measurable_real_toNNReal hB,
    Measure.restrict_apply (measurable_real_toNNReal (hB.inter measurableSet_Iic)),
    Measure.restrict_apply (measurable_real_toNNReal hB)]
  congr 1
  ext r
  by_cases h0 : 0 ≤ r
  · have he : r.toNNReal ≤ T ↔ r ≤ (T : ℝ) := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ h0]
    simp [h0,he,and_assoc]
  · simp [h0]

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (H : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞)
    (hHm : Measurable[𝓕.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ)] H)
    (hH : Measurable H) :
    let NX (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω-
        Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map
        (fun t : ℝ≥0 => (t,X.X t ω-Function.leftLim (fun s : ℝ≥0 => X.X s ω) t)))
    (∫⁻ ω, ∫⁻ p, H ((p.1,ω),p.2) ∂NX ω ∂P) =
      ∫⁻ ω, ∫⁻ t : ℝ≥0, ∫⁻ z, H ((t,ω),z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂positiveTimeLebesgue ∂P := by
  classical
  let NX (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
    ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω-
      Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map
      (fun t : ℝ≥0 => (t,X.X t ω-Function.leftLim (fun s : ℝ≥0 => X.X s ω) t)))
  let ν := X.ν.restrict (Iio (0 : ℝ))
  let μ := positiveTimeLebesgue
  haveI : SFinite μ := by unfold μ positiveTimeLebesgue; infer_instance
  letI : SFinite ν := inferInstanceAs (SFinite (X.ν.restrict (Iio (0 : ℝ))))
  obtain ⟨κ,hκSf,hκ⟩ := avram_wave5_02a_actual_source_intrinsic_sfinite_kernel X
  letI := hκSf
  let C (n : ℕ) (p : (ℝ≥0 × Ω) × ℝ) := if p.1.1 ≤ (n : ℝ≥0) then H p else 0
  have hCm (n : ℕ) : Measurable (C n) :=
    hH.ite (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const) measurable_const
  have hCpm (n : ℕ) : Measurable[𝓕.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ)] (C n) := by
    let mPred := 𝓕.rightCont.predictable
    have he : {p : (ℝ≥0 × Ω) × ℝ | p.1.1 ≤ (n : ℝ≥0)} =
        (((Ioi (n : ℝ≥0) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set ℝ)))ᶜ := by ext p; simp [not_lt]
    have hE : MeasurableSet[mPred] (Ioi (n : ℝ≥0) ×ˢ (univ : Set Ω)) :=
      measurableSet_predictable_Ioi_prod MeasurableSet.univ
    letI : MeasurableSpace (ℝ≥0 × Ω) := mPred
    exact hHm.ite (by rw [he]; exact (hE.prod MeasurableSet.univ).compl) measurable_const
  let G (n : ℕ) (ω : Ω) (p : ℝ≥0 × ℝ) := C n ((p.1,ω),p.2)
  have hGm (n : ℕ) : Measurable (Function.uncurry (G n)) :=
    (hCm n).comp (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  have hGω (n : ℕ) (ω : Ω) : Measurable (G n ω) :=
    (hGm n).comp (measurable_const.prodMk measurable_id)
  have hM : Monotone G := by
    intro n m hnm ω p
    by_cases h : p.1 ≤ (n : ℝ≥0)
    · have h' : p.1 ≤ (m : ℝ≥0) := h.trans (by exact_mod_cast hnm)
      simp [G,C,h,h']
    · simp [G,C,h]
  have hGsum (ω : Ω) (p : ℝ≥0 × ℝ) : (⨆ n, G n ω p) = H ((p.1,ω),p.2) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      dsimp [G,C]
      split_ifs <;> simp
    · obtain ⟨n,hn⟩ := exists_nat_ge p.1
      simpa [G,C,hn] using le_iSup (fun n => G n ω p) n
  have hEach (n : ℕ) :
      (∫⁻ ω, ∫⁻ p, G n ω p ∂NX ω ∂P) = ∫⁻ ω, ∫⁻ p, G n ω p ∂(μ.prod ν) ∂P := by
    have h := RefractedLevy2010.Bridges.physicalJumpCompensation X (n : ℝ≥0) (C n)
      (hCpm n) (fun p hp => if_neg hp.not_ge)
    dsimp only at h
    change (∫⁻ ω, ∫⁻ p, G n ω p ∂NX ω ∂P) = _
    rw [h,← positiveClockRestrict]
    apply lintegral_congr
    intro ω
    rw [lintegral_prod _ (hGω n ω).aemeasurable,← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro t
    by_cases ht : t ≤ (n : ℝ≥0)
    · rw [indicator_of_mem (show t ∈ Iic (n : ℝ≥0) from ht)]
    · rw [indicator_of_notMem (show t ∉ Iic (n : ℝ≥0) from ht)]
      simp [G,C,ht]
  have hIntL (n : ℕ) : Measurable (fun ω => ∫⁻ p,G n ω p ∂NX ω) := by
    simp_rw [← show ∀ ω, κ ω = NX ω from hκ]
    exact (hGm n).lintegral_kernel_prod_right'
  have hIntR (n : ℕ) : Measurable (fun ω => ∫⁻ p,G n ω p ∂(μ.prod ν)) :=
    (hGm n).lintegral_prod_right'
  change (∫⁻ ω, ∫⁻ p,H ((p.1,ω),p.2) ∂NX ω ∂P) =
    ∫⁻ ω, ∫⁻ t, ∫⁻ z,H ((t,ω),z) ∂ν ∂μ ∂P
  have hei (ω : Ω) : (∫⁻ t, ∫⁻ z,H ((t,ω),z) ∂ν ∂μ) =
      ∫⁻ p,H ((p.1,ω),p.2) ∂(μ.prod ν) := by
    symm
    apply lintegral_prod
    exact (hH.comp (((measurable_fst.prodMk measurable_const)).prodMk measurable_snd)).aemeasurable
  simp_rw [hei,← hGsum,lintegral_iSup (fun n => hGω n _) (fun n m hnm p => hM hnm _ p)]
  rw [lintegral_iSup hIntL (fun n m hnm ω => lintegral_mono (hM hnm ω)),
    lintegral_iSup hIntR (fun n m hnm ω => lintegral_mono (hM hnm ω))]
  simp only [hEach]
