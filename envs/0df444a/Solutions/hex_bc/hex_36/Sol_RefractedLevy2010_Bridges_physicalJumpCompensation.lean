-- Prove2me | solution 1 for RefractedLevy2010.Bridges.physicalJumpCompensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:40:26.217151+00:00
-- url     : https://prove2.me/submissions/58b50827-8415-4d50-9ee0-067027e7e2f1

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_eb.hex_35.Thm_AvramDividend_Classical_avram_wave5_02a_actual_source_intrinsic_sfinite_kernel
import Theorems.hex_ea.hex_11.Thm_AvramDividend_Classical_avram_wave5_02a_original_predictable_kernel_measurable_of_source_sfinite_kernel
import Theorems.hex_e0.hex_83.Thm_AvramDividend_Classical_avram_twoagentA_original_allnu_full_horizon_physical_marked_compensator_equality
import Theorems.hex_f9.hex_ee.Thm_AvramDividend_Classical_avram_wave6_02_actual_original_predictable_marked_clock_tonelli_fibres
import Theorems.hex_95.hex_f3.Thm_AvramDividend_Classical_avram_wave5_p1_original_predictable_sample_mark_lift_measurable
import Theorems.hex_a2.hex_b3.Thm_AvramDividend_Classical_avram_wave5_p1_original_intrinsic_jump_occupation_lintegral_bind

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous] (T : ℝ≥0)
    (H : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞)
    (hHm : Measurable[𝓕.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ)] H)
    (hT : ∀ p, T < p.1.1 → H p = 0) :
    let NX (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,X.X u ω-Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    (∫⁻ ω, ∫⁻ p, H ((p.1,ω),p.2) ∂(NX ω) ∂P) =
      ∫⁻ ω, ∫⁻ t, ∫⁻ z, H ((t,ω),z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal) ∂P := by
  classical
  letI := X.isProbability
  have hRc : 𝓕.rightCont = 𝓕 := Filtration.IsRightContinuous.eq
  rw [hRc] at hHm
  let mPred : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  let mMark := mPred.prod (inferInstance : MeasurableSpace ℝ)
  change Measurable[mMark] H at hHm
  let NX (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
    ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ X.X u ω -
      Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,X.X u ω-Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let K (ω : Ω) : @Measure ((ℝ≥0 × Ω) × ℝ) mMark :=
    @Measure.map (ℝ≥0 × ℝ) ((ℝ≥0 × Ω) × ℝ) inferInstance mMark
      (fun p => ((p.1,ω),p.2)) (NX ω)
  let MK : @Measure ((ℝ≥0 × Ω) × ℝ) mMark := P.bind K
  let B : Set ((ℝ≥0 × Ω) × ℝ) := {p | p.1.1 ≤ T}
  let mTP : MeasurableSpace (ℝ≥0 × Ω) :=
    @Prod.instMeasurableSpace ℝ≥0 Ω inferInstance mΩ
  let mOrig : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) :=
    @Prod.instMeasurableSpace (ℝ≥0 × Ω) ℝ mTP inferInstance
  have hPLe : mPred ≤ mTP := by
    apply MeasurableSpace.generateFrom_le
    rintro E (⟨A,hA,rfl⟩ | ⟨t,A,hA,rfl⟩)
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod ((𝓕.le _) _ hA)
    · exact (measurableSet_Ioi (a := t)).prod ((𝓕.le t) A hA)
  have hMLe : mMark ≤ mOrig := by
    change MeasurableSpace.comap Prod.fst mPred ⊔ MeasurableSpace.comap Prod.snd _ ≤
      MeasurableSpace.comap Prod.fst mTP ⊔ MeasurableSpace.comap Prod.snd _
    exact sup_le_sup (MeasurableSpace.comap_mono hPLe) le_rfl
  have hHm' : Measurable[mOrig] H := hHm.mono hMLe le_rfl
  have hBm : MeasurableSet[mMark] B := by
    let E : Set (ℝ≥0 × Ω) := Ioi T ×ˢ univ
    have hE : MeasurableSet[mPred] E := measurableSet_predictable_Ioi_prod MeasurableSet.univ
    have he : B = (E ×ˢ (univ : Set ℝ))ᶜ := by ext p; simp [B,E,not_lt]
    rw [he]
    letI : MeasurableSpace (ℝ≥0 × Ω) := mPred
    exact (hE.prod MeasurableSet.univ).compl
  obtain ⟨κ,hκSf,hκ⟩ := avram_wave5_02a_actual_source_intrinsic_sfinite_kernel X
  letI := hκSf
  have hJoint : @Measurable ((ℝ≥0 × ℝ) × Ω) ((ℝ≥0 × Ω) × ℝ) inferInstance mMark
      (fun p : (ℝ≥0 × ℝ) × Ω => ((p.1.1,p.2),p.1.2)) :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)).mono le_rfl hMLe
  have hKm := avram_wave5_02a_original_predictable_kernel_measurable_of_source_sfinite_kernel
    X κ hκ K (fun ω => by simp only [K,NX,hκ]) hJoint
  have hLift := @avram_wave5_p1_original_predictable_sample_mark_lift_measurable Ω mΩ 𝓕
  have HC := avram_twoagentA_original_allnu_full_horizon_physical_marked_compensator_equality X T
  have HT := avram_wave6_02_actual_original_predictable_marked_clock_tonelli_fibres X T
  rw [hRc] at HC HT
  obtain ⟨μ1,_,hμ1,hcomp⟩ := HC
  obtain ⟨μ2,_,hμ2,hTot⟩ := HT
  have hEq : μ1 = μ2 := by
    apply @Measure.ext (ℝ≥0 × Ω) mPred
    intro E hE
    rw [hμ1 E hE,hμ2 E hE]
  have hSupp : B.indicator H = H := by
    funext p
    by_cases hp : p ∈ B
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp, hT p (lt_of_not_ge hp)]
  have hb := avram_wave5_p1_original_intrinsic_jump_occupation_lintegral_bind
    X NX (fun _ => rfl) K (fun _ => rfl) hKm hLift MK rfl H hHm
  have hcomp' : MK.restrict B = (letI : MeasurableSpace (ℝ≥0 × Ω) := mPred;
    μ2.prod (X.ν.restrict (Iio (0 : ℝ)))) := by
    rw [← hEq]
    exact hcomp
  change (∫⁻ ω, ∫⁻ p, H ((p.1,ω),p.2) ∂NX ω ∂P) = _
  rw [← hb]
  have hc : (∫⁻ p, H p ∂MK) = ∫⁻ p, H p ∂(MK.restrict B) := by
    letI : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) := mMark
    rw [← lintegral_indicator hBm,hSupp]
  rw [hc,hcomp']
  exact hTot H hHm hHm'
