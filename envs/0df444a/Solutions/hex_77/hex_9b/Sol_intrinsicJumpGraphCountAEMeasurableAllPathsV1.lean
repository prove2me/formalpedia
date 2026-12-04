-- Prove2me | solution 1 for intrinsicJumpGraphCountAEMeasurableAllPathsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:51:24.492151+00:00
-- url     : https://prove2.me/submissions/44b64114-37f3-4ea0-9442-dc5d783e7c08

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Theorems.hex_39.hex_08.Thm_nullMeasurableSectionEncardThresholdV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem intrinsicJumpGraphCountThresholdNullMeasurableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X L : NNReal → Ω → ℝ)
    (hm : ∀ t : NNReal, Measurable (X t)) (hm0 : Measurable (L 0))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hl : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (E : Set (Ω × (ℝ × ℝ))) (hE : MeasurableSet E) (n : ℕ) :
    NullMeasurableSet {w : Ω |
      (n : ENNReal) ≤ Kyprianou.Ch04.pathJumpMeasure X L w {z | (w,z) ∈ E}} P := by
  let F : Filtration NNReal (inferInstance : MeasurableSpace Ω) :=
    Filtration.const NNReal inferInstance le_rfl
  have hX := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X hm hr
  have hL' : IsStronglyPredictable F L := adaptedGenuineLeftLimitStronglyPredictableV1
    F X L (fun t => (hm t).stronglyMeasurable) hm0.stronglyMeasurable hl
  have hLpre : StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => L p.1 p.2) := hL'
  have hL : Measurable (fun p : NNReal × Ω => L p.1 p.2) :=
    hLpre.measurable.mono F.predictable_le_prod le_rfl
  let D : Set (NNReal × Ω) := {p | 0 < p.1 ∧ X p.1 p.2 ≠ L p.1 p.2 ∧
    (p.2, ((p.1 : ℝ), X p.1 p.2 - L p.1 p.2)) ∈ E}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_eq_fun hX hL).compl.inter
        (hE.preimage (measurable_snd.prodMk ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk (hX.sub hL)))))
  have hn := nullMeasurableSectionEncardThresholdV1 P D hD n
  have he : {w : Ω | (n : ENNReal) ≤ Kyprianou.Ch04.pathJumpMeasure X L w {z | (w,z) ∈ E}} =
      {w : Ω | (n : ENat) ≤ {t : NNReal | (t,w) ∈ D}.encard} := by
    ext w
    have hsub : Measurable (fun t : NNReal => (t,w)) := measurable_id.prodMk measurable_const
    have hMX : Measurable (fun t => X t w) := hX.comp hsub
    have hML : Measurable (fun t => L t w) := hL.comp hsub
    have hB : MeasurableSet {z : ℝ × ℝ | (w,z) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    rw [mem_ofPred_eq, mem_ofPred_eq,
      Kyprianou.Ch04.pathJumpMeasureCountV1 X L w hMX hML _ hB]
    change (n : ENNReal) ≤ ↑({t : NNReal | (t,w) ∈ D}.encard) ↔ _
    rw [← ENat.toENNReal_coe, ENat.toENNReal_le]
  rw [he]
  exact hn

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X L : NNReal → Ω → ℝ)
    (hm : ∀ t : NNReal, Measurable (X t)) (hm0 : Measurable (L 0))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hl : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (E : Set (Ω × (ℝ × ℝ))) (hE : MeasurableSet E) :
    AEMeasurable (fun w : Ω => Kyprianou.Ch04.pathJumpMeasure X L w {z | (w,z) ∈ E}) P := by
  classical
  let F : Filtration NNReal (inferInstance : MeasurableSpace Ω) :=
    Filtration.const NNReal inferInstance le_rfl
  have hX := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X hm hr
  have hL' : IsStronglyPredictable F L := adaptedGenuineLeftLimitStronglyPredictableV1
    F X L (fun t => (hm t).stronglyMeasurable) hm0.stronglyMeasurable hl
  have hLpre : StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => L p.1 p.2) := hL'
  have hL : Measurable (fun p : NNReal × Ω => L p.1 p.2) :=
    hLpre.measurable.mono F.predictable_le_prod le_rfl
  let C (w : Ω) := Kyprianou.Ch04.pathJumpMeasure X L w {z | (w,z) ∈ E}
  let Fn (n : ℕ) (w : Ω) := if (n : ENNReal) ≤ C w then (n : ENNReal) else 0
  have hpart (n : ℕ) : AEMeasurable (Fn n) P := by
    let D : Set Ω := {w | (n : ENNReal) ≤ C w}
    have hD : NullMeasurableSet D P := intrinsicJumpGraphCountThresholdNullMeasurableV1 P X L hm hm0 hr hl E hE n
    have hf : Measurable ((toMeasurable P D).indicator (fun _ => (n : ENNReal))) :=
      measurable_const.indicator (measurableSet_toMeasurable P D)
    apply hf.aemeasurable.congr
    filter_upwards [hD.toMeasurable_ae_eq] with w hw
    have hw' : w ∈ toMeasurable P D ↔ w ∈ D := Iff.of_eq hw
    by_cases hmem : w ∈ D
    · rw [Set.indicator_of_mem (hw'.mpr hmem)]
      exact (if_pos hmem).symm
    · rw [Set.indicator_of_notMem (fun h => hmem (hw'.mp h))]
      exact (if_neg hmem).symm
  have hEq (w : Ω) : (⨆ n, Fn n w) = C w := by
    have hsub : Measurable (fun t : NNReal => (t,w)) := measurable_id.prodMk measurable_const
    have hB : MeasurableSet {z : ℝ × ℝ | (w,z) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    obtain ⟨k,hk⟩ : ∃ k : ENat, C w = (k : ENNReal) :=
      ⟨_,Kyprianou.Ch04.pathJumpMeasureCountV1 X L w (hX.comp hsub) (hL.comp hsub) _ hB⟩
    change (⨆ n : ℕ, if (n : ENNReal) ≤ C w then (n : ENNReal) else 0) = C w
    rw [hk]
    by_cases hkTop : k = ⊤
    · rw [hkTop, ENat.toENNReal_top]
      simpa using (ENNReal.iSup_natCast)
    · have hfin : (k.toNat : ENNReal) = (k : ENNReal) := by
        rw [← ENat.toENNReal_coe, ENat.natCast_toNat hkTop]
      apply le_antisymm
      · exact iSup_le (fun n => by split_ifs with hn; exacts [hn, zero_le])
      · exact le_iSup_of_le k.toNat (by rw [if_pos hfin.le, hfin])
  exact (AEMeasurable.iSup hpart).congr (Filter.Eventually.of_forall hEq)

