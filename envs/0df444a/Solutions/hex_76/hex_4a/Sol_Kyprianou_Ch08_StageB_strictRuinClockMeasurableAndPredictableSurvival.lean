-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictRuinClockMeasurableAndPredictableSurvival
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:56:31.01375+00:00
-- url     : https://prove2.me/submissions/06f79c0e-85b1-4db6-907b-729651b59443

import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal Topology
set_option autoImplicit false

/-- The actual positive-time strict lower clock of a right-continuous adapted
    reserve is measurable, is a stopping time in the right-continuation
    filtration, and has a predictable inclusive survival mask. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (hAdapted : Adapted F X)
    (hRight : ∀ (w : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    let τ : Ω → WithTop ℝ≥0 := fun w => sInf {t | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X u w < 0}
    Measurable τ ∧ IsStoppingTime F.rightCont τ ∧
      MeasurableSet[F.rightCont.predictable]
        {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by
  classical
  intro τ
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense ℝ≥0
  have hWitness (w : Ω) (t : ℝ≥0) :
      τ w < (t : WithTop ℝ≥0) ↔
        ∃ s : ℝ≥0, s ∈ Q ∧ 0 < s ∧ s < t ∧ X s w < 0 := by
    constructor
    · intro ht
      change sInf {v : WithTop ℝ≥0 | ∃ u : ℝ≥0,
        0 < u ∧ (u : WithTop ℝ≥0) = v ∧ X u w < 0} < (t : WithTop ℝ≥0) at ht
      obtain ⟨v, ⟨u,hu0,rfl,hu⟩, hv⟩ := sInf_lt_iff.mp ht
      have hut : u < t := WithTop.coe_lt_coe.mp hv
      have hmem₀ : {s : ℝ≥0 | X s w < 0} ∈ 𝓝[Ici u] u :=
        hRight w u (Iio_mem_nhds hu)
      have hmem : {s : ℝ≥0 | X s w < 0} ∈ 𝓝[>] u :=
        nhdsWithin_mono _ Ioi_subset_Ici_self hmem₀
      obtain ⟨v, ⟨huv,hvt⟩, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hut).mp hmem
      obtain ⟨s, hsQ, hus, hsv⟩ := hQd.exists_between huv
      exact ⟨s, hsQ, hu0.trans hus, hsv.trans_le hvt, hsub ⟨hus,hsv⟩⟩
    · rintro ⟨s, _, hs0, hst, hs⟩
      have hle : τ w ≤ (s : WithTop ℝ≥0) :=
        sInf_le (show (s : WithTop ℝ≥0) ∈ {v : WithTop ℝ≥0 | ∃ u : ℝ≥0,
          0 < u ∧ (u : WithTop ℝ≥0) = v ∧ X u w < 0} from ⟨s, hs0, rfl, hs⟩)
      exact hle.trans_lt (WithTop.coe_lt_coe.mpr hst)
  have hLt (t : ℝ≥0) : MeasurableSet[F t] {w | τ w < (t : WithTop ℝ≥0)} := by
    have hset : {w | τ w < (t : WithTop ℝ≥0)} =
        ⋃ s ∈ Q ∩ Ioo 0 t, {w | X s w < 0} := by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Ioo]
      rw [hWitness w t]
      constructor
      · rintro ⟨s, hs, hs0, hst, hneg⟩
        exact ⟨s, ⟨hs,hs0,hst⟩, hneg⟩
      · rintro ⟨s, ⟨hs,hs0,hst⟩, hneg⟩
        exact ⟨s, hs, hs0, hst, hneg⟩
    rw [hset]
    exact MeasurableSet.biUnion (hQc.mono inter_subset_left) fun s hs =>
      F.mono hs.2.2.le _ (measurableSet_lt (hAdapted s) measurable_const)
  have hLtR (t : ℝ≥0) :
      MeasurableSet[F.rightCont t] {w | τ w < (t : WithTop ℝ≥0)} :=
    F.le_rightCont t _ (hLt t)
  have hStop : IsStoppingTime F.rightCont τ :=
    isStoppingTime_of_measurableSet_lt_of_isRightContinuous hLtR
  have hTm : Measurable τ := by
    apply measurable_of_Iio
    intro t
    rcases eq_or_ne t ⊤ with htop | hn
    · rw [htop]
      have hset : τ ⁻¹' Iio (⊤ : WithTop ℝ≥0) =
          ⋃ n : ℕ, {w | τ w < ((n : ℝ≥0) : WithTop ℝ≥0)} := by
        ext w
        simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
        constructor
        · intro hw
          obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hw.ne
          obtain ⟨n, hn'⟩ := exists_nat_gt r
          exact ⟨n, hr.symm.trans_lt (WithTop.coe_lt_coe.mpr hn')⟩
        · rintro ⟨n, hn'⟩
          exact hn'.trans (WithTop.coe_lt_top _)
      rw [hset]
      exact MeasurableSet.iUnion fun n => F.le' _ _ (hLt n)
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hn
      rw [← hs]
      exact F.le' _ _ (hLt s)
  refine ⟨hTm, hStop, MeasurableSet.of_compl ?_⟩
  have hset : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2}ᶜ =
      ⋃ s ∈ Q ∩ Ioi 0, Ioi s ×ˢ {w | X s w < 0} := by
    ext p
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, mem_inter_iff,
      mem_prod, mem_Ioi]
    rw [hWitness p.2 p.1]
    constructor
    · rintro ⟨s, hs, hs0, hst, hneg⟩
      exact ⟨s, ⟨hs,hs0⟩, hst, hneg⟩
    · rintro ⟨s, ⟨hs,hs0⟩, hst, hneg⟩
      exact ⟨s, hs, hs0, hst, hneg⟩
  rw [hset]
  refine MeasurableSet.biUnion (hQc.mono inter_subset_left) ?_
  intro s hs
  exact measurableSet_predictable_Ioi_prod
    (F.le_rightCont s _ (measurableSet_lt (hAdapted s) measurable_const))
