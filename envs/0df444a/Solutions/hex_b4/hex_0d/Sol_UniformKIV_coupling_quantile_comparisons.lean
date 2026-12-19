-- Prove2me | solution 1 for UniformKIV.coupling_quantile_comparisons
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:01:05.306211+00:00
-- url     : https://prove2.me/submissions/b294ccaa-0d6a-4d2e-a7d8-8aa77fac8927

import Mathlib
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open MeasureTheory UniformKIV

theorem solution {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    (ν : Measure H) [IsProbabilityMeasure ν]
    (G : Ω → H) (hG : Measurable G) (b : H)
    (Bt : Ω → Ξ → H) (hBt : ∀ ω, Measurable (Bt ω))
    (π : Measure (Ω × H)) (hπ1 : π.map Prod.fst = P) (hπ2 : π.map Prod.snd = ν)
    (κ : Ω → Measure (Ξ × H)) (hκ : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ1 : ∀ ω, (κ ω).map Prod.fst = ρ) (hκ2 : ∀ ω, (κ ω).map Prod.snd = ν)
    (χ η Q R Bb L δ0 : ℝ) (hχ1 : χ < 1) (hη : 0 < η) (hηχ : η < χ)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hδ0 : 0 < δ0) (hL : 0 < L)
    (hGC : (π {p | Q < ‖G p.1 - p.2‖}).toReal ≤ η)
    (hBC : (P {ω | η < (κ ω {p | R < ‖p.2 - Bt ω p.1‖}).toReal}).toReal ≤ η)
    (hb : ‖b‖ ≤ Bb) (hVL : (ν {z | ‖z‖ < L}).toReal < 1 - χ - η) :
    ∃ qlo qhi : ℝ, L ≤ qlo ∧
      (∃ E : Set Ω, (P Eᶜ).toReal ≤ η ∧ ∀ ω ∈ E,
        qlo - (Q + R + Bb + δ0) ≤ upperQuantile (ρ.map fun ξ => ‖Bt ω ξ‖) χ ∧
        upperQuantile (ρ.map fun ξ => ‖Bt ω ξ‖) χ ≤ qhi + (Q + R + Bb + δ0)) ∧
      1 - χ - 2 * η ≤ (P {ω | ‖G ω + b‖ ≤ qlo + (Q + R + Bb + δ0)}).toReal ∧
      (P {ω | ‖G ω + b‖ ≤ qhi - (Q + R + Bb + δ0)}).toReal ≤ 1 - χ + 2 * η := by
  classical
  have hBb : 0 ≤ Bb := (norm_nonneg b).trans hb
  haveI : IsProbabilityMeasure π := by
    constructor
    have h := congrArg (fun m : Measure Ω => m Set.univ) hπ1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ] at h
    simpa using h
  have hnm : Measurable (fun z : H => ‖z‖) := continuous_norm.measurable
  set μN : Measure ℝ := ν.map (fun z => ‖z‖) with hμN
  haveI : IsProbabilityMeasure μN := Measure.isProbabilityMeasure_map hnm.aemeasurable
  set F : ℝ → ℝ := fun t => ProbabilityTheory.cdf μN t with hF
  have hFeq : ∀ t, F t = ν.real {z | ‖z‖ ≤ t} := by
    intro t
    simp only [hF, ProbabilityTheory.cdf_eq_real, hμN]
    rw [map_measureReal_apply hnm measurableSet_Iic]; rfl
  have hFlim : Filter.Tendsto F Filter.atTop (nhds 1) := ProbabilityTheory.tendsto_cdf_atTop μN
  have hTail : ∀ t, ν.real {z | t < ‖z‖} = 1 - F t := by
    intro t
    have hs : MeasurableSet {z : H | ‖z‖ ≤ t} := measurableSet_le hnm measurable_const
    have : {z : H | t < ‖z‖} = {z | ‖z‖ ≤ t}ᶜ := by ext; simp [not_le]
    rw [this, measureReal_compl hs, probReal_univ, hFeq]
  have hVL' : ν.real {z | ‖z‖ < L} < 1 - χ - η := hVL
  have hbelow : ∀ t, t < L → F t < 1 - χ - η := by
    intro t ht
    rw [hFeq]
    refine lt_of_le_of_lt (measureReal_mono ?_) hVL'
    intro z hz; exact lt_of_le_of_lt hz ht
  set S1 := {t : ℝ | 1 - χ - η ≤ F t} with hS1
  set S2 := {t : ℝ | 1 - χ + η ≤ F t} with hS2
  have hS2ne : S2.Nonempty := by
    have : ∀ᶠ t in Filter.atTop, 1 - χ + η < F t := hFlim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨t, ht⟩ := this.exists
    exact ⟨t, ht.le⟩
  have hS1ne : S1.Nonempty := by
    obtain ⟨t, ht⟩ := hS2ne
    exact ⟨t, by simp only [hS1, hS2, Set.mem_setOf_eq] at ht ⊢; linarith⟩
  have hLb : ∀ t, 1 - χ - η ≤ F t → L ≤ t := fun t ht =>
    not_lt.1 fun h => by linarith [hbelow t h]
  have hbdd1 : BddBelow S1 := ⟨L, fun t ht => hLb t ht⟩
  have hbdd2 : BddBelow S2 := ⟨L, fun t ht => hLb t (by simp only [hS2, Set.mem_setOf_eq] at ht; linarith)⟩
  obtain ⟨qlo, hqlo, hqlo'⟩ := Real.lt_sInf_add_pos hS1ne hδ0
  obtain ⟨qhi, hqhi, hqhi'⟩ := Real.lt_sInf_add_pos hS2ne hδ0
  have hqlo2 : 1 - χ - η ≤ F qlo := hqlo
  have hqhi2 : 1 - χ + η ≤ F qhi := hqhi
  have hGC' : π.real {p | Q < ‖G p.1 - p.2‖} ≤ η := hGC
  have hGbm : Measurable (fun ω => ‖G ω + b‖) :=
    (continuous_norm.comp (continuous_id.add continuous_const)).measurable.comp hG
  refine ⟨qlo, qhi, hLb qlo hqlo2, ?_, ?_, ?_⟩
  · refine ⟨{ω | (κ ω {p | R < ‖p.2 - Bt ω p.1‖}).toReal ≤ η}, ?_, ?_⟩
    · have : {ω | (κ ω {p | R < ‖p.2 - Bt ω p.1‖}).toReal ≤ η}ᶜ =
          {ω | η < (κ ω {p | R < ‖p.2 - Bt ω p.1‖}).toReal} := by ext; simp [not_le]
      rw [this]; exact hBC
    · intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      haveI := hκ ω
      have hbn : Measurable (fun ξ => ‖Bt ω ξ‖) := hnm.comp (hBt ω)
      have hρ : ∀ t, ((ρ.map fun ξ => ‖Bt ω ξ‖) (Set.Ioi t)).toReal =
          (κ ω).real {p | t < ‖Bt ω p.1‖} := by
        intro t
        rw [Measure.map_apply hbn measurableSet_Ioi, ← hκ1 ω,
          Measure.map_apply measurable_fst (hbn measurableSet_Ioi)]
        rfl
      have hν : ∀ s, ν.real {z | s < ‖z‖} = (κ ω).real {p | s < ‖p.2‖} := by
        intro s
        rw [← hκ2 ω, map_measureReal_apply measurable_snd (measurableSet_lt measurable_const hnm)]
        rfl
      have hω' : (κ ω).real {p | R < ‖p.2 - Bt ω p.1‖} ≤ η := hω
      have hup : qhi + R ∈ {t | 0 ≤ t ∧ ((ρ.map fun ξ => ‖Bt ω ξ‖) (Set.Ioi t)).toReal ≤ χ} := by
        refine ⟨by linarith [hLb qhi (by linarith)], ?_⟩
        rw [hρ]
        have hsub : {p : Ξ × H | qhi + R < ‖Bt ω p.1‖} ⊆
            {p | qhi < ‖p.2‖} ∪ {p | R < ‖p.2 - Bt ω p.1‖} := by
          intro p hp
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hc hp
          have := norm_sub_norm_le (Bt ω p.1) p.2
          rw [norm_sub_rev] at this
          linarith
        calc (κ ω).real {p | qhi + R < ‖Bt ω p.1‖}
            ≤ (κ ω).real ({p | qhi < ‖p.2‖} ∪ {p | R < ‖p.2 - Bt ω p.1‖}) := measureReal_mono hsub
          _ ≤ (κ ω).real {p | qhi < ‖p.2‖} + (κ ω).real {p | R < ‖p.2 - Bt ω p.1‖} :=
              measureReal_union_le _ _
          _ ≤ (1 - F qhi) + η := by rw [← hν, hTail]; linarith
          _ ≤ χ := by linarith
      unfold upperQuantile
      constructor
      · apply le_csInf ⟨_, hup⟩
        rintro t ⟨_, ht⟩
        rw [hρ] at ht
        have hsub : {p : Ξ × H | t + R < ‖p.2‖} ⊆
            {p | t < ‖Bt ω p.1‖} ∪ {p | R < ‖p.2 - Bt ω p.1‖} := by
          intro p hp
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hc hp
          have := norm_sub_norm_le p.2 (Bt ω p.1)
          linarith
        have h1 : 1 - F (t + R) ≤ χ + η := by
          rw [← hTail, hν]
          calc (κ ω).real {p | t + R < ‖p.2‖}
              ≤ (κ ω).real ({p | t < ‖Bt ω p.1‖} ∪ {p | R < ‖p.2 - Bt ω p.1‖}) :=
                measureReal_mono hsub
            _ ≤ (κ ω).real {p | t < ‖Bt ω p.1‖} + (κ ω).real {p | R < ‖p.2 - Bt ω p.1‖} :=
                measureReal_union_le _ _
            _ ≤ χ + η := by linarith
        have h2 : t + R ∈ S1 := by simp only [hS1, Set.mem_setOf_eq]; linarith
        have h3 := csInf_le hbdd1 h2
        linarith
      · exact (csInf_le ⟨0, fun t ht => ht.1⟩ hup).trans (by linarith)
  · set d := Q + R + Bb + δ0
    have hA : MeasurableSet {ω | ‖G ω + b‖ ≤ qlo + d} := measurableSet_le hGbm measurable_const
    have e1 : (P {ω | ‖G ω + b‖ ≤ qlo + d}).toReal =
        π.real (Prod.fst ⁻¹' {ω | ‖G ω + b‖ ≤ qlo + d}) := by
      rw [← hπ1, Measure.map_apply measurable_fst hA]; rfl
    have e2 : ν.real {z | ‖z‖ ≤ qlo} = π.real {p : Ω × H | ‖p.2‖ ≤ qlo} := by
      rw [← hπ2, map_measureReal_apply measurable_snd (measurableSet_le hnm measurable_const)]
      rfl
    have hsub : {p : Ω × H | ‖p.2‖ ≤ qlo} ⊆
        Prod.fst ⁻¹' {ω | ‖G ω + b‖ ≤ qlo + d} ∪ {p | Q < ‖G p.1 - p.2‖} := by
      intro p hp
      by_contra hc
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_setOf_eq, not_or, not_le] at hc hp
      have h1 := norm_add_le (G p.1) b
      have h2 := norm_sub_norm_le (G p.1) p.2
      linarith
    rw [e1]
    have := measureReal_mono (μ := π) hsub
    have h4 := measureReal_union_le (μ := π) (Prod.fst ⁻¹' {ω | ‖G ω + b‖ ≤ qlo + d})
      {p | Q < ‖G p.1 - p.2‖}
    rw [← e2, ← hFeq] at this
    linarith
  · set d := Q + R + Bb + δ0
    have hA : MeasurableSet {ω | ‖G ω + b‖ ≤ qhi - d} := measurableSet_le hGbm measurable_const
    have e1 : (P {ω | ‖G ω + b‖ ≤ qhi - d}).toReal =
        π.real (Prod.fst ⁻¹' {ω | ‖G ω + b‖ ≤ qhi - d}) := by
      rw [← hπ1, Measure.map_apply measurable_fst hA]; rfl
    have e2 : ν.real {z | ‖z‖ ≤ qhi - R - δ0} = π.real {p : Ω × H | ‖p.2‖ ≤ qhi - R - δ0} := by
      rw [← hπ2, map_measureReal_apply measurable_snd (measurableSet_le hnm measurable_const)]
      rfl
    have hsub : Prod.fst ⁻¹' {ω | ‖G ω + b‖ ≤ qhi - d} ⊆
        {p : Ω × H | ‖p.2‖ ≤ qhi - R - δ0} ∪ {p | Q < ‖G p.1 - p.2‖} := by
      intro p hp
      by_contra hc
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_setOf_eq, not_or, not_le] at hc hp
      have h1 : ‖G p.1‖ ≤ ‖G p.1 + b‖ + ‖b‖ := by simpa using norm_sub_le (G p.1 + b) b
      have h2 := norm_sub_norm_le p.2 (G p.1)
      rw [norm_sub_rev] at h2
      linarith
    have hnot : qhi - R - δ0 ∉ S2 := notMem_of_lt_csInf (by linarith) hbdd2
    have hF2 : F (qhi - R - δ0) < 1 - χ + η := by
      simp only [hS2, Set.mem_setOf_eq, not_le] at hnot; exact hnot
    rw [e1]
    have := measureReal_mono (μ := π) hsub
    have h4 := measureReal_union_le (μ := π) {p : Ω × H | ‖p.2‖ ≤ qhi - R - δ0}
      {p | Q < ‖G p.1 - p.2‖}
    rw [← e2, ← hFeq] at h4
    linarith
