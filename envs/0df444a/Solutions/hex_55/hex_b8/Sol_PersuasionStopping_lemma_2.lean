-- Prove2me | solution 1 for PersuasionStopping.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:51:57.206922+00:00
-- url     : https://prove2.me/submissions/f7de15ac-bec6-4be3-863c-11cb2a8fc852

import Mathlib
import Definitions.hex_6a.hex_ba.Def_PersuasionStopping_Strategy

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open PersuasionStopping

private lemma ae_inSupport {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : Measure X) :
    ∀ᵐ p ∂f, InSupport f p := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  have hsub : {p : X | ¬ InSupport f p} ⊆ ⋃ b ∈ {b ∈ B | f b = 0}, b := by
    intro p hp
    simp only [InSupport, not_forall, not_lt, nonpos_iff_eq_zero] at hp
    rcases hp with ⟨s, hs, hfs⟩
    rcases hB.mem_nhds_iff.mp hs with ⟨b, hbB, hpb, hbs⟩
    exact mem_iUnion₂.2 ⟨b, ⟨hbB, measure_mono_null hbs hfs⟩, hpb⟩
  have hnull : f (⋃ b ∈ {b ∈ B | f b = 0}, b) = 0 := by
    rw [measure_biUnion_null_iff (hBc.mono fun _ h => h.1)]
    intro b hb
    exact hb.2
  rw [ae_iff]
  exact measure_mono_null hsub hnull

private lemma inSupport_mem_D {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {p : (Θ → ℝ) × ℝ}
    (hp : InSupport f p) : p ∈ M.D := by
  by_contra hnot
  have hclosed : IsClosed M.D := (isClosed_stdSimplex ℝ Θ).prod isClosed_Icc
  have hpos : 0 < f M.Dᶜ := hp M.Dᶜ (hclosed.isOpen_compl.mem_nhds hnot)
  rw [hf.2.1] at hpos
  exact lt_irrefl 0 hpos

private lemma contBeliefN_mem_simplex {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {s : ℝ}
    (hpos : 0 < f {q | s < q.2}) : contBeliefN f s ∈ stdSimplex ℝ Θ := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  set S : Set ((Θ → ℝ) × ℝ) := {q | s < q.2}
  have hr_pos : 0 < f.real S := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top f S)
  have hint : ∀ θ, Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) (f.restrict S) := fun θ =>
    Integrable.of_bound ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable 1
      (ae_restrict_of_ae (hfD.mono fun p hp => by
        rw [Real.norm_of_nonneg (hp.1.1 θ)]
        exact (Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le))
  refine ⟨fun θ => ?_, ?_⟩
  · simp only [contBeliefN, Pi.smul_apply, smul_eq_mul, contBelief]
    refine mul_nonneg (inv_nonneg.2 hr_pos.le) ?_
    exact setIntegral_nonneg_of_ae (hfD.mono fun p hp => hp.1.1 θ)
  · simp only [contBeliefN, Pi.smul_apply, smul_eq_mul, contBelief, ← Finset.mul_sum]
    rw [← integral_finsetSum _ fun θ _ => hint θ]
    have hsum1 : ∫ p in S, (∑ θ, p.1 θ) ∂f = f.real S := by
      have hcongr : ∫ p in S, (∑ θ, p.1 θ) ∂f = ∫ _p in S, (1 : ℝ) ∂f :=
        integral_congr_ae (ae_restrict_of_ae (hfD.mono fun p hp => hp.1.2))
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
    rw [hsum1, inv_mul_cancel₀ hr_pos.ne']

private lemma tendsto_contBeliefN_right {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {t₀ : ℝ}
    (hpos : 0 < f {q | t₀ < q.2}) :
    Tendsto (contBeliefN f) (𝓝[Ici t₀] t₀) (𝓝 (contBeliefN f t₀)) := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hm_tend : Tendsto (fun s => f.real {q : (Θ → ℝ) × ℝ | s < q.2})
      (𝓝[Ici t₀] t₀) (𝓝 (f.real {q : (Θ → ℝ) × ℝ | t₀ < q.2})) := by
    have h_ind_meas : ∀ᶠ s in 𝓝[Ici t₀] t₀,
        AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q) f :=
      Eventually.of_forall fun s =>
        aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[Ici t₀] t₀, ∀ᵐ q ∂f,
        ‖({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q‖ ≤ 1 :=
      Eventually.of_forall fun s => Eventually.of_forall fun q => by
        by_cases hq : s < q.2 <;> simp [hq]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q)
        (𝓝[Ici t₀] t₀)
        (𝓝 (({q : (Θ → ℝ) × ℝ | t₀ < q.2}).indicator (fun _ => (1 : ℝ)) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ < q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with s hs
        simp [hq, mem_Iio.1 hs]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ s < q.2 := fun h => hq (lt_of_le_of_lt hs h)
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      setIntegral_const, smul_eq_mul, mul_one] at h_int
    exact h_int
  have hb_tend : Tendsto (contBelief f) (𝓝[Ici t₀] t₀) (𝓝 (contBelief f t₀)) := by
    rw [tendsto_pi_nhds]
    intro θ
    have hF_meas : AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => q.1 θ) f :=
      ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable
    have h_ind_meas : ∀ᶠ s in 𝓝[Ici t₀] t₀,
        AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q) f :=
      Eventually.of_forall fun s => hF_meas.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[Ici t₀] t₀, ∀ᵐ q ∂f,
        ‖({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q‖ ≤ 1 := by
      refine Eventually.of_forall fun s => hfD.mono fun q hq => ?_
      by_cases hs : s < q.2
      · have hmem : q ∈ ({q : (Θ → ℝ) × ℝ | s < q.2} : Set _) := hs
        rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (hq.1.1 θ)]
        exact (Finset.single_le_sum (fun θ' _ => hq.1.1 θ') (Finset.mem_univ θ)).trans hq.1.2.le
      · simp [hs]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q)
        (𝓝[Ici t₀] t₀)
        (𝓝 (({q : (Θ → ℝ) × ℝ | t₀ < q.2}).indicator (fun q => q.1 θ) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ < q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with s hs
        simp [hq, mem_Iio.1 hs]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ s < q.2 := fun h => hq (lt_of_le_of_lt hs h)
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd)] at h_int
    exact h_int
  have hr_pos : f.real {q : (Θ → ℝ) × ℝ | t₀ < q.2} ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top f _)).ne'
  exact (hm_tend.inv₀ hr_pos).smul hb_tend

private lemma tendsto_contBeliefN_left {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {t₀ : ℝ}
    (hpos : 0 < f {q | t₀ ≤ q.2}) :
    Tendsto (contBeliefN f) (𝓝[<] t₀)
      (𝓝 ((f.real {q | t₀ ≤ q.2})⁻¹ • fun θ => ∫ q in {q | t₀ ≤ q.2}, q.1 θ ∂f)) := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hm_tend : Tendsto (fun s => f.real {q : (Θ → ℝ) × ℝ | s < q.2})
      (𝓝[<] t₀) (𝓝 (f.real {q : (Θ → ℝ) × ℝ | t₀ ≤ q.2})) := by
    have h_ind_meas : ∀ᶠ s in 𝓝[<] t₀,
        AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q) f :=
      Eventually.of_forall fun s =>
        aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[<] t₀, ∀ᵐ q ∂f,
        ‖({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q‖ ≤ 1 :=
      Eventually.of_forall fun s => Eventually.of_forall fun q => by
        by_cases hq : s < q.2 <;> simp [hq]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q)
        (𝓝[<] t₀)
        (𝓝 (({q : (Θ → ℝ) × ℝ | t₀ ≤ q.2}).indicator (fun _ => (1 : ℝ)) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ ≤ q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsq : s < q.2 := lt_of_lt_of_le (mem_Iio.1 hs) hq
        simp [hq, hsq]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 hq))] with s hs
        have hns : ¬ s < q.2 := not_lt.2 (mem_Ioi.1 hs).le
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      integral_indicator (measurableSet_le measurable_const measurable_snd),
      setIntegral_const, smul_eq_mul, mul_one] at h_int
    exact h_int
  have hb_tend : Tendsto (contBelief f) (𝓝[<] t₀)
      (𝓝 (fun θ => ∫ q in {q : (Θ → ℝ) × ℝ | t₀ ≤ q.2}, q.1 θ ∂f)) := by
    rw [tendsto_pi_nhds]
    intro θ
    have hF_meas : AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => q.1 θ) f :=
      ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable
    have h_ind_meas : ∀ᶠ s in 𝓝[<] t₀,
        AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q) f :=
      Eventually.of_forall fun s => hF_meas.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[<] t₀, ∀ᵐ q ∂f,
        ‖({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q‖ ≤ 1 := by
      refine Eventually.of_forall fun s => hfD.mono fun q hq => ?_
      by_cases hs : s < q.2
      · have hmem : q ∈ ({q : (Θ → ℝ) × ℝ | s < q.2} : Set _) := hs
        rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (hq.1.1 θ)]
        exact (Finset.single_le_sum (fun θ' _ => hq.1.1 θ') (Finset.mem_univ θ)).trans hq.1.2.le
      · simp [hs]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q)
        (𝓝[<] t₀)
        (𝓝 (({q : (Θ → ℝ) × ℝ | t₀ ≤ q.2}).indicator (fun q => q.1 θ) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ ≤ q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsq : s < q.2 := lt_of_lt_of_le (mem_Iio.1 hs) hq
        simp [hq, hsq]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 hq))] with s hs
        have hns : ¬ s < q.2 := not_lt.2 (mem_Ioi.1 hs).le
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      integral_indicator (measurableSet_le measurable_const measurable_snd)] at h_int
    exact h_int
  have hr_pos : f.real {q : (Θ → ℝ) × ℝ | t₀ ≤ q.2} ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top f _)).ne'
  exact (hm_tend.inv₀ hr_pos).smul hb_tend

private lemma continuousAt_contBeliefN_of_no_atom {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {t₀ : ℝ}
    (hpos : 0 < f {q | t₀ < q.2}) (hno : f {q | q.2 = t₀} = 0) :
    ContinuousAt (contBeliefN f) t₀ := by
  have hr := tendsto_contBeliefN_right M hf hpos
  have hpos_le : 0 < f {q | t₀ ≤ q.2} :=
    hpos.trans_le (measure_mono fun q (h : t₀ < q.2) => show t₀ ≤ q.2 from h.le)
  have hl := tendsto_contBeliefN_left M hf hpos_le
  have hset_ae : ({q : (Θ → ℝ) × ℝ | t₀ ≤ q.2} : Set _) =ᵐ[f] {q | t₀ < q.2} := by
    have hdiff : ({q : (Θ → ℝ) × ℝ | t₀ ≤ q.2} \ {q | t₀ < q.2}) = {q | q.2 = t₀} := by
      ext q; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, le_iff_lt_or_eq]; constructor <;> intro h
      · exact (h.1.resolve_left h.2).symm
      · exact ⟨Or.inr h.symm, not_lt.2 h.le⟩
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [hdiff]; exact hno
    · have hsub : ({q : (Θ → ℝ) × ℝ | t₀ < q.2} \ {q | t₀ ≤ q.2}) ⊆ ∅ :=
        fun q ⟨(h1 : t₀ < q.2), (h2 : ¬ t₀ ≤ q.2)⟩ => h2 h1.le
      exact measure_mono_null hsub measure_empty
  have hm_eq : f.real {q : (Θ → ℝ) × ℝ | t₀ ≤ q.2} = f.real {q | t₀ < q.2} := by
    simp only [measureReal_def, measure_congr hset_ae]
  have hb_eq : (fun θ => ∫ q in {q : (Θ → ℝ) × ℝ | t₀ ≤ q.2}, q.1 θ ∂f) = contBelief f t₀ := by
    ext θ
    exact setIntegral_congr_set hset_ae
  rw [hm_eq, hb_eq] at hl
  change Tendsto (contBeliefN f) (𝓝 t₀) (𝓝 (contBeliefN f t₀))
  rw [← nhdsWithin_univ, ← Iio_union_Ici, nhdsWithin_union]
  exact hl.sup hr

private lemma j1Dist_symm {Tbar : ℝ} {X : Type} [PseudoEMetricSpace X]
    (x y : SkPath Tbar X) : j1Dist x y = j1Dist y x := by
  suffices h : ∀ (a b : SkPath Tbar X), j1Dist a b ≤ j1Dist b a from
    le_antisymm (h x y) (h y x)
  intro a b
  rw [j1Dist, j1Dist]
  refine le_iInf fun l => le_iInf fun hl => ?_
  have hl_inv : Monotone l.symm := fun s t hst => by
    by_contra hlt
    have hle := hl (not_le.1 hlt).le
    simp only [l.apply_symm_apply] at hle
    have heq : s = t := le_antisymm hst hle
    exact lt_irrefl _ (heq ▸ not_le.1 hlt)
  refine (iInf₂_le l.symm hl_inv).trans_eq ?_
  congr 1
  · apply le_antisymm
    · refine iSup_le fun t => ?_
      simpa [edist_comm] using le_iSup (fun s => edist (l s) s) (l.symm t)
    · refine iSup_le fun t => ?_
      simpa [edist_comm] using le_iSup (fun s => edist (l.symm s) s) (l t)
  · apply le_antisymm
    · refine iSup_le fun t => ?_
      simpa [edist_comm] using le_iSup (fun s => edist (b (l s)) (a s)) (l.symm t)
    · refine iSup_le fun t => ?_
      simpa [edist_comm] using le_iSup (fun s => edist (a (l.symm s)) (b s)) (l t)

private lemma j1Dist_triangle {Tbar : ℝ} {X : Type} [PseudoEMetricSpace X]
    (x y z : SkPath Tbar X) : j1Dist x z ≤ j1Dist x y + j1Dist y z := by
  have h12 : ∀ (l₁ l₂ : Icc (0 : ℝ) Tbar ≃ₜ Icc (0 : ℝ) Tbar),
      Monotone l₁ → Monotone l₂ →
      j1Dist x z ≤
        max (⨆ t, edist (l₁ t) t) (⨆ t, edist (x (l₁ t)) (y t)) +
        max (⨆ t, edist (l₂ t) t) (⨆ t, edist (y (l₂ t)) (z t)) := by
    intro l₁ l₂ hl₁ hl₂
    let l : Icc (0 : ℝ) Tbar ≃ₜ Icc (0 : ℝ) Tbar := l₂.trans l₁
    have hl : Monotone l := hl₁.comp hl₂
    refine (iInf₂_le l hl).trans ?_
    refine max_le ?_ ?_
    · refine iSup_le fun t => ?_
      calc edist (l₁ (l₂ t)) t
          ≤ edist (l₁ (l₂ t)) (l₂ t) + edist (l₂ t) t := edist_triangle _ _ _
        _ ≤ (⨆ s, edist (l₁ s) s) + (⨆ s, edist (l₂ s) s) :=
            add_le_add (le_iSup (fun s => edist (l₁ s) s) (l₂ t))
              (le_iSup (fun s => edist (l₂ s) s) t)
        _ ≤ max (⨆ s, edist (l₁ s) s) (⨆ s, edist (x (l₁ s)) (y s)) +
            max (⨆ s, edist (l₂ s) s) (⨆ s, edist (y (l₂ s)) (z s)) :=
            add_le_add (le_max_left _ _) (le_max_left _ _)
    · refine iSup_le fun t => ?_
      calc edist (x (l₁ (l₂ t))) (z t)
          ≤ edist (x (l₁ (l₂ t))) (y (l₂ t)) + edist (y (l₂ t)) (z t) := edist_triangle _ _ _
        _ ≤ (⨆ s, edist (x (l₁ s)) (y s)) + (⨆ s, edist (y (l₂ s)) (z s)) :=
            add_le_add (le_iSup (fun s => edist (x (l₁ s)) (y s)) (l₂ t))
              (le_iSup (fun s => edist (y (l₂ s)) (z s)) t)
        _ ≤ max (⨆ s, edist (l₁ s) s) (⨆ s, edist (x (l₁ s)) (y s)) +
            max (⨆ s, edist (l₂ s) s) (⨆ s, edist (y (l₂ s)) (z s)) :=
            add_le_add (le_max_right _ _) (le_max_right _ _)
  rw [j1Dist, j1Dist, j1Dist]
  rw [ENNReal.iInf_add]
  refine le_iInf fun l₁ => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hl₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun l₂ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hl₂ => h12 l₁ l₂ hl₁ hl₂

private lemma tendsto_skPath_of_j1Dist {Tbar : ℝ} {X α : Type} [PseudoEMetricSpace X]
    {F : Filter α} {g : α → SkPath Tbar X} {y : SkPath Tbar X}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ a in F, j1Dist y (g a) < ε) :
    Tendsto g F (𝓝 y) := by
  change Tendsto g F (@nhds _ (TopologicalSpace.generateFrom _) y)
  rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
  intro S hS hyS
  rcases hS with ⟨x, ε, hε, rfl⟩
  have hyε : j1Dist x y < ε := hyS
  have hdiff : 0 < ε - j1Dist x y := tsub_pos_of_lt hyε
  filter_upwards [h (ε - j1Dist x y) hdiff] with a ha
  show j1Dist x (g a) < ε
  calc j1Dist x (g a) ≤ j1Dist x y + j1Dist y (g a) := j1Dist_triangle x y (g a)
    _ < j1Dist x y + (ε - j1Dist x y) := ENNReal.add_lt_add_left (hyε.trans_le le_top).ne ha
    _ = ε := add_tsub_cancel_of_le hyε.le

private lemma continuous_skPath_of_j1Dist {α : Type} [TopologicalSpace α] {Tbar : ℝ}
    {X : Type} [PseudoEMetricSpace X] {g : α → SkPath Tbar X}
    (h : ∀ a₀ : α, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ a in 𝓝 a₀, j1Dist (g a₀) (g a) < ε) :
    @Continuous α (SkPath Tbar X) _ instTopologicalSpaceSkPath g :=
  @continuous_iff_continuousAt α (SkPath Tbar X) _ instTopologicalSpaceSkPath g |>.2 fun a₀ =>
    tendsto_skPath_of_j1Dist (h a₀)

private lemma continuous_prodMk_skPath {α : Type} [TopologicalSpace α] {Tbar : ℝ}
    {X : Type} [PseudoEMetricSpace X] {f : α → SkPath Tbar X} {g : α → ℝ}
    (hf : @Continuous α (SkPath Tbar X) _ instTopologicalSpaceSkPath f) (hg : Continuous g) :
    @Continuous α (SkPath Tbar X × ℝ) _
      (@instTopologicalSpaceProd (SkPath Tbar X) ℝ instTopologicalSpaceSkPath _)
      (fun a => (f a, g a)) :=
  @Continuous.prodMk (SkPath Tbar X) ℝ α instTopologicalSpaceSkPath _ _ f g hf hg

private noncomputable def pwlFun (a t₀ t b s : ℝ) : ℝ :=
  if s ≤ a then s
  else if s ≤ t₀ then a + (t - a) / (t₀ - a) * (s - a)
  else if s ≤ b then t + (b - t) / (b - t₀) * (s - t₀)
  else s

private lemma pwlFun_continuous {a t₀ t b : ℝ} (ha : a < t₀) (hb : t₀ < b) :
    Continuous (pwlFun a t₀ t b) := by
  unfold pwlFun
  refine Continuous.if_le continuous_id ?_ continuous_id continuous_const fun s hs => ?_
  · refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun s hs => ?_
    · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    · refine Continuous.if_le ?_ continuous_id continuous_id continuous_const fun s hs => ?_
      · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      · rw [hs, div_mul_cancel₀ _ (sub_ne_zero.2 hb.ne')]
        ring
    · rw [hs, div_mul_cancel₀ _ (sub_ne_zero.2 ha.ne'), if_pos hb.le, sub_self, mul_zero, add_zero]
      ring
  · rw [hs, if_pos ha.le, sub_self, mul_zero, add_zero]

private lemma pwlFun_strictMono {a t₀ t b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hat : a < t) (htb : t < b) : StrictMono (pwlFun a t₀ t b) := by
  have hslope1 : 0 < (t - a) / (t₀ - a) := div_pos (sub_pos.2 hat) (sub_pos.2 ha)
  have hslope2 : 0 < (b - t) / (b - t₀) := div_pos (sub_pos.2 htb) (sub_pos.2 hb)
  have hgt_a : ∀ s, a < s → s ≤ t₀ → a < a + (t - a) / (t₀ - a) * (s - a) := fun s hs _ =>
    lt_add_of_pos_right a (mul_pos hslope1 (sub_pos.2 hs))
  have hle_t : ∀ s, s ≤ t₀ → a + (t - a) / (t₀ - a) * (s - a) ≤ t := fun s hs => by
    have : (t - a) / (t₀ - a) * (s - a) ≤ (t - a) / (t₀ - a) * (t₀ - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hs a) hslope1.le
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 ha.ne')] at this
    linarith
  have hgt_t : ∀ s, t₀ < s → t < t + (b - t) / (b - t₀) * (s - t₀) := fun s hs =>
    lt_add_of_pos_right t (mul_pos hslope2 (sub_pos.2 hs))
  have hle_b : ∀ s, s ≤ b → t + (b - t) / (b - t₀) * (s - t₀) ≤ b := fun s hs => by
    have : (b - t) / (b - t₀) * (s - t₀) ≤ (b - t) / (b - t₀) * (b - t₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hs t₀) hslope2.le
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hb.ne')] at this
    linarith
  intro s₁ s₂ hlt
  unfold pwlFun
  by_cases hs1a : s₁ ≤ a <;> by_cases hs2a : s₂ ≤ a
  · simp [hs1a, hs2a, hlt]
  · simp only [if_pos hs1a, if_neg hs2a]
    by_cases hs2t₀ : s₂ ≤ t₀
    · simp only [if_pos hs2t₀]
      exact hs1a.trans_lt (hgt_a s₂ (not_le.1 hs2a) hs2t₀)
    · by_cases hs2b : s₂ ≤ b
      · simp only [if_neg hs2t₀, if_pos hs2b]
        exact hs1a.trans_lt (hat.trans (hgt_t s₂ (not_le.1 hs2t₀)))
      · simp only [if_neg hs2t₀, if_neg hs2b]
        exact hs1a.trans_lt ((ha.trans hb).trans (not_le.1 hs2b))
  · exfalso; linarith
  · simp only [if_neg hs1a, if_neg hs2a]
    by_cases hs1t₀ : s₁ ≤ t₀ <;> by_cases hs2t₀ : s₂ ≤ t₀
    · simp only [if_pos hs1t₀, if_pos hs2t₀]
      nlinarith
    · simp only [if_pos hs1t₀, if_neg hs2t₀]
      by_cases hs2b : s₂ ≤ b
      · simp only [if_pos hs2b]
        exact (hle_t s₁ hs1t₀).trans_lt (hgt_t s₂ (not_le.1 hs2t₀))
      · simp only [if_neg hs2b]
        exact (hle_t s₁ hs1t₀).trans_lt (htb.trans (not_le.1 hs2b))
    · exfalso; linarith
    · simp only [if_neg hs1t₀, if_neg hs2t₀]
      by_cases hs1b : s₁ ≤ b <;> by_cases hs2b : s₂ ≤ b
      · simp only [if_pos hs1b, if_pos hs2b]
        nlinarith
      · simp only [if_pos hs1b, if_neg hs2b]
        exact (hle_b s₁ hs1b).trans_lt (not_le.1 hs2b)
      · exfalso; linarith
      · simp only [if_neg hs1b, if_neg hs2b, hlt]

private lemma pwlFun_inv {a t₀ t b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hat : a < t) (htb : t < b) (s : ℝ) :
    pwlFun a t t₀ b (pwlFun a t₀ t b s) = s := by
  have h1 : 0 < t₀ - a := sub_pos.2 ha
  have h2 : 0 < b - t₀ := sub_pos.2 hb
  have h3 : 0 < t - a := sub_pos.2 hat
  have h4 : 0 < b - t := sub_pos.2 htb
  unfold pwlFun
  by_cases hsa : s ≤ a
  · simp [hsa]
  · have ha_lt : a < s := not_le.1 hsa
    by_cases hst₀ : s ≤ t₀
    · have hval_gt : a < a + (t - a) / (t₀ - a) * (s - a) :=
        lt_add_of_pos_right a (mul_pos (div_pos h3 h1) (sub_pos.2 ha_lt))
      have hval_le : a + (t - a) / (t₀ - a) * (s - a) ≤ t := by
        have : (t - a) / (t₀ - a) * (s - a) ≤ (t - a) / (t₀ - a) * (t₀ - a) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hst₀ a) (div_pos h3 h1).le
        rw [div_mul_cancel₀ _ h1.ne'] at this
        linarith
      simp only [if_neg hsa, if_pos hst₀, if_neg hval_gt.not_ge, if_pos hval_le]
      field_simp [h1.ne', h3.ne']
      ring
    · have ht₀_lt : t₀ < s := not_le.1 hst₀
      by_cases hsb : s ≤ b
      · have hval_gt : t < t + (b - t) / (b - t₀) * (s - t₀) :=
          lt_add_of_pos_right t (mul_pos (div_pos h4 h2) (sub_pos.2 ht₀_lt))
        have hval_le : t + (b - t) / (b - t₀) * (s - t₀) ≤ b := by
          have : (b - t) / (b - t₀) * (s - t₀) ≤ (b - t) / (b - t₀) * (b - t₀) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hsb t₀) (div_pos h4 h2).le
          rw [div_mul_cancel₀ _ h2.ne'] at this
          linarith
        simp only [if_neg hsa, if_neg hst₀, if_pos hsb,
          if_neg (hat.trans hval_gt).not_ge, if_neg hval_gt.not_ge, if_pos hval_le]
        field_simp [h2.ne', h4.ne']
        ring
      · have hb_lt : b < s := not_le.1 hsb
        simp only [if_neg hsa, if_neg hst₀, if_neg hsb, if_neg (htb.trans hb_lt).not_ge]

private noncomputable def pwlHomeo {Tbar : ℝ} (a t₀ t b : ℝ)
    (ha0 : 0 ≤ a) (ha : a < t₀) (hb : t₀ < b) (hbT : b ≤ Tbar)
    (hat : a < t) (htb : t < b) :
    Icc (0 : ℝ) Tbar ≃ₜ Icc (0 : ℝ) Tbar :=
  let fwd : Icc (0 : ℝ) Tbar → Icc (0 : ℝ) Tbar := fun s =>
    ⟨pwlFun a t₀ t b s.1, by
      have hm := (pwlFun_strictMono ha hb hat htb).monotone
      have h0 : pwlFun a t₀ t b 0 = 0 := by unfold pwlFun; simp [ha0]
      have hT : pwlFun a t₀ t b Tbar = Tbar := by
        unfold pwlFun
        have h1 : ¬ Tbar ≤ a := ((ha.trans hb).trans_le hbT).not_ge
        have h2 : ¬ Tbar ≤ t₀ := (hb.trans_le hbT).not_ge
        rw [if_neg h1, if_neg h2]
        split_ifs with c3
        · have hTb : Tbar = b := le_antisymm c3 hbT
          rw [hTb, div_mul_cancel₀ _ (sub_ne_zero.2 hb.ne')]
          ring
        · rfl
      exact ⟨h0.symm.trans_le (hm s.2.1), (hm s.2.2).trans_eq hT⟩⟩
  let bwd : Icc (0 : ℝ) Tbar → Icc (0 : ℝ) Tbar := fun s =>
    ⟨pwlFun a t t₀ b s.1, by
      have hm := (pwlFun_strictMono hat htb ha hb).monotone
      have h0 : pwlFun a t t₀ b 0 = 0 := by unfold pwlFun; simp [ha0]
      have hT : pwlFun a t t₀ b Tbar = Tbar := by
        unfold pwlFun
        have h1 : ¬ Tbar ≤ a := ((hat.trans htb).trans_le hbT).not_ge
        have h2 : ¬ Tbar ≤ t := (htb.trans_le hbT).not_ge
        rw [if_neg h1, if_neg h2]
        split_ifs with c3
        · have hTb : Tbar = b := le_antisymm c3 hbT
          rw [hTb, div_mul_cancel₀ _ (sub_ne_zero.2 htb.ne')]
          ring
        · rfl
      exact ⟨h0.symm.trans_le (hm s.2.1), (hm s.2.2).trans_eq hT⟩⟩
  { toFun := fwd
    invFun := bwd
    left_inv := fun s => Subtype.ext (pwlFun_inv ha hb hat htb s.1)
    right_inv := fun s => Subtype.ext (pwlFun_inv hat htb ha hb s.1)
    continuous_toFun := ((pwlFun_continuous ha hb).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((pwlFun_continuous hat htb).comp continuous_subtype_val).subtype_mk _ }

private lemma pwlFun_sub_abs_le {a t₀ t b s : ℝ} (ha : a < t₀) (hb : t₀ < b) :
    |pwlFun a t₀ t b s - s| ≤ |t - t₀| := by
  unfold pwlFun
  split_ifs with h1 h2 h3
  · simp
  · have hpos : 0 < t₀ - a := sub_pos.2 ha
    have hle1 : 0 ≤ s - a := sub_nonneg.2 (not_le.1 h1).le
    have hle2 : s - a ≤ t₀ - a := sub_le_sub_right h2 a
    have hfrac : (s - a) / (t₀ - a) ≤ 1 := (div_le_one hpos).2 hle2
    have hfrac0 : 0 ≤ (s - a) / (t₀ - a) := div_nonneg hle1 hpos.le
    have heq : a + (t - a) / (t₀ - a) * (s - a) - s = (t - t₀) * ((s - a) / (t₀ - a)) := by
      field_simp [hpos.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg hfrac0]
    exact mul_le_of_le_one_right (abs_nonneg _) hfrac
  · have hpos : 0 < b - t₀ := sub_pos.2 hb
    have hle1 : 0 ≤ b - s := sub_nonneg.2 h3
    have hle2 : b - s ≤ b - t₀ := sub_le_sub_left (not_le.1 h2).le b
    have hfrac : (b - s) / (b - t₀) ≤ 1 := (div_le_one hpos).2 hle2
    have hfrac0 : 0 ≤ (b - s) / (b - t₀) := div_nonneg hle1 hpos.le
    have heq : t + (b - t) / (b - t₀) * (s - t₀) - s = (t - t₀) * ((b - s) / (b - t₀)) := by
      field_simp [hpos.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg hfrac0]
    exact mul_le_of_le_one_right (abs_nonneg _) hfrac
  · simp

private lemma countable_atoms_snd {Θ : Type} [Fintype Θ] (f : Measure ((Θ → ℝ) × ℝ))
    [IsFiniteMeasure f] :
    Set.Countable {t : ℝ | 0 < f {p | p.2 = t}} := by
  have heq : {t : ℝ | 0 < f {p | p.2 = t}} =
      ⋃ n : ℕ, {t : ℝ | (1 : ℝ≥0∞) / (n + 1) ≤ f {p | p.2 = t}} := by
    ext t
    simp only [Set.mem_setOf_eq, mem_iUnion]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt ht.ne'
      refine ⟨n, le_trans ?_ hn.le⟩
      rw [one_div]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · exact ENNReal.inv_le_inv.2 (by norm_cast; omega)
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (ENNReal.div_pos one_ne_zero (by simp)) hn
  rw [heq]
  refine Set.countable_iUnion fun n => ?_
  by_contra hinf
  have hinf' : Set.Infinite {t : ℝ | (1 : ℝ≥0∞) / (n + 1) ≤ f {p | p.2 = t}} :=
    fun hfin => hinf hfin.countable
  obtain ⟨m, hm⟩ := exists_nat_gt (f.real univ * (n + 1))
  obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq m
  have hdisj : (F : Set ℝ).PairwiseDisjoint fun t => ({p : (Θ → ℝ) × ℝ | p.2 = t} : Set _) := by
    intro t₁ _ t₂ _ hne
    simp only [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    exact hne (hp1.symm.trans hp2)
  have hmeas : ∀ t ∈ F, MeasurableSet ({p : (Θ → ℝ) × ℝ | p.2 = t}) := fun t _ =>
    measurable_snd (measurableSet_singleton t)
  have hsum_le : ∑ t ∈ F, f {p : (Θ → ℝ) × ℝ | p.2 = t} ≤ f univ := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono (subset_univ _)
  have hcard_le : (F.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1)) ≤ f univ := by
    calc (F.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1))
        = ∑ _t ∈ F, ((1 : ℝ≥0∞) / (n + 1)) := by simp
      _ ≤ ∑ t ∈ F, f {p | p.2 = t} := Finset.sum_le_sum fun t ht => hF_sub ht
      _ ≤ f univ := hsum_le
  have hreal : (m : ℝ) * (1 / ((n : ℝ) + 1)) ≤ f.real univ := by
    have h1 := ENNReal.toReal_mono (measure_ne_top f univ) hcard_le
    rw [hF_card] at h1
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_add] using h1
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (m : ℝ) ≤ f.real univ * (n + 1) := by
    rwa [mul_one_div, div_le_iff₀ hpos] at hreal
  linarith

theorem solution {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) :
    (∀ᵐ p ∂f, IsCadlagOn M.Tbar (simplePath f p) ∧ ∀ s ∈ M.T, simplePath f p s ∈ stdSimplex ℝ Θ) ∧
      @Measurable {p : (Θ → ℝ) × ℝ // p ∈ M.D ∧ p.2 ≤ Model.supTime f}
        (SkPath M.Tbar (Θ → ℝ) × ℝ) _ (borel (SkPath M.Tbar (Θ → ℝ) × ℝ))
        (fun q => M.pathMap f q.1) := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hfSupp : ∀ᵐ p ∂f, InSupport f p := ae_inSupport f
  have hsup_bdd : BddAbove {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)} := by
    refine ⟨M.Tbar, ?_⟩
    rintro t ⟨μ, hμ⟩
    exact (inSupport_mem_D M hf hμ).2.2
  have hsup_nonempty : {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)}.Nonempty := by
    have hex : ∃ p, InSupport f p := hfSupp.exists
    rcases hex with ⟨p, hp⟩
    exact ⟨p.2, p.1, hp⟩
  have hsup_le_Tbar : Model.supTime f ≤ M.Tbar := csSup_le hsup_nonempty fun t ⟨μ, hμ⟩ =>
    (inSupport_mem_D M hf hμ).2.2
  have h0_le_sup : 0 ≤ Model.supTime f := by
    rcases hsup_nonempty with ⟨t, μ, hμ⟩
    exact (inSupport_mem_D M hf hμ).2.1.trans (le_csSup hsup_bdd ⟨μ, hμ⟩)
  have h_pos_of_lt_sup : ∀ s, s < Model.supTime f → 0 < f {q | s < q.2} := by
    intro s hs
    rw [Model.supTime, lt_csSup_iff hsup_bdd hsup_nonempty] at hs
    rcases hs with ⟨t', ⟨μ', hμ'⟩, hst'⟩
    exact hμ' {q | s < q.2} ((isOpen_lt continuous_const continuous_snd).mem_nhds hst')
  constructor
  · have hae_good : ∀ᵐ p ∂f, p ∈ M.D ∧ p.2 ≤ Model.supTime f ∧
        (p.2 = Model.supTime f → 0 < f {q | q.2 = Model.supTime f}) := by
      have hae_sup : ∀ᵐ p ∂f, p.2 ≤ Model.supTime f :=
        hfSupp.mono fun p hp => le_csSup hsup_bdd ⟨p.1, hp⟩
      have hae_top : ∀ᵐ p ∂f, p.2 = Model.supTime f → 0 < f {q | q.2 = Model.supTime f} := by
        by_cases h0 : f {q | q.2 = Model.supTime f} = 0
        · have hne : ∀ᵐ p ∂f, p.2 ≠ Model.supTime f := by
            rw [ae_iff]; convert h0 using 2; ext p; simp
          exact hne.mono fun p hp heq => absurd heq hp
        · exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.2 h0
      exact hfD.and (hae_sup.and hae_top)
    filter_upwards [hae_good] with p ⟨hpD, hp_le, hp_top⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro t ht
      by_cases htp : t < p.2
      · have hpos_t : 0 < f {q | t < q.2} := h_pos_of_lt_sup t (htp.trans_le hp_le)
        have hcont := tendsto_contBeliefN_right M hf hpos_t
        have hev : ∀ᶠ s in 𝓝[Ici t] t, simplePath f p s = contBeliefN f s := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htp)] with s hs
          simp [simplePath, mem_Iio.1 hs]
        rw [ContinuousWithinAt, simplePath, if_pos htp]
        exact hcont.congr' (hev.mono fun _ h => h.symm)
      · have hev : ∀ᶠ s in 𝓝[Ici t] t, simplePath f p s = p.1 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hns : ¬ s < p.2 := not_lt.2 ((not_lt.1 htp).trans hs)
          simp [simplePath, hns]
        rw [ContinuousWithinAt, simplePath, if_neg htp]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · intro t ht
      by_cases hpt : p.2 < t
      · refine ⟨p.1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpt)] with s hs
        simp [simplePath, (mem_Ioi.1 hs).not_gt]
      · have hle : t ≤ p.2 := not_lt.1 hpt
        have hpos_le : 0 < f {q | t ≤ q.2} := by
          by_cases hlt : t < Model.supTime f
          · exact (h_pos_of_lt_sup t hlt).trans_le (measure_mono fun q (h : t < q.2) => show t ≤ q.2 from h.le)
          · have hteq : t = Model.supTime f := le_antisymm (hle.trans hp_le) (not_lt.1 hlt)
            have hpeq : p.2 = Model.supTime f := le_antisymm hp_le (hteq ▸ hle)
            exact (hp_top hpeq).trans_le
              (measure_mono fun q (hq : q.2 = Model.supTime f) => show t ≤ q.2 from (hteq ▸ hq).ge)
        have hcont := tendsto_contBeliefN_left M hf hpos_le
        refine ⟨_, hcont.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [simplePath, (mem_Iio.1 hs).trans_le hle]
    · intro s _
      by_cases hsp : s < p.2
      · rw [simplePath, if_pos hsp]
        exact contBeliefN_mem_simplex M hf (h_pos_of_lt_sup s (hsp.trans_le hp_le))
      · rw [simplePath, if_neg hsp]
        exact hpD.1
  · -- Part B: Borel measurability of M.pathMap f on D_sub
    let D_sub := {p : (Θ → ℝ) × ℝ // p ∈ M.D ∧ p.2 ≤ Model.supTime f}
    let J : Set ℝ := {t : ℝ | 0 < f {p | p.2 = t}} ∪ {0, M.Tbar, Model.supTime f}
    have hJ_cnt : J.Countable := (countable_atoms_snd f).union (Set.toFinite _).countable
    let S₀ : Set D_sub := {q | q.1.2 ∉ J}
    let S : ℝ → Set D_sub := fun t => {q | q.1.2 = t}
    have hJ_meas : MeasurableSet J := hJ_cnt.measurableSet
    have hS₀_meas : MeasurableSet S₀ :=
      hJ_meas.compl.preimage (measurable_snd.comp measurable_subtype_coe)
    have hS_meas : ∀ t, MeasurableSet (S t) := fun t =>
      (measurableSet_singleton t).preimage (measurable_snd.comp measurable_subtype_coe)
    letI : MeasurableSpace (SkPath M.Tbar (Θ → ℝ) × ℝ) := borel _
    haveI : BorelSpace (SkPath M.Tbar (Θ → ℝ) × ℝ) := ⟨rfl⟩
    have h_cont_slice : ∀ t, Continuous (fun q : S t => M.pathMap f q.1.1) := by
      intro t
      have h_sk : @Continuous (S t) (SkPath M.Tbar (Θ → ℝ)) _ instTopologicalSpaceSkPath
          (fun q s => simplePath f q.1.1 s) := by
        refine continuous_skPath_of_j1Dist (Tbar := M.Tbar) (X := Θ → ℝ) fun q₀ ε hε => ?_
        have h_ev : ∀ᶠ q : S t in 𝓝 q₀, edist q.1.1.1 q₀.1.1.1 < ε :=
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt.eventually
            (EMetric.ball_mem_nhds _ hε)
        filter_upwards [h_ev] with q hq
        have hqt : q.1.1.2 = t := q.2
        have hq₀t : q₀.1.1.2 = t := q₀.2
        have hj1 : j1Dist (Tbar := M.Tbar) (fun s => simplePath f q₀.1.1 s) (fun s => simplePath f q.1.1 s) ≤
            edist q₀.1.1.1 q.1.1.1 := by
          unfold j1Dist
          refine (iInf₂_le (Homeomorph.refl _) monotone_id).trans (max_le ?_ ?_)
          · simp
          · refine iSup_le fun s => ?_
            change edist (simplePath f q₀.1.1 s) (simplePath f q.1.1 s) ≤ edist q₀.1.1.1 q.1.1.1
            simp only [simplePath, hqt, hq₀t]
            split_ifs
            · simp
            · rfl
        exact hj1.trans_lt (by simpa [edist_comm] using hq)
      exact continuous_prodMk_skPath h_sk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
    have h_cont_S₀ : Continuous (fun q : S₀ => M.pathMap f q.1.1) := by
      have h_sk : @Continuous S₀ (SkPath M.Tbar (Θ → ℝ)) _ instTopologicalSpaceSkPath
          (fun q s => simplePath f q.1.1 s) := by
        refine continuous_skPath_of_j1Dist (Tbar := M.Tbar) (X := Θ → ℝ) fun q₀ ε hε => ?_
        have hq₀_notJ : q₀.1.1.2 ∉ J := q₀.2
        set t₀ := q₀.1.1.2
        have ht₀_gt0 : 0 < t₀ := lt_of_le_of_ne q₀.1.2.1.2.1 (fun h => hq₀_notJ (Or.inr (Or.inl h.symm)))
        have ht₀_lt_sup : t₀ < Model.supTime f :=
          lt_of_le_of_ne q₀.1.2.2 (fun h => hq₀_notJ (Or.inr (Or.inr (Or.inr h))))
        have ht₀_lt_Tbar : t₀ < M.Tbar := ht₀_lt_sup.trans_le hsup_le_Tbar
        have hno_atom : f {p | p.2 = t₀} = 0 := by
          by_contra hne
          exact hq₀_notJ (Or.inl (pos_iff_ne_zero.2 hne))
        have hcont_cbn : ContinuousAt (contBeliefN f) t₀ :=
          continuousAt_contBeliefN_of_no_atom M hf (h_pos_of_lt_sup t₀ ht₀_lt_sup) hno_atom
        -- Get real r > 0 with (r : ℝ≥0∞) < ε
        obtain ⟨r, hr0, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
          by_cases htop : ε = ⊤
          · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
          · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop), ?_⟩
            rw [ENNReal.ofReal_div_of_pos zero_lt_two]
            calc ENNReal.ofReal ε.toReal / ENNReal.ofReal 2
                = ε / 2 := by simp [ENNReal.ofReal_toReal htop]
              _ < ε := ENNReal.half_lt_self hε.ne' htop
        rw [Metric.continuousAt_iff] at hcont_cbn
        obtain ⟨δ₁, hδ₁, hcbn_bd⟩ := hcont_cbn (r / 2) (half_pos hr0)
        set δ := min (min (t₀ / 3) ((M.Tbar - t₀) / 3)) (min (δ₁ / 3) (r / 3))
        have hδ : 0 < δ := by positivity
        let a := t₀ - 2 * δ
        let b := t₀ + 2 * δ
        have ha0 : 0 ≤ a := by linarith [min_le_left (t₀ / 3) ((M.Tbar - t₀) / 3), min_le_left (min (t₀ / 3) ((M.Tbar - t₀) / 3)) (min (δ₁ / 3) (r / 3))]
        have ha : a < t₀ := by linarith
        have hb : t₀ < b := by linarith
        have hbT : b ≤ M.Tbar := by linarith [min_le_right (t₀ / 3) ((M.Tbar - t₀) / 3), min_le_left (min (t₀ / 3) ((M.Tbar - t₀) / 3)) (min (δ₁ / 3) (r / 3))]
        have h_ev_t : ∀ᶠ q : S₀ in 𝓝 q₀, |q.1.1.2 - t₀| < δ := by
          have hc : Continuous (fun q : S₀ => q.1.1.2) :=
            continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
          simpa [Real.dist_eq] using hc.continuousAt.eventually (Metric.ball_mem_nhds t₀ hδ)
        have h_ev_μ : ∀ᶠ q : S₀ in 𝓝 q₀, dist q.1.1.1 q₀.1.1.1 < r := by
          have hc : Continuous (fun q : S₀ => q.1.1.1) :=
            continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
          exact hc.continuousAt.eventually (Metric.ball_mem_nhds q₀.1.1.1 hr0)
        filter_upwards [h_ev_t, h_ev_μ] with q hqt hqμ
        set t := q.1.1.2
        have hat : a < t := by linarith [abs_lt.1 hqt]
        have htb : t < b := by linarith [abs_lt.1 hqt]
        let l := pwlHomeo (Tbar := M.Tbar) a t₀ t b ha0 ha hb hbT hat htb
        have hl_mono : Monotone l := fun _ _ h => (pwlFun_strictMono ha hb hat htb).monotone h
        have hl_t₀ : (l ⟨t₀, ⟨ht₀_gt0.le, ht₀_lt_Tbar.le⟩⟩).1 = t := by
          change pwlFun a t₀ t b t₀ = t
          unfold pwlFun
          rw [if_neg ha.not_ge, if_pos le_rfl, div_mul_cancel₀ _ (sub_ne_zero.2 ha.ne')]
          ring
        have h_l_dist : ⨆ s : Icc (0 : ℝ) M.Tbar, edist (l s) s ≤ ENNReal.ofReal r := by
          refine iSup_le fun s => ?_
          rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          exact (pwlFun_sub_abs_le ha hb).trans (by linarith [abs_lt.1 hqt, min_le_right (δ₁ / 3) (r / 3), min_le_right (min (t₀ / 3) ((M.Tbar - t₀) / 3)) (min (δ₁ / 3) (r / 3))])
        have h_x_dist : ⨆ s : Icc (0 : ℝ) M.Tbar,
            edist (simplePath f q₀.1.1 s) (simplePath f q.1.1 (l s)) ≤ ENNReal.ofReal r := by
          refine iSup_le fun s => ?_
          have hl_lt_iff : (l s).1 < q.1.1.2 ↔ s.1 < q₀.1.1.2 := by
            change pwlFun a t₀ t b s.1 < t ↔ s.1 < t₀
            nth_rw 2 [← show pwlFun a t₀ t b t₀ = t from hl_t₀]
            exact (pwlFun_strictMono ha hb hat htb).lt_iff_lt
          simp only [simplePath, hl_lt_iff]
          split_ifs with hs
          · rw [edist_dist]
            refine ENNReal.ofReal_le_ofReal ?_
            by_cases hsa : s.1 ≤ a
            · have hls : (l s).1 = s.1 := by change pwlFun a t₀ t b s.1 = s.1; unfold pwlFun; simp [hsa]
              rw [hls, dist_self]
              exact hr0.le
            · have hs_in : dist s.1 t₀ < δ₁ := by
                rw [Real.dist_eq, abs_lt]
                have : 2 * δ < δ₁ := by linarith [min_le_left (δ₁ / 3) (r / 3), min_le_right (min (t₀ / 3) ((M.Tbar - t₀) / 3)) (min (δ₁ / 3) (r / 3))]
                constructor <;> linarith [not_le.1 hsa]
              have hls_in : dist (l s).1 t₀ < δ₁ := by
                have hls_ge : a < (l s).1 := by
                  have := (pwlFun_strictMono ha hb hat htb) (not_le.1 hsa)
                  have hpa : pwlFun a t₀ t b a = a := by unfold pwlFun; simp
                  rwa [← hpa]
                have hls_lt : (l s).1 < t := hl_lt_iff.2 hs
                rw [Real.dist_eq, abs_lt]
                have : 2 * δ < δ₁ := by linarith [min_le_left (δ₁ / 3) (r / 3), min_le_right (min (t₀ / 3) ((M.Tbar - t₀) / 3)) (min (δ₁ / 3) (r / 3))]
                constructor <;> linarith
              calc dist (contBeliefN f s.1) (contBeliefN f (l s).1)
                  ≤ dist (contBeliefN f s.1) (contBeliefN f t₀) +
                    dist (contBeliefN f t₀) (contBeliefN f (l s).1) := dist_triangle _ _ _
                _ ≤ r / 2 + r / 2 := add_le_add (hcbn_bd hs_in).le (by rw [dist_comm]; exact (hcbn_bd hls_in).le)
                _ = r := add_halves r
          · rw [edist_dist, dist_comm]
            exact ENNReal.ofReal_le_ofReal hqμ.le
        have hj1 : j1Dist (Tbar := M.Tbar) (fun s => simplePath f q₀.1.1 s) (fun s => simplePath f q.1.1 s) ≤
            ENNReal.ofReal r := by
          refine (j1Dist_symm (Tbar := M.Tbar) (fun s => simplePath f q₀.1.1 s) (fun s => simplePath f q.1.1 s)).trans_le ?_
          unfold j1Dist
          refine (iInf₂_le l hl_mono).trans (max_le h_l_dist ?_)
          simpa [edist_comm] using h_x_dist
        exact hj1.trans_lt hr_lt
      exact continuous_prodMk_skPath h_sk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
    -- Combine measurability over S₀ and S t (t ∈ J)
    intro B hB
    have hpre_eq : (fun q : D_sub => M.pathMap f q.1) ⁻¹' B =
        (Subtype.val '' ((fun q : S₀ => M.pathMap f q.1.1) ⁻¹' B)) ∪
          ⋃ t ∈ J, (Subtype.val '' ((fun q : S t => M.pathMap f q.1.1) ⁻¹' B)) := by
      ext q
      simp only [mem_preimage, mem_union, mem_iUnion, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · intro hqB
        by_cases hqJ : q.1.2 ∈ J
        · exact Or.inr ⟨q.1.2, hqJ, rfl, hqB⟩
        · exact Or.inl ⟨hqJ, hqB⟩
      · rintro (⟨_, hqB⟩ | ⟨t, _, _, hqB⟩) <;> exact hqB
    rw [hpre_eq]
    refine MeasurableSet.union ?_ (MeasurableSet.biUnion hJ_cnt fun t _ => ?_)
    · have hm0 : Measurable (fun q : S₀ => M.pathMap f q.1.1) := h_cont_S₀.measurable
      have hemb := MeasurableEmbedding.subtype_coe hS₀_meas
      exact hemb.measurableSet_image.2 (hm0 hB)
    · have hmt : Measurable (fun q : S t => M.pathMap f q.1.1) := (h_cont_slice t).measurable
      have hemb := MeasurableEmbedding.subtype_coe (hS_meas t)
      exact hemb.measurableSet_image.2 (hmt hB)
