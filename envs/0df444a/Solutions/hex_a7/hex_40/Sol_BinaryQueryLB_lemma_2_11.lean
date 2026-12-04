-- Prove2me | solution 1 for BinaryQueryLB.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:46:45.840136+00:00
-- url     : https://prove2.me/submissions/1bc197ce-184c-4a1e-970a-be07b29a2717

import Mathlib

open MeasureTheory Set Filter Topology

lemma bqlb_hyperplane_null (m : ℕ) (c : ℝ) (z : EuclideanSpace ℝ (Fin m)) (hz : z ≠ 0) (b : ℝ) :
    volume ((fun w : EuclideanSpace ℝ (Fin m) => c + inner ℝ w z) ⁻¹' {b}) = 0 := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (ℝ ∙ z)ᗮ
  have hzz : inner ℝ z z ≠ 0 := by simpa using hz
  set p : EuclideanSpace ℝ (Fin m) := ((b - c) / inner ℝ z z) • z
  have hset : (fun w : EuclideanSpace ℝ (Fin m) => c + inner ℝ w z) ⁻¹' {b}
      = (fun w => w + -p) ⁻¹' (K : Set _) := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, SetLike.mem_coe, K,
      Submodule.mem_orthogonal_singleton_iff_inner_right, p, inner_add_right, inner_neg_right,
      inner_smul_right]
    rw [real_inner_comm w z]
    constructor
    · intro h; field_simp; linarith
    · intro h; field_simp at h; linarith
  have hK : K ≠ ⊤ := by
    intro h
    have : z ∈ K := h ▸ Submodule.mem_top
    exact hzz ((Submodule.mem_orthogonal_singleton_iff_inner_right).1 this)
  rw [hset, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK

theorem solution (m : ℕ) (P : Set (EuclideanSpace ℝ (Fin m))) (hP : Bornology.IsBounded P)
    (hPpos : 0 < MeasureTheory.volume P) (c : ℝ) (z : EuclideanSpace ℝ (Fin m)) (hz : z ≠ 0)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ r : ℝ,
      MeasureTheory.volume (P ∩ {w | r < c + inner ℝ w z}) = ENNReal.ofReal α * MeasureTheory.volume P ∧
      MeasureTheory.volume (P ∩ {w | c + inner ℝ w z ≤ r}) =
        ENNReal.ofReal (1 - α) * MeasureTheory.volume P := by
  set ℓ : EuclideanSpace ℝ (Fin m) → ℝ := fun w => c + inner ℝ w z with hℓdef
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.inner continuous_const)
  have hℓ : Measurable ℓ := hℓc.measurable
  have hPfin : volume P ≠ ⊤ := hP.measure_lt_top.ne
  set T := toMeasurable volume P
  set ν : Measure ℝ := (volume.restrict T).map ℓ
  have hν : ∀ s, MeasurableSet s → ν s = volume (P ∩ ℓ ⁻¹' s) := by
    intro s hs
    rw [Measure.map_apply hℓ hs, Measure.restrict_apply (hℓ hs), inter_comm,
      Measure.measure_toMeasurable_inter (hℓ hs) hPfin]
  have hνuniv : ν univ = volume P := by rw [hν univ MeasurableSet.univ]; simp
  have : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact hP.measure_lt_top⟩
  have hatom : ∀ b, ν {b} = 0 := by
    intro b
    rw [hν _ (measurableSet_singleton b)]
    exact measure_mono_null inter_subset_right (bqlb_hyperplane_null m c z hz b)
  set G : ℝ → ℝ := fun x => ν.real (Iic x)
  have hGcont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro b
    have h1 : Tendsto (fun x : ℝ => |x - b|) (𝓝 b) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => mem_Ici.2 (abs_nonneg _)⟩
      simpa using ((continuous_id.sub (continuous_const (y := b))).abs.tendsto b)
    have h2 := (tendsto_measure_Icc_nhdsWithin_right ν b).comp h1
    rw [hatom b] at h2
    have h3 : Tendsto (fun x => ν.real (Icc (b - |x - b|) (b + |x - b|))) (𝓝 b) (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
      simpa [Function.comp_def, measureReal_def] using this
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h3
    rw [Real.norm_eq_abs]
    rcases le_total b x with hbx | hxb
    · have hsub : Iic x \ Iic b ⊆ Icc (b - |x - b|) (b + |x - b|) := by
        intro y ⟨hy1, hy2⟩
        simp only [mem_Iic, not_le] at hy1 hy2
        rw [abs_of_nonneg (by linarith)]
        constructor <;> linarith
      have hd : G x - G b = ν.real (Iic x \ Iic b) := by
        simp only [G]
        rw [measureReal_sdiff (Iic_subset_Iic.2 hbx) measurableSet_Iic]
      rw [abs_of_nonneg (by rw [hd]; exact measureReal_nonneg), hd]
      exact measureReal_mono hsub
    · have hsub : Iic b \ Iic x ⊆ Icc (b - |x - b|) (b + |x - b|) := by
        intro y ⟨hy1, hy2⟩
        simp only [mem_Iic, not_le] at hy1 hy2
        rw [abs_of_nonpos (by linarith)]
        constructor <;> linarith
      have hd : G b - G x = ν.real (Iic b \ Iic x) := by
        simp only [G]
        rw [measureReal_sdiff (Iic_subset_Iic.2 hxb) measurableSet_Iic]
      rw [abs_sub_comm, abs_of_nonneg (by rw [hd]; exact measureReal_nonneg), hd]
      exact measureReal_mono hsub
  have hGtop : Tendsto G atTop (𝓝 (ν.real univ)) := by
    have := (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp (tendsto_measure_Iic_atTop ν)
    simpa [Function.comp_def, measureReal_def, G] using this
  have hGbot : Tendsto G atBot (𝓝 0) := by
    have h := tendsto_measure_iInter_atBot (μ := ν) (s := fun x : ℝ => Iic x)
      (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h)
      ⟨0, measure_ne_top ν _⟩
    have he : (⋂ x : ℝ, Iic x) = ∅ := by
      ext y; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact ⟨y - 1, by linarith⟩
    rw [he, measure_empty] at h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [Function.comp_def, measureReal_def, G] using this
  have hVpos : 0 < ν.real univ := by
    rw [measureReal_def, hνuniv]
    exact ENNReal.toReal_pos hPpos.ne' hPfin
  set v := (1 - α) * ν.real univ
  have hv0 : 0 < v := mul_pos (by linarith) hVpos
  have hv1 : v < ν.real univ := by
    simp only [v]; nlinarith
  obtain ⟨x0, hx0⟩ := (hGbot.eventually (gt_mem_nhds hv0)).exists
  obtain ⟨x1, hx1⟩ := (hGtop.eventually (lt_mem_nhds hv1)).exists
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hGcont ⟨x0, hx0.le⟩ ⟨x1, hx1.le⟩
  refine ⟨r, ?_, ?_⟩
  · have e1 : P ∩ {w | r < c + inner ℝ w z} = P ∩ ℓ ⁻¹' Ioi r := rfl
    rw [e1, ← hν _ measurableSet_Ioi, ← ofReal_measureReal (measure_ne_top ν _), ← hνuniv,
      ← ofReal_measureReal (measure_ne_top ν _), ← ENNReal.ofReal_mul hα0.le]
    congr 1
    have := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iic (a := r))
    rw [compl_Iic] at this
    have hG : G r = v := hr
    simp only [G, v] at hG
    linarith
  · have e2 : P ∩ {w | c + inner ℝ w z ≤ r} = P ∩ ℓ ⁻¹' Iic r := rfl
    rw [e2, ← hν _ measurableSet_Iic, ← ofReal_measureReal (measure_ne_top ν _), ← hνuniv,
      ← ofReal_measureReal (measure_ne_top ν _), ← ENNReal.ofReal_mul (by linarith)]
    exact congrArg ENNReal.ofReal hr
