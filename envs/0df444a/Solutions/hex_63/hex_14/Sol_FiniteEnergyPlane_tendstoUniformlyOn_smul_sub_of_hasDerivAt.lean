-- Prove2me | solution 1 for FiniteEnergyPlane.tendstoUniformlyOn_smul_sub_of_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T23:21:40.701152+00:00
-- url     : https://prove2.me/submissions/6a547e38-d4be-41f4-bcd9-f151e71c3001

import Mathlib



namespace FiniteEnergyPlane

open Filter Topology Metric

/-- Let `K` be a compact subset of a pseudometric space, `δ > 0`, and `Φ : ℝ → X → E` such that for every
`z ∈ K` the curve `β ↦ Φ β z` has derivative `Φ' β z` at every `β ∈ (-δ, δ)`, with `(β, z) ↦ Φ' β z`
continuous on `[-δ, δ] × K`. Then the difference quotients `α⁻¹ (Φ α z - Φ 0 z)` converge to `Φ' 0 z`
uniformly for `z ∈ K` as `α → 0`, `α ≠ 0`. -/
theorem tendstoUniformlyOn_smul_sub_of_hasDerivAt_aux {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set X) (hK : IsCompact K) (Φ Φ' : ℝ → X → E)
    (δ : ℝ) (hδ : 0 < δ)
    (hΦ : ∀ z ∈ K, ∀ β ∈ Set.Ioo (-δ) δ, HasDerivAt (fun t => Φ t z) (Φ' β z) β)
    (hΦ' : ContinuousOn (fun q : ℝ × X => Φ' q.1 q.2) (Set.Icc (-δ) δ ×ˢ K)) :
    TendstoUniformlyOn (fun α z => α⁻¹ • (Φ α z - Φ 0 z)) (Φ' 0) (𝓝[≠] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have huc := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hΦ'
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hηc⟩ := huc (ε / 2) (by linarith)
  set m := min η δ with hm
  have hm0 : 0 < m := lt_min hη hδ
  have hev : ∀ᶠ α in 𝓝[≠] (0 : ℝ), α ∈ ball (0 : ℝ) m ∧ α ≠ 0 :=
    Filter.mem_of_superset (inter_mem_nhdsWithin ({0}ᶜ : Set ℝ) (ball_mem_nhds (0 : ℝ) hm0))
      (fun α h => ⟨h.2, h.1⟩)
  filter_upwards [hev] with α ⟨hαm, hα0⟩ z hz
  rw [mem_ball, Real.dist_eq, sub_zero] at hαm
  -- derivative bound on the segment between 0 and α
  have hseg : ∀ t ∈ Set.uIcc 0 α, |t| < m := by
    intro t ht
    rcases le_total 0 α with h | h
    · rw [Set.uIcc_of_le h] at ht
      rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 (by rwa [abs_of_nonneg h] at hαm)
    · rw [Set.uIcc_of_ge h] at ht
      rw [abs_of_nonpos ht.2]; have := ht.1; rw [abs_of_nonpos h] at hαm; linarith
  have hder : ∀ t ∈ Set.uIcc 0 α, HasDerivWithinAt (fun s => Φ s z - s • Φ' 0 z)
      (Φ' t z - Φ' 0 z) (Set.uIcc 0 α) t := by
    intro t ht
    have ht' := hseg t ht
    have htδ : t ∈ Set.Ioo (-δ) δ := by
      rw [abs_lt] at ht'; constructor <;> linarith [min_le_right η δ]
    have h1 := hΦ z hz t htδ
    have h2 : HasDerivAt (fun s : ℝ => s • Φ' 0 z) ((1 : ℝ) • Φ' 0 z) t :=
      (hasDerivAt_id t).smul_const (Φ' 0 z)
    rw [one_smul] at h2
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.uIcc 0 α, ‖Φ' t z - Φ' 0 z‖ ≤ ε / 2 := by
    intro t ht
    have ht' := hseg t ht
    have htI : t ∈ Set.Icc (-δ) δ := by
      rw [abs_lt] at ht'; constructor <;> linarith [min_le_right η δ]
    have h0I : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    have hd : dist ((t, z) : ℝ × X) (0, z) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      simpa using lt_of_lt_of_le ht' (min_le_left η δ)
    have := hηc (t, z) ⟨htI, hz⟩ (0, z) ⟨h0I, hz⟩ hd
    rw [dist_eq_norm] at this
    exact this.le
  have hmvt := (convex_uIcc (0 : ℝ) α).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [zero_smul, sub_zero, Real.norm_eq_abs] at hmvt
  have hαpos : 0 < |α| := abs_pos.mpr hα0
  rw [dist_eq_norm]
  have hid : Φ' 0 z - α⁻¹ • (Φ α z - Φ 0 z) = -(α⁻¹ • (Φ α z - α • Φ' 0 z - Φ 0 z)) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hα0, one_smul]; abel
  rw [hid, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv]
  calc |α|⁻¹ * ‖Φ α z - α • Φ' 0 z - Φ 0 z‖ ≤ |α|⁻¹ * (ε / 2 * |α|) :=
        mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hαpos.le)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology Metric

theorem solution {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set X) (hK : IsCompact K) (Φ Φ' : ℝ → X → E)
    (δ : ℝ) (hδ : 0 < δ)
    (hΦ : ∀ z ∈ K, ∀ β ∈ Set.Ioo (-δ) δ, HasDerivAt (fun t => Φ t z) (Φ' β z) β)
    (hΦ' : ContinuousOn (fun q : ℝ × X => Φ' q.1 q.2) (Set.Icc (-δ) δ ×ˢ K)) :
    TendstoUniformlyOn (fun α z => α⁻¹ • (Φ α z - Φ 0 z)) (Φ' 0) (𝓝[≠] 0) K :=
  tendstoUniformlyOn_smul_sub_of_hasDerivAt_aux K hK Φ Φ' δ hδ hΦ hΦ'
