-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.leibniz_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:20:21.304204+00:00
-- url     : https://prove2.me/submissions/e5ee1ac7-4c5a-4fe7-b60d-61543e01433b

import Mathlib

namespace OfflineStochMatch.Attenuation.LeibnizAux

open intervalIntegral

/-- Leibniz rule with a variable lower limit:
`d/ds ∫_s^b g(s,x) dx = -g(s,s) + ∫_s^b ∂_s g(s,x) dx`. -/
theorem leibniz_lower_aux (g g' : ℝ → ℝ → ℝ) (b s0 : ℝ)
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hg' : Continuous (fun q : ℝ × ℝ => g' q.1 q.2))
    (hd : ∀ s x, HasDerivAt (fun s => g s x) (g' s x) s) :
    HasDerivAt (fun s => ∫ x in s..b, g s x) (-g s0 s0 + ∫ x in s0..b, g' s0 x) s0 := by
  -- a compact box containing everything
  set lo := min (s0 - 1) b
  set hi := max (s0 + 1) b
  have hbox : IsCompact (Set.Icc (s0 - 1) (s0 + 1) ×ˢ Set.Icc lo hi) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hg'.continuousOn
  have hCx : ∀ s ∈ Set.Icc (s0 - 1) (s0 + 1), ∀ x ∈ Set.Icc lo hi, |g' s x| ≤ C := by
    intro s hs x hx
    have := hC (s, x) ⟨hs, hx⟩
    simpa [Real.norm_eq_abs] using this
  have hgc : ∀ s, Continuous (g s) := fun s =>
    hg.comp (Continuous.prodMk continuous_const continuous_id)
  have hgc' : ∀ s, Continuous (g' s) := fun s =>
    hg'.comp (Continuous.prodMk continuous_const continuous_id)
  have hsub : Set.uIcc s0 b ⊆ Set.Icc lo hi := by
    apply Set.uIcc_subset_Icc
    · constructor
      · simp only [lo]; exact min_le_of_left_le (by linarith)
      · simp only [hi]; exact le_max_of_le_left (by linarith)
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  -- φ(s) = ∫_{s0}^b g(s,x) dx
  have hφ : HasDerivAt (fun s => ∫ x in s0..b, g s x) (∫ x in s0..b, g' s0 x) s0 := by
    have hball : Metric.ball s0 1 ∈ nhds s0 := Metric.ball_mem_nhds _ one_pos
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => C) hball ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun s => (hgc s).aestronglyMeasurable
    · exact (hgc s0).intervalIntegrable _ _
    · exact (hgc' s0).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x hx s hs => ?_
      rw [Real.norm_eq_abs]
      apply hCx
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        constructor <;> linarith
      · exact hsub (Set.uIoc_subset_uIcc hx)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun x _ s _ => hd s x
  -- ψ(s) = ∫_{s0}^s g(s,x) dx
  have hψ : HasDerivAt (fun s => ∫ x in s0..s, g s x) (g s0 s0) s0 := by
    have h1 : HasDerivAt (fun s => ∫ x in s0..s, g s0 x) (g s0 s0) s0 :=
      intervalIntegral.integral_hasDerivAt_right ((hgc s0).intervalIntegrable _ _)
        ((hgc s0).stronglyMeasurableAtFilter _ _) (hgc s0).continuousAt
    -- the error term
    have h2 : HasDerivAt (fun s => ∫ x in s0..s, (g s x - g s0 x)) 0 s0 := by
      rw [hasDerivAt_iff_isLittleO]
      simp only [smul_zero, sub_zero, integral_same]
      have hbig : (fun s : ℝ => ∫ x in s0..s, (g s x - g s0 x)) =O[nhds s0]
          (fun s : ℝ => ((s - s0) ^ 2 : ℝ)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨C, ?_⟩
        have hball : Metric.ball s0 1 ∈ nhds s0 := Metric.ball_mem_nhds _ one_pos
        filter_upwards [hball] with s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have hs' : s ∈ Set.Icc (s0 - 1) (s0 + 1) := ⟨by linarith, by linarith⟩
        -- Lipschitz in s
        have hlip : ∀ x ∈ Set.uIcc s0 s, ‖g s x - g s0 x‖ ≤ C * |s - s0| := by
          intro x hx
          have hxbox : x ∈ Set.Icc lo hi := by
            have : Set.uIcc s0 s ⊆ Set.Icc lo hi := by
              apply Set.uIcc_subset_Icc
              · constructor
                · simp only [lo]; exact min_le_of_left_le (by linarith)
                · simp only [hi]; exact le_max_of_le_left (by linarith)
              · constructor
                · simp only [lo]; exact min_le_of_left_le (by linarith)
                · simp only [hi]; exact le_max_of_le_left (by linarith)
            exact this hx
          have hconv : Convex ℝ (Set.uIcc s0 s) := convex_uIcc _ _
          have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun t => g t x) (f' := fun t => g' t x) (C := C)
            (fun t _ => (hd t x).hasDerivWithinAt)
            (fun t ht => by
              rw [Real.norm_eq_abs]
              apply hCx _ _ _ hxbox
              have := Set.uIcc_subset_Icc (a₁ := s0) (b₁ := s) (a₂ := s0 - 1) (b₂ := s0 + 1)
                ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht
              exact this)
            (Set.left_mem_uIcc) (Set.right_mem_uIcc)
          simpa [Real.norm_eq_abs, abs_sub_comm] using this
        have := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x => g s x - g s0 x) (a := s0) (b := s) (C := C * |s - s0|)
          (fun x hx => hlip x (Set.uIoc_subset_uIcc hx))
        calc ‖∫ x in s0..s, (g s x - g s0 x)‖ ≤ C * |s - s0| * |s - s0| := this
          _ = C * ‖(s - s0) ^ 2‖ := by
            rw [Real.norm_eq_abs, abs_pow]; ring
      refine Asymptotics.IsBigO.trans_isLittleO hbig ?_
      have : (fun s : ℝ => (s - s0) ^ 2) = fun s => (s - s0) * (s - s0) := by
        funext s; ring
      rw [this]
      have h0 : Filter.Tendsto (fun s : ℝ => s - s0) (nhds s0) (nhds 0) := by
        have := ((continuous_id.sub (continuous_const (y := s0))).tendsto s0)
        simpa [Pi.sub_def] using this
      have h3 : (fun s : ℝ => s - s0) =o[nhds s0] (fun _ => (1:ℝ)) :=
        (Asymptotics.isLittleO_one_iff ℝ).2 h0
      have := (Asymptotics.isBigO_refl (fun s : ℝ => s - s0) (nhds s0)).mul_isLittleO h3
      simpa using this
    have h12 := h1.add h2
    simp only [add_zero] at h12
    refine h12.congr_of_eventuallyEq ?_
    filter_upwards with s
    have hi1 : IntervalIntegrable (fun x => g s0 x) MeasureTheory.volume s0 s :=
      (hgc s0).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => g s x - g s0 x) MeasureTheory.volume s0 s :=
      ((hgc s).sub (hgc s0)).intervalIntegrable _ _
    show _ = (∫ x in s0..s, g s0 x) + ∫ x in s0..s, (g s x - g s0 x)
    rw [← intervalIntegral.integral_add hi1 hi2]
    congr 1; funext x; ring
  have hJ := hφ.sub hψ
  refine (hJ.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards with s
  show _ = (∫ x in s0..b, g s x) - ∫ x in s0..s, g s x
  rw [intervalIntegral.integral_interval_sub_left ((hgc s).intervalIntegrable _ _)
    ((hgc s).intervalIntegrable _ _)]

end OfflineStochMatch.Attenuation.LeibnizAux

theorem solution (g g' : ℝ → ℝ → ℝ) (b s0 : ℝ)
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hg' : Continuous (fun q : ℝ × ℝ => g' q.1 q.2))
    (hd : ∀ s x, HasDerivAt (fun s => g s x) (g' s x) s) :
    HasDerivAt (fun s => ∫ x in s..b, g s x) (-g s0 s0 + ∫ x in s0..b, g' s0 x) s0 :=
  OfflineStochMatch.Attenuation.LeibnizAux.leibniz_lower_aux g g' b s0 hg hg' hd
