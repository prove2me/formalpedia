-- Prove2me | solution 1 for FiniteEnergyPlane.exists_chart_margin_of_isEmbeddedHoloDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:52:44.029691+00:00
-- url     : https://prove2.me/submissions/5415819a-10e0-4f96-8b5d-cf99808e66e6

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_chart_margin_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball 0 ρ ∧ z₀ ∉ K ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ ≤ δ → Φ (z, v) ≠ 0 ∧
        Function.Bijective
          ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) (z, v)).comp
            (ContinuousLinearMap.inr ℝ ℂ (V 1)))) ∧
      ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ ≤ δ → Φ (ccwLoop 1 t, v) ∈ e '' K := by
  set S : Set (ℂ × V 1) := closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r with hS
  set C : Set (ℂ × V 1) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : V 1) (r / 2) with hC
  have hCS : C ⊆ S := Set.prod_mono le_rfl (closedBall_subset_ball (by linarith))
  have hCc : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hUD : UniqueDiffOn ℝ S :=
    uniqueDiffOn_convex ((convex_closedBall (0 : ℂ) 1).prod (convex_ball (0 : V 1) r)) (by
      rw [interior_prod_eq, interior_closedBall _ one_ne_zero, isOpen_ball.interior_eq]
      exact ⟨(0, 0), mem_ball_self one_pos, mem_ball_self hr⟩)
  set L : ℂ × V 1 → V 1 →L[ℝ] V 1 :=
    fun p => (fderivWithin ℝ Φ S p).comp (ContinuousLinearMap.inr ℝ ℂ (V 1)) with hL
  have hLc : ContinuousOn L S :=
    (hΦ.continuousOn_fderivWithin hUD (by simp)).clm_comp continuousOn_const
  have hL0 : ∀ z ∈ closedBall (0 : ℂ) 1, L (z, 0) = ContinuousLinearMap.id ℝ (V 1) := by
    intro z hz
    have hmem : (z, (0 : V 1)) ∈ S := ⟨hz, mem_ball_self hr⟩
    have h1 : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S (z, 0)) S (z, 0) :=
      ((hΦ.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun v : V 1 => Φ (z, v)) (L (z, 0)) (ball 0 r) 0 :=
      h1.comp (0 : V 1) (hasFDerivAt_prodMk_right z (0 : V 1)).hasFDerivWithinAt
        (fun v hv => ⟨hz, hv⟩)
    have h3 : HasFDerivAt (fun v : V 1 => Φ (z, v)) (L (z, 0)) 0 :=
      h2.hasFDerivAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    rw [← h3.fderiv]; exact (hΦ0 z hz).2
  -- lower bound for `‖Φ (z, 0)‖`
  have hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u₀ z ≠ 0 := by
    intro z hz; exact hu₀.1.2.2.1 z (by simpa using hz)
  have hΦc : ContinuousOn Φ S := hΦ.continuousOn
  have hg : ContinuousOn (fun z : ℂ => ‖Φ (z, 0)‖) (closedBall 0 1) :=
    (hΦc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun z hz => ⟨hz, mem_ball_self hr⟩)).norm
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hg
  have hm : 0 < ‖Φ (z₁, 0)‖ := norm_pos_iff.2 (by rw [(hΦ0 z₁ hz₁).1]; exact hu0 z₁ hz₁)
  -- the boundary loop stays away from `z₀`
  have hcc : Continuous c₀ := by
    have h : c₀ = fun t => (c₀ t - z₀) + z₀ := by funext t; ring
    rw [h]; exact hc₀.2.1.add continuous_const
  have hper : Function.Periodic c₀ 1 := fun t => sub_left_inj.mp (hc₀.2.2.1 t)
  have hRc : IsCompact (Set.range c₀) := hper.compact_of_continuous one_ne_zero hcc
  have hz₀R : z₀ ∉ Set.range c₀ := by
    rintro ⟨t, ht⟩; exact hc₀.2.2.2.1 t (by show c₀ t - z₀ = 0; rw [ht, sub_self])
  obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.1 hRc.isClosed.isOpen_compl z₀ hz₀R
  have hη : 0 < η₀ / 2 := by positivity
  have hAc : IsCompact (closedBall (0 : ℂ) 1 ∩ closedBall z₀ (η₀ / 2)) :=
    (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hAR : ∀ w ∈ closedBall (0 : ℂ) 1 ∩ closedBall z₀ (η₀ / 2), ∀ p ∈ Set.range c₀,
      e w ≠ e p := by
    intro w hw p hp hep
    have hwρ : w ∈ ball (0 : ℂ) ρ := closedBall_subset_ball he.2.1 hw.1
    obtain ⟨t, rfl⟩ := hp
    have hpρ : c₀ t ∈ ball (0 : ℂ) ρ := ball_subset_ball he.2.1.le (hc₀.1 t).1
    have hwt := he.2.2.2.1 hwρ hpρ hep
    subst hwt
    exact hball (closedBall_subset_ball (by linarith) hw.2) ⟨t, rfl⟩
  have hecont : Continuous e := he.1.continuous
  obtain ⟨q, hq, hqmin⟩ := (hAc.prod hRc).exists_isMinOn
    (f := fun q : ℂ × ℂ => ‖e q.1 - e q.2‖)
    ⟨(z₀, c₀ 0), ⟨ball_subset_closedBall hz₀.1, mem_closedBall_self hη.le⟩, ⟨0, rfl⟩⟩
    (Continuous.continuousOn (by fun_prop))
  have hd : 0 < ‖e q.1 - e q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 (hAR q.1 hq.1 q.2 hq.2))
  -- uniform continuity on `C`
  obtain ⟨δ₁, hδ₁, hU1⟩ := Metric.uniformContinuousOn_iff.1
    (hCc.uniformContinuousOn_of_continuous (hΦc.mono hCS)) _ (lt_min hm hd)
  obtain ⟨δ₂, hδ₂, hU2⟩ := Metric.uniformContinuousOn_iff.1
    (hCc.uniformContinuousOn_of_continuous (hLc.mono hCS)) 1 one_pos
  obtain ⟨δ, hδ, hδ1, hδ2, hδr⟩ : ∃ δ, 0 < δ ∧ δ < δ₁ ∧ δ < δ₂ ∧ δ ≤ r / 4 := by
    refine ⟨min (min δ₁ δ₂) (r / 2) / 2, ?_, ?_, ?_, ?_⟩
    · have := lt_min (lt_min hδ₁ hδ₂) (half_pos hr); linarith
    · have := min_le_left (min δ₁ δ₂) (r / 2); have := min_le_left δ₁ δ₂
      have := lt_min (lt_min hδ₁ hδ₂) (half_pos hr); linarith
    · have := min_le_left (min δ₁ δ₂) (r / 2); have := min_le_right δ₁ δ₂
      have := lt_min (lt_min hδ₁ hδ₂) (half_pos hr); linarith
    · have := min_le_right (min δ₁ δ₂) (r / 2); linarith
  have hkey : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ ≤ δ →
      (z, v) ∈ C ∧ (z, (0 : V 1)) ∈ C ∧ dist (z, v) (z, 0) ≤ δ := by
    intro z hz v hv
    refine ⟨⟨hz, ?_⟩, ⟨hz, mem_closedBall_self (by linarith)⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right]; linarith
    · simp [Prod.dist_eq, max_eq_right (norm_nonneg v), hv]
  have hclose : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ ≤ δ →
      ‖Φ (z, v) - Φ (z, 0)‖ < min ‖Φ (z₁, 0)‖ ‖e q.1 - e q.2‖ := by
    intro z hz v hv
    obtain ⟨h1, h2, h3⟩ := hkey z hz v hv
    rw [← dist_eq_norm]; exact hU1 _ h1 _ h2 (by linarith)
  refine ⟨δ, hδ, by linarith, closedBall 0 1 \ ball z₀ (η₀ / 2),
    (isCompact_closedBall _ _).diff isOpen_ball,
    fun w hw => closedBall_subset_ball he.2.1 hw.1,
    fun h => h.2 (mem_ball_self hη), ?_, ?_⟩
  · intro z hz v hv
    refine ⟨?_, ?_⟩
    · intro h0
      have h1 := hclose z hz v hv
      have h2 : ‖Φ (z₁, 0)‖ ≤ ‖Φ (z, 0)‖ := isMinOn_iff.1 hmin z hz
      rw [h0, zero_sub, norm_neg] at h1
      have := min_le_left ‖Φ (z₁, 0)‖ ‖e q.1 - e q.2‖
      linarith
    · obtain ⟨h1, h2, h3⟩ := hkey z hz v hv
      have hT : ‖L (z, v) - ContinuousLinearMap.id ℝ (V 1)‖ < 1 := by
        have := hU2 _ h1 _ h2 (by linarith)
        rwa [dist_eq_norm, hL0 z hz] at this
      have hinj : Function.Injective (L (z, v)) := by
        refine (injective_iff_map_eq_zero (L (z, v))).2 ?_
        intro x hx
        by_contra hne
        have hle : ‖x‖ ≤ ‖L (z, v) - ContinuousLinearMap.id ℝ (V 1)‖ * ‖x‖ := by
          have := (L (z, v) - ContinuousLinearMap.id ℝ (V 1)).le_opNorm x
          simpa [hx] using this
        have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hne
        nlinarith
      have hsurj := (LinearMap.injective_iff_surjective
        (f := (L (z, v) : V 1 →ₗ[ℝ] V 1))).1 hinj
      exact ⟨hinj, hsurj⟩
  · intro t v hv hvδ
    have hz : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right]
      simp only [ccwLoop, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I, le_refl]
    obtain ⟨w, hw, hew⟩ := hΦbd t v hv (by linarith)
    refine ⟨w, ⟨ball_subset_closedBall hw, fun hwz => ?_⟩, hew⟩
    have hmemP : (w, c₀ t) ∈ (closedBall (0 : ℂ) 1 ∩ closedBall z₀ (η₀ / 2)) ×ˢ Set.range c₀ :=
      ⟨⟨ball_subset_closedBall hw, ball_subset_closedBall hwz⟩, ⟨t, rfl⟩⟩
    have h1 : ‖e q.1 - e q.2‖ ≤ ‖e w - e (c₀ t)‖ := isMinOn_iff.1 hqmin _ hmemP
    have h2 : e (c₀ t) = Φ (ccwLoop 1 t, 0) := by
      rw [(hΦ0 _ hz).1, (hc₀.1 t).2]
    rw [hew, h2] at h1
    have h3 := hclose _ hz v hvδ
    have := min_le_right ‖Φ (z₁, 0)‖ ‖e q.1 - e q.2‖
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball 0 ρ ∧ z₀ ∉ K ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ ≤ δ → Φ (z, v) ≠ 0 ∧
        Function.Bijective
          ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) (z, v)).comp
            (ContinuousLinearMap.inr ℝ ℂ (V 1)))) ∧
      ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ ≤ δ → Φ (ccwLoop 1 t, v) ∈ e '' K :=
  exists_chart_margin_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ hΦ0 hΦbd
