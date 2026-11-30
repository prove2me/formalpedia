-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.theorem_7_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:29.690889+00:00
-- url     : https://prove2.me/submissions/d60f93c6-d5e5-445d-a1f6-86937f300bf0

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_99.hex_4c.Def_GlobalInexactNewton_Backtracking_Supplement_EqualityCurves

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (F : E → E) (hF : ContDiff ℝ 1 F)
    (ηmax t u θmin θmax : ℝ) (x : ℕ → E) (ηbar : ℕ → ℝ)
    (σ : ℕ → ℝ → E) (θ : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (hrun : IsECMRRun F ηmax t θmin θmax x ηbar σ θ m ∨
      IsECTLRun F t u θmin θmax x ηbar σ θ m)
    (xstar : E) (hcluster : MapClusterPt xstar atTop x)
    (hinv : (fderiv ℝ F xstar).IsInvertible)
    (hangle : UniformCurveAngle F xstar x ηbar σ) :
    F xstar = 0 ∧ Tendsto x atTop (𝓝 xstar) ∧
      ∀ᶠ k in atTop, trialLevel (ηbar k) (θ k) (m k) = ηbar k := by
        (
          -- trial level facts
          have htl : ∀ (ηb : ℝ) (th : ℕ → ℝ) (M : ℕ), ηb < 1 → (∀ j < M, th j ∈ Set.Icc θmin θmax) →
              0 < θmin → θmax < 1 → ∀ n ≤ M, ηb ≤ trialLevel ηb th n ∧ trialLevel ηb th n < 1 := by
            intro ηb th M hηb hth h0 h1 n
            induction n with
            | zero => intro _; exact ⟨le_rfl, hηb⟩
            | succ n ih =>
              intro hn
              obtain ⟨ih1, ih2⟩ := ih (by omega)
              obtain ⟨hj1, hj2⟩ := hth n (by omega)
              simp only [trialLevel]
              have p1 : 0 ≤ (1 - th n) * (1 - trialLevel ηb th n) := mul_nonneg (by linarith only [hj2, h1]) (by linarith only [ih2])
              have p2 : 0 < th n * (1 - trialLevel ηb th n) := mul_pos (by linarith only [hj1, h0]) (by linarith only [ih2])
              constructor <;> linarith only [p1, p2, ih1]
          have hcommon : (0 < θmin ∧ θmin < θmax ∧ θmax < 1) ∧ 0 < t ∧
              (∀ k, ∀ j < m k, θ k j ∈ Set.Icc θmin θmax) ∧
              (∀ k, ∀ j < m k,
                ¬ SuffDecrease F t (x k) (σ k (trialLevel (ηbar k) (θ k) j)) (trialLevel (ηbar k) (θ k) j)) ∧
              (∀ k, SuffDecrease F t (x k) (σ k (trialLevel (ηbar k) (θ k) (m k)))
                (trialLevel (ηbar k) (θ k) (m k))) ∧
              (∀ k, x (k + 1) = x k + σ k (trialLevel (ηbar k) (θ k) (m k))) ∧
              (∀ k, IsEqualityCurve F (x k) (ηbar k) (σ k)) ∧ (∀ k, ηbar k < 1) := by
            rcases hrun with ⟨h, hc⟩ | ⟨h, hc⟩
            · refine ⟨h.θ_bounds, h.t_mem.1, h.θ_mem, h.rejected, h.accepted, h.step, hc, ?_⟩
              intro k; exact lt_of_le_of_lt (h.ηbar_mem k).2 h.ηmax_mem.2
            · refine ⟨h.θ_bounds, h.tu_bounds.1, h.θ_mem, h.rejected, h.accepted, h.step, hc, ?_⟩
              intro k
              induction k with
              | zero => exact h.ηbar_zero_mem.2
              | succ k ih =>
                have := (htl (ηbar k) (θ k) (m k) ih (h.θ_mem k) h.θ_bounds.1 h.θ_bounds.2.2 (m k) le_rfl).2
                by_cases hT : ‖F (x (k + 1))‖ ≤ (1 - u * (1 - trialLevel (ηbar k) (θ k) (m k))) * ‖F (x k)‖
                · exact lt_of_le_of_lt (h.update_trusted k hT).2 this
                · have h2 := (h.update_untrusted k hT).2
                  have := h.θ_bounds
                  have h3 := mul_pos this.1 (sub_pos.2 ‹trialLevel (ηbar k) (θ k) (m k) < 1›)
                  linarith only [h2, h3]
          obtain ⟨⟨hθ0, hθ1, hθ2⟩, ht0, hθmem, hrej, hacc, hstep, hEC, hηlt⟩ := hcommon
          have hkey : ∃ a, t ≤ a ∧ a < 1 ∧ ∀ K, (∀ j ≥ K, m j = 0 ∧ ‖F (x (j+1))‖ ≤
              (1 - a * (1 - trialLevel (ηbar j) (θ j) (m j))) * ‖F (x j)‖) →
              ∃ c < 1, ∀ j ≥ K, trialLevel (ηbar j) (θ j) (m j) ≤ c := by
            rcases hrun with ⟨h, hc⟩ | ⟨h, hc⟩
            · refine ⟨t, le_rfl, h.t_mem.2, fun K hK => ⟨ηmax, h.ηmax_mem.2, fun j hj => ?_⟩⟩
              rw [(hK j hj).1]
              exact (h.ηbar_mem j).2
            · refine ⟨u, h.tu_bounds.2.1, h.tu_bounds.2.2, fun K hK => ⟨ηbar K, hηlt K, ?_⟩⟩
              have hb : ∀ j ≥ K, ηbar j ≤ ηbar K := by
                intro j hj
                induction j, hj using Nat.le_induction with
                | base => exact le_rfl
                | succ j hj ih =>
                  obtain ⟨hm, hdec⟩ := hK j hj
                  have := h.update_trusted j hdec
                  rw [hm] at this
                  exact le_trans this.2 ih
              intro j hj
              rw [(hK j hj).1]
              exact hb j hj
          obtain ⟨a, hta, ha1, hfin⟩ := hkey
          have hcont := hF.continuous_fderiv (by norm_num)
          have hdiff := hF.differentiable (by norm_num)
          have hlow : ∃ M > 0, ∃ r0 > 0, ∀ y ∈ Metric.ball xstar r0, ∀ s : E,
              ‖s‖ ≤ M * ‖fderiv ℝ F y s‖ := by
            obtain ⟨e, he⟩ := hinv
            set K0 := ‖(e.symm : E →L[ℝ] E)‖ with hK0
            have hK0n : 0 ≤ K0 := norm_nonneg _
            obtain ⟨r0, hr0, hr⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (1 / (2 * (K0 + 1)))
              (by positivity)
            refine ⟨2 * (K0 + 1), by positivity, r0, hr0, fun y hy s => ?_⟩
            have h1 := hr (Metric.mem_ball.mp hy)
            rw [dist_eq_norm] at h1
            have h2 : ‖s‖ ≤ K0 * ‖fderiv ℝ F xstar s‖ := by
              have := (e.symm : E →L[ℝ] E).le_opNorm (e s)
              rw [← he]
              simpa using this
            have h3 : ‖fderiv ℝ F xstar s‖ ≤ ‖fderiv ℝ F y s‖ + 1 / (2 * (K0 + 1)) * ‖s‖ := by
              have h4 : fderiv ℝ F xstar s = fderiv ℝ F y s - (fderiv ℝ F y - fderiv ℝ F xstar) s := by
                simp
              rw [h4]
              refine le_trans (norm_sub_le _ _) (add_le_add le_rfl ?_)
              exact le_trans ((fderiv ℝ F y - fderiv ℝ F xstar).le_opNorm s)
                (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
            have h5 : K0 * (1 / (2 * (K0 + 1))) ≤ 1 / 2 := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith only [hK0n]
            have h6 : K0 * ‖fderiv ℝ F xstar s‖ ≤ K0 * ‖fderiv ℝ F y s‖ + 1 / 2 * ‖s‖ := by
              have := mul_le_mul_of_nonneg_left h3 hK0n
              have h7 := mul_le_mul_of_nonneg_right h5 (norm_nonneg s)
              linarith only [this, h7]
            linarith only [h2, h6, norm_nonneg (fderiv ℝ F y s)]
          have hΓ : ∃ Γ ≥ 0, ∃ δ0 > 0, ∀ k, x k ∈ Metric.ball xstar δ0 →
              ∀ η ∈ Set.Icc (ηbar k) 1, ‖σ k η‖ ≤ Γ * ((1 - η) * ‖F (x k)‖) := by
            obtain ⟨γ, hγ, δa, hδa, hang⟩ := hangle
            obtain ⟨M, hM, r0, hr0, hlow⟩ := hlow
            refine ⟨M * (2 / γ + 8 / γ ^ 2), by positivity, min r0 δa, by positivity, ?_⟩
            intro k hk η hη
            have hk0 : x k ∈ Metric.ball xstar r0 := Metric.ball_subset_ball (min_le_left _ _) hk
            have hka : x k ∈ Metric.ball xstar δa := Metric.ball_subset_ball (min_le_right _ _) hk
            set L := fderiv ℝ F (x k) with hL
            obtain ⟨hcon, hσ1, heq⟩ := hEC k
            have hg : ‖L (σ k η)‖ ≤ (2 / γ + 8 / γ ^ 2) * ((1 - η) * ‖F (x k)‖) := by
              by_cases hf : F (x k) = 0
              · have h0 : ‖L (σ k η)‖ = 0 := by
                  have := heq η hη
                  rw [hf, zero_add, norm_zero, mul_zero] at this
                  exact this
                rw [h0, hf, norm_zero]; simp
              have hn : 0 < ‖F (x k)‖ := norm_pos_iff.mpr hf
              have hH2 : ∀ η' ∈ Set.Ico (ηbar k) 1, 2 * γ * ‖F (x k)‖ * ‖L (σ k η')‖ ≤
                  (1 - η' ^ 2) * ‖F (x k)‖ ^ 2 + ‖L (σ k η')‖ ^ 2 := by
                intro η' hη'
                have hA := hang k hka hf η' hη'
                have he := heq η' ⟨hη'.1, hη'.2.le⟩
                have hexp := norm_add_sq_real (F (x k)) (L (σ k η'))
                rw [he] at hexp
                have hη'0 : 0 ≤ η' := by
                  by_contra hneg
                  push Not at hneg
                  have h0 := norm_nonneg (F (x k) + L (σ k η'))
                  rw [he] at h0
                  have := mul_neg_of_neg_of_pos hneg hn
                  linarith only [this, h0]
                have hI : γ * ‖F (x k)‖ * ‖L (σ k η')‖ ≤ |inner ℝ (F (x k)) (L (σ k η'))| := by
                  by_cases hv : L (σ k η') = 0
                  · rw [hv]; simp
                  · have hv' : 0 < ‖L (σ k η')‖ := norm_pos_iff.mpr hv
                    unfold residualAngle at hA
                    rw [le_div_iff₀ (by positivity)] at hA
                    linarith only [hA]
                have hinner_nonpos : inner ℝ (F (x k)) (L (σ k η')) ≤ 0 := by
                  have hq1 : η' * ‖F (x k)‖ ≤ ‖F (x k)‖ := by
                    have := mul_le_mul_of_nonneg_right hη'.2.le hn.le
                    linarith only [this]
                  have hq2 : 0 ≤ η' * ‖F (x k)‖ := by positivity
                  have hq : (η' * ‖F (x k)‖) ^ 2 ≤ ‖F (x k)‖ ^ 2 := pow_le_pow_left₀ hq2 hq1 2
                  linarith only [hexp, hq, sq_nonneg ‖L (σ k η')‖]
                rw [abs_of_nonpos hinner_nonpos] at hI
                linarith only [hI, hexp]
              have hCnn : 0 ≤ 8 / γ ^ 2 * ((1 - η) * ‖F (x k)‖) := by
                have : 0 ≤ 1 - η := by linarith only [hη.2]
                positivity
              have hCnn' : 0 ≤ 2 / γ * ((1 - η) * ‖F (x k)‖) := by
                have : 0 ≤ 1 - η := by linarith only [hη.2]
                positivity
              by_cases hsmall : 1 - η ≤ γ ^ 2 / 4
              · rcases lt_or_eq_of_le hη.2 with h1 | h1
                · have hlt : ‖L (σ k η)‖ < 3 / 4 * γ * ‖F (x k)‖ := by
                    by_contra hge
                    push Not at hge
                    have hcont' : ContinuousOn (fun η' => ‖L (σ k η')‖) (Set.Icc η 1) :=
                      continuous_norm.comp_continuousOn (L.continuous.comp_continuousOn
                        (hcon.mono (Set.Icc_subset_Icc_left hη.1)))
                    have hmem : 3 / 4 * γ * ‖F (x k)‖ ∈
                        Set.Icc ((fun η' => ‖L (σ k η')‖) 1) ((fun η' => ‖L (σ k η')‖) η) := by
                      simp only [hσ1, map_zero, norm_zero]
                      exact ⟨by positivity, hge⟩
                    obtain ⟨η', hη'm, hη'v⟩ := intermediate_value_Icc' hη.2 hcont' hmem
                    simp only at hη'v
                    have hpos : 0 < 3 / 4 * γ * ‖F (x k)‖ := by positivity
                    have hη'1 : η' < 1 := by
                      rcases lt_or_eq_of_le hη'm.2 with h | h
                      · exact h
                      · exfalso
                        rw [h, hσ1, map_zero, norm_zero] at hη'v
                        linarith only [hη'v, hpos]
                    have := hH2 η' ⟨le_trans hη.1 hη'm.1, hη'1⟩
                    rw [hη'v] at this
                    have h3 : 1 - η' ^ 2 ≤ γ ^ 2 / 2 := by linarith only [sq_nonneg (1 - η'), hsmall, hη'm.1]
                    have h4 : (1 - η' ^ 2) * ‖F (x k)‖ ^ 2 ≤ γ ^ 2 / 2 * ‖F (x k)‖ ^ 2 :=
                      mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
                    linarith only [this, h4, sq_pos_of_pos (mul_pos hγ hn)]
                  have := hH2 η ⟨hη.1, h1⟩
                  set g := ‖L (σ k η)‖ with hgdef
                  set n := ‖F (x k)‖ with hndef
                  have hg0 : 0 ≤ g := norm_nonneg _
                  have hgg : g ^ 2 ≤ 3 / 4 * γ * n * g := by
                    have := mul_le_mul_of_nonneg_right hlt.le hg0
                    linarith only [this]
                  have h2 : (1 - η ^ 2) * n ^ 2 ≤ 2 * (1 - η) * n ^ 2 :=
                    mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (1 - η)]) (sq_nonneg n)
                  have h5 : (5 / 4 * γ * g) * n ≤ (2 * (1 - η) * n) * n := by linarith only [this, hgg, h2]
                  have h6 : 5 / 4 * γ * g ≤ 2 * (1 - η) * n := le_of_mul_le_mul_right h5 hn
                  have h7 : g ≤ 2 / γ * ((1 - η) * n) := by
                    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
                    linarith only [h6, mul_nonneg hγ.le hg0]
                  linarith only [h7, hCnn]
                · rw [h1, hσ1, map_zero, norm_zero]; simp
              · push Not at hsmall
                have h2 : ‖L (σ k η)‖ ≤ 2 * ‖F (x k)‖ := by
                  have h8 := norm_sub_le (F (x k) + L (σ k η)) (F (x k))
                  rw [add_sub_cancel_left, heq η hη] at h8
                  have h9 := mul_le_mul_of_nonneg_right hη.2 (norm_nonneg (F (x k)))
                  linarith only [h8, h9]
                have h3 : 2 * ‖F (x k)‖ ≤ 8 / γ ^ 2 * ((1 - η) * ‖F (x k)‖) := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
                  have := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg (F (x k)))
                  linarith only [this]
                linarith only [h2, h3, hCnn']
            calc ‖σ k η‖ ≤ M * ‖L (σ k η)‖ := hlow _ hk0 _
              _ ≤ M * ((2 / γ + 8 / γ ^ 2) * ((1 - η) * ‖F (x k)‖)) :=
                  mul_le_mul_of_nonneg_left hg hM.le
              _ = M * (2 / γ + 8 / γ ^ 2) * ((1 - η) * ‖F (x k)‖) := by ring
          have hlin : ∀ ε > 0, ∃ r > 0, ∀ y ∈ Metric.ball xstar r, ∀ s : E, ‖s‖ < r →
              ‖F (y + s) - F y - fderiv ℝ F y s‖ ≤ ε * ‖s‖ := by
            intro ε hε
            obtain ⟨r1, hr1, hr⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε / 2) (by positivity)
            refine ⟨r1 / 2, by positivity, fun y hy s hs => ?_⟩
            have hy1 : y ∈ Metric.ball xstar r1 := Metric.ball_subset_ball (by linarith only [hr1]) hy
            have hys : y + s ∈ Metric.ball xstar r1 := by
              rw [Metric.mem_ball] at hy ⊢
              calc dist (y + s) xstar ≤ dist (y + s) y + dist y xstar := dist_triangle _ _ _
                _ < r1 / 2 + r1 / 2 := by
                    rw [dist_eq_norm, add_sub_cancel_left]; exact add_lt_add hs hy
                _ = r1 := by ring
            have hb : ∀ z ∈ Metric.ball xstar r1, ‖fderiv ℝ F z - fderiv ℝ F y‖ ≤ ε := by
              intro z hz
              have h1 := hr (Metric.mem_ball.mp hz)
              have h2 := hr (Metric.mem_ball.mp hy1)
              rw [dist_eq_norm] at h1 h2
              calc ‖fderiv ℝ F z - fderiv ℝ F y‖
                  = ‖(fderiv ℝ F z - fderiv ℝ F xstar) - (fderiv ℝ F y - fderiv ℝ F xstar)‖ := by
                    congr 1; abel
                _ ≤ ‖fderiv ℝ F z - fderiv ℝ F xstar‖ + ‖fderiv ℝ F y - fderiv ℝ F xstar‖ := norm_sub_le _ _
                _ ≤ ε := by linarith only [h1, h2]
            have := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => hdiff z) hb
              (convex_ball xstar r1) hy1 hys
            simpa only [add_sub_cancel_left] using this
          obtain ⟨Γ, hΓ0, δ0, hδ0, hΓb⟩ := hΓ
          have ha0 : 0 < 1 - a := by linarith only [ha1]
          obtain ⟨r, hr, hlinr⟩ := hlin ((1 - a) / (Γ + 1)) (by positivity)
          have hεΓ : (1 - a) / (Γ + 1) * Γ ≤ 1 - a := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [ha0]
          have hεpos : 0 ≤ (1 - a) / (Γ + 1) := by positivity
          obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ k, b k = (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ :=
            ⟨_, fun _ => rfl⟩
          have hηk : ∀ k, ηbar k ≤ trialLevel (ηbar k) (θ k) (m k) ∧ trialLevel (ηbar k) (θ k) (m k) < 1 :=
            fun k => htl (ηbar k) (θ k) (m k) (hηlt k) (hθmem k) hθ0 hθ2 (m k) le_rfl
          have hb0 : ∀ k, 0 ≤ b k := by
            intro k; rw [hb]
            have := (hηk k).2
            have : 0 ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := by linarith only [this]
            positivity
          have hdec : ∀ k, ‖F (x (k + 1))‖ ≤ ‖F (x k)‖ - t * b k := by
            intro k
            have := hacc k
            unfold SuffDecrease at this
            rw [hstep k, hb]
            linarith only [this]
          have hpartial : ∀ n : ℕ, t * ∑ i ∈ Finset.range n, b i ≤ ‖F (x 0)‖ - ‖F (x n)‖ := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, mul_add]
              have h := hdec n
              linarith only [h, ih]
          have hpartial' : ∀ n : ℕ, ∑ i ∈ Finset.range n, b i ≤ ‖F (x 0)‖ / t := by
            intro n
            have h1 := hpartial n
            have h2 := norm_nonneg (F (x n))
            exact (le_div_iff₀ ht0).2 (by linarith only [h1, h2])
          have hsum : Summable b := summable_of_sum_range_le hb0 hpartial'
          have hpass : ∀ k, x k ∈ Metric.ball xstar (min δ0 r) → ∀ η ∈ Set.Icc (ηbar k) 1,
              Γ * ((1 - η) * ‖F (x k)‖) < r →
              ‖F (x k + σ k η)‖ ≤ (1 - a * (1 - η)) * ‖F (x k)‖ := by
            intro k hk η hη hlt
            have hs := hΓb k (Metric.ball_subset_ball (min_le_left _ _) hk) η hη
            have hl := hlinr (x k) (Metric.ball_subset_ball (min_le_right _ _) hk) (σ k η)
              (lt_of_le_of_lt hs hlt)
            have he := (hEC k).2.2 η hη
            have hw : 0 ≤ (1 - η) * ‖F (x k)‖ := by
              have : 0 ≤ 1 - η := by linarith only [hη.2]
              positivity
            have h1 : ‖F (x k + σ k η)‖ ≤ ‖F (x k + σ k η) - F (x k) - fderiv ℝ F (x k) (σ k η)‖ +
                ‖F (x k) + fderiv ℝ F (x k) (σ k η)‖ := by
              have := norm_add_le (F (x k + σ k η) - F (x k) - fderiv ℝ F (x k) (σ k η))
                (F (x k) + fderiv ℝ F (x k) (σ k η))
              simpa using this
            have h2 : (1 - a) / (Γ + 1) * ‖σ k η‖ ≤ (1 - a) * ((1 - η) * ‖F (x k)‖) := by
              calc (1 - a) / (Γ + 1) * ‖σ k η‖ ≤ (1 - a) / (Γ + 1) * (Γ * ((1 - η) * ‖F (x k)‖)) :=
                    mul_le_mul_of_nonneg_left hs hεpos
                _ = ((1 - a) / (Γ + 1) * Γ) * ((1 - η) * ‖F (x k)‖) := by ring
                _ ≤ (1 - a) * ((1 - η) * ‖F (x k)‖) := mul_le_mul_of_nonneg_right hεΓ hw
            rw [he] at h1
            linarith only [h1, hl, h2]
          have hP : ∀ k, x k ∈ Metric.ball xstar (min δ0 r) → Γ * b k < θmin * r →
              m k = 0 ∧ ‖F (x (k + 1))‖ ≤ (1 - a * (1 - trialLevel (ηbar k) (θ k) (m k))) * ‖F (x k)‖ ∧
              ‖x (k + 1) - x k‖ ≤ Γ * b k := by
            intro k hk hbk
            have hm : m k = 0 := by
              by_contra hm
              obtain ⟨j, hj⟩ : ∃ j, m k = j + 1 := Nat.exists_eq_succ_of_ne_zero hm
              have hjlt : j < m k := by omega
              have hθj := hθmem k j hjlt
              obtain ⟨hl1, hl2⟩ := htl (ηbar k) (θ k) (m k) (hηlt k) (hθmem k) hθ0 hθ2 j (by omega)
              have hηk' : trialLevel (ηbar k) (θ k) (m k) =
                  1 - θ k j * (1 - trialLevel (ηbar k) (θ k) j) := by rw [hj]; rfl
              have hbk' : b k = θ k j * ((1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖) := by
                rw [hb, hηk']; ring
              have hw : 0 ≤ (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖ := by
                have : 0 ≤ 1 - trialLevel (ηbar k) (θ k) j := by linarith only [hl2]
                positivity
              have hlt : Γ * ((1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖) < r := by
                have h1 : θmin * (Γ * ((1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖)) ≤ Γ * b k := by
                  rw [hbk']
                  have := mul_nonneg hΓ0 hw
                  have h3 := mul_nonneg (sub_nonneg.2 hθj.1) this
                  linarith only [h3]
                have h2 := lt_of_le_of_lt h1 hbk
                exact lt_of_mul_lt_mul_left h2 hθ0.le
              have hp := hpass k hk _ ⟨hl1, hl2.le⟩ hlt
              apply hrej k j hjlt
              unfold SuffDecrease
              have := mul_nonneg (sub_nonneg.2 hta) hw
              linarith only [hp, this]
            have hbr : Γ * ((1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖) < r := by
              rw [← hb]; have h3 : θmin * r < 1 * r := mul_lt_mul_of_pos_right (by linarith only [hθ1, hθ2]) hr
              linarith only [h3, hbk]
            refine ⟨hm, ?_, ?_⟩
            · rw [hstep k]; exact hpass k hk _ ⟨(hηk k).1, (hηk k).2.le⟩ hbr
            · rw [hstep k, add_sub_cancel_left, hb]
              exact hΓb k (Metric.ball_subset_ball (min_le_left _ _) hk) _ ⟨(hηk k).1, (hηk k).2.le⟩
          have hbt : Tendsto b atTop (𝓝 0) := hsum.tendsto_atTop_zero
          have hST : ∀ n, ∑ i ∈ Finset.range n, b i ≤ ∑' i, b i :=
            fun n => hsum.sum_le_tsum (Finset.range n) (fun i _ => hb0 i)
          have hSt : Tendsto (fun n => ∑ i ∈ Finset.range n, b i) atTop (𝓝 (∑' i, b i)) :=
            hsum.hasSum.tendsto_sum_nat
          have hstay : ∀ ε' > 0, ∃ K, ∀ j ≥ K, dist (x j) xstar < ε' ∧
              x j ∈ Metric.ball xstar (min δ0 r) ∧ Γ * b j < θmin * r := by
            intro ε' hε'
            set e := min ε' (min δ0 r) with he
            have hepos : 0 < e := by positivity
            have h0 : Tendsto (fun k => Γ * b k) atTop (𝓝 0) := by
              simpa using hbt.const_mul Γ
            obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((tendsto_order.1 h0).2 (θmin * r) (by positivity))
            have h1 : Tendsto (fun k => Γ * (∑' i, b i - ∑ i ∈ Finset.range k, b i)) atTop (𝓝 0) := by
              simpa using ((tendsto_const_nhds (x := ∑' i, b i)).sub hSt).const_mul Γ
            obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((tendsto_order.1 h1).2 (e / 2) (by positivity))
            have hfr := hcluster.frequently (p := fun y => y ∈ Metric.ball xstar (e / 2))
              (Metric.ball_mem_nhds xstar (by positivity))
            obtain ⟨K, hK, hxK⟩ := frequently_atTop.1 hfr (max N0 N1)
            have hKN0 : N0 ≤ K := le_trans (le_max_left _ _) hK
            have hKN1 : N1 ≤ K := le_trans (le_max_right _ _) hK
            have hxK' : dist (x K) xstar < e / 2 := hxK
            have hTK := hN1 K hKN1
            have hin : ∀ j ≥ K, dist (x j) (x K) ≤ Γ * (∑ i ∈ Finset.range j, b i -
                ∑ i ∈ Finset.range K, b i) → dist (x j) xstar < e := by
              intro j hj hd
              have hSTj := hST j
              have : Γ * (∑ i ∈ Finset.range j, b i - ∑ i ∈ Finset.range K, b i) ≤
                  Γ * (∑' i, b i - ∑ i ∈ Finset.range K, b i) :=
                mul_le_mul_of_nonneg_left (by linarith only [hSTj]) hΓ0
              calc dist (x j) xstar ≤ dist (x j) (x K) + dist (x K) xstar := dist_triangle _ _ _
                _ < e := by linarith only [hd, this, hTK, hxK']
            have hd : ∀ j ≥ K, dist (x j) (x K) ≤ Γ * (∑ i ∈ Finset.range j, b i -
                ∑ i ∈ Finset.range K, b i) := by
              intro j hj
              induction j, hj using Nat.le_induction with
              | base => simp
              | succ j hj ih =>
                have hjb := hin j hj ih
                have hjball : x j ∈ Metric.ball xstar (min δ0 r) :=
                  Metric.mem_ball.2 (lt_of_lt_of_le hjb (min_le_right _ _))
                have hstp := (hP j hjball (hN0 j (le_trans hKN0 hj))).2.2
                rw [Finset.sum_range_succ]
                calc dist (x (j + 1)) (x K) ≤ dist (x (j + 1)) (x j) + dist (x j) (x K) :=
                      dist_triangle _ _ _
                  _ ≤ Γ * b j + Γ * (∑ i ∈ Finset.range j, b i - ∑ i ∈ Finset.range K, b i) := by
                      rw [dist_eq_norm]; linarith only [hstp, ih]
                  _ = _ := by ring
            refine ⟨K, fun j hj => ?_⟩
            have hjb := hin j hj (hd j hj)
            refine ⟨lt_of_lt_of_le hjb (min_le_left _ _),
              Metric.mem_ball.2 (lt_of_lt_of_le hjb (min_le_right _ _)), hN0 j (le_trans hKN0 hj)⟩
          have hlim : Tendsto x atTop (𝓝 xstar) := by
            rw [Metric.tendsto_atTop]
            intro ε' hε'
            obtain ⟨K, hK⟩ := hstay ε' hε'
            exact ⟨K, fun j hj => (hK j hj).1⟩
          obtain ⟨K, hK⟩ := hstay 1 one_pos
          have hPK : ∀ j ≥ K, m j = 0 ∧ ‖F (x (j + 1))‖ ≤
              (1 - a * (1 - trialLevel (ηbar j) (θ j) (m j))) * ‖F (x j)‖ := by
            intro j hj
            have := hP j (hK j hj).2.1 (hK j hj).2.2
            exact ⟨this.1, this.2.1⟩
          obtain ⟨c, hc1, hc⟩ := hfin K hPK
          have hFt : Tendsto (fun j => ‖F (x j)‖) atTop (𝓝 0) := by
            have hg : Tendsto (fun j => b j / (1 - c)) atTop (𝓝 0) := by
              simpa using hbt.div_const (1 - c)
            refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hg
            refine eventually_atTop.2 ⟨K, fun j hj => ?_⟩
            rw [le_div_iff₀ (by linarith only [hc1]), hb]
            have hcj := hc j hj
            have hn0 := norm_nonneg (F (x j))
            have := mul_le_mul_of_nonneg_left (sub_le_sub_left hcj 1) hn0
            linarith only [this]
          have hFt' : Tendsto (fun j => ‖F (x j)‖) atTop (𝓝 ‖F xstar‖) :=
            ((hF.continuous.tendsto xstar).comp hlim).norm
          have hFx : ‖F xstar‖ = 0 := tendsto_nhds_unique hFt' hFt
          refine ⟨norm_eq_zero.1 hFx, hlim, eventually_atTop.2 ⟨K, fun j hj => ?_⟩⟩
          rw [(hPK j hj).1]
          rfl)
