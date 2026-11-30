-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.theorem_8_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:30.86464+00:00
-- url     : https://prove2.me/submissions/4693780d-45ba-43be-bfaa-15eef3479ade

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_99.hex_4c.Def_GlobalInexactNewton_Backtracking_Supplement_EqualityCurves
import Definitions.hex_98.hex_da.Def_GlobalInexactNewton_Backtracking_Supplement_ResidualCurve

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (F : E → E) (hF : ContDiff ℝ 1 F)
    (ηmax t θmin θmax : ℝ) (x : ℕ → E) (ηbar : ℕ → ℝ)
    (σ : ℕ → ℝ → E) (θ : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (K : ℕ → ℕ → Submodule ℝ E) (z : ℕ → ℕ → E) (q : ℕ → ℕ → ℕ) (N : ℕ → ℕ)
    (hrun : IsECMRRun F ηmax t θmin θmax x ηbar σ θ m)
    (hcurve : ∀ k, IsResidualCurve F (x k) (ηbar k) (σ k) (K k) (z k) (q k) (N k))
    (hfirst : ∀ k, F (x k) ≠ 0 → firstVertexLevel F (x k) (ηbar k) (z k) (q k) ≤ ηmax)
    (xstar : E) (hcluster : MapClusterPt xstar atTop x)
    (hinv : (fderiv ℝ F xstar).IsInvertible) :
    F xstar = 0 ∧ Tendsto x atTop (𝓝 xstar) ∧
      ∀ᶠ k in atTop, trialLevel (ηbar k) (θ k) (m k) = ηbar k := by
        have hgen : ∀ (xk : E) (ηb : ℝ) (σk : ℝ → E)
            (Kk : ℕ → Submodule ℝ E) (zk : ℕ → E) (qk : ℕ → ℕ) (Nk : ℕ)
            (hηb0 : 0 ≤ ηb)
            (heqk : IsEqualityCurve F xk ηb σk)
            (hc : IsResidualCurve F xk ηb σk Kk zk qk Nk)
            (hfirst : F xk ≠ 0 → firstVertexLevel F xk ηb zk qk ≤ ηmax)
            (hηmax0 : 0 ≤ ηmax) (hηmax1 : ηmax < 1),
            ∀ η ∈ Set.Icc ηb 1,
              (1 - ηmax) * ‖fderiv ℝ F xk (σk η)‖ ≤ 2 * (1 - η) * ‖F xk‖ := by
          intro xk ηb σk Kk zk qk Nk hηb0 heqk hc hfirst hηmax0 hηmax1
          intro η hη
          have heqη := heqk.2.2 η hη
          rcases hc with ⟨hF0k, hσ0⟩ | ⟨hFk, hmeth, hN, hq0, hqmono, hlev, hlast, hbar, hseg⟩
          · rw [hσ0 η hη, map_zero, norm_zero, mul_zero]
            have : 0 ≤ 1 - η := by linarith [hη.2]
            positivity
          · have ha : 0 < ‖F xk‖ := norm_pos_iff.2 hFk
            have hJn : ‖fderiv ℝ F xk (σk η)‖ ≤ ‖F xk + fderiv ℝ F xk (σk η)‖ + ‖F xk‖ := by
              calc _ = ‖(F xk + fderiv ℝ F xk (σk η)) - F xk‖ := by congr 1; abel
                _ ≤ _ := norm_sub_le _ _
            rw [heqη] at hJn
            by_cases hle : η ≤ ηmax
            · have h1 : (1 - ηmax) * ‖fderiv ℝ F xk (σk η)‖ ≤ (1 - ηmax) * (η * ‖F xk‖ + ‖F xk‖) :=
                mul_le_mul_of_nonneg_left hJn (by linarith)
              have h2 : 0 ≤ (1 + η) * ‖F xk‖ := by
                have : 0 ≤ η := le_trans hηb0 hη.1
                positivity
              have h3 : (1 - ηmax) * ((1 + η) * ‖F xk‖) ≤ (1 - η) * ((1 + η) * ‖F xk‖) :=
                mul_le_mul_of_nonneg_right (by linarith) h2
              have h4 : 0 ≤ (1 - η) * (1 - η) * ‖F xk‖ := by
                have : 0 ≤ 1 - η := by linarith [hη.2]
                positivity
              linarith
            · push Not at hle
              have hfv := hfirst hFk
              unfold firstVertexLevel at hfv
              have hρ1max : retainedLevel F xk zk qk 1 ≤ ηmax := le_trans (le_max_right _ _) hfv
              have hρ1nn : 0 ≤ retainedLevel F xk zk qk 1 := by
                unfold retainedLevel; positivity
              have hR1 : ‖F xk + fderiv ℝ F xk (zk (qk 1))‖ = retainedLevel F xk zk qk 1 * ‖F xk‖ := by
                unfold retainedLevel; field_simp
              have hρ0 : retainedLevel F xk zk qk 0 = 1 := by
                simp [retainedLevel, hq0, hmeth.2.1, ha.ne']
              have hση := hseg 0 hN η ⟨le_trans hfv hle.le, by rw [hρ0]; exact hη.2⟩
              rw [hq0, hmeth.2.1] at hση
              simp only [residualSegment, smul_zero, zero_add] at hση
              have hn1 : ‖-F xk - fderiv ℝ F xk (zk (qk 1))‖ = ‖F xk + fderiv ℝ F xk (zk (qk 1))‖ := by
                rw [← norm_neg]; congr 1; abel
              have hn0 : ‖-F xk - fderiv ℝ F xk 0‖ = ‖F xk‖ := by simp
              rw [hn1, hn0, hR1] at hση
              set ρ1 := retainedLevel F xk zk qk 1 with hρ1
              set a := ‖F xk‖ with ha_def
              set w := zk (qk 1) with hw
              set τ := √(((η * a) ^ 2 - (ρ1 * a) ^ 2) / (a ^ 2 - (ρ1 * a) ^ 2)) with hτ
              have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
              have hden : 0 < a ^ 2 - (ρ1 * a) ^ 2 := by
                have : ρ1 < 1 := by linarith
                have : 0 < 1 - ρ1 ^ 2 := by
                  have h := mul_pos (sub_pos.2 this) (by linarith : (0:ℝ) < 1 + ρ1)
                  linarith
                have : a ^ 2 - (ρ1 * a) ^ 2 = a ^ 2 * (1 - ρ1 ^ 2) := by ring
                rw [this]; positivity
              have hτ1 : τ ≤ 1 := by
                rw [hτ, Real.sqrt_le_one, div_le_one hden]
                have hη0 : 0 ≤ η := le_trans hηb0 hη.1
                have : (η * a) ^ 2 ≤ a ^ 2 := by
                  have h1 : η * a ≤ a := mul_le_of_le_one_left ha.le hη.2
                  have h2 : 0 ≤ η * a := by positivity
                  have h3 := mul_le_mul h1 h1 h2 ha.le
                  linarith
                linarith
              set l := 1 - τ with hl
              have hl0 : 0 ≤ l := by linarith
              have hl1 : l ≤ 1 := by linarith
              rw [hση] at heqη ⊢
              have hconvx : F xk + fderiv ℝ F xk (l • w) = (1 - l) • F xk + l • (F xk + fderiv ℝ F xk w) := by
                rw [map_smul]; module
              have hnc : ‖F xk + fderiv ℝ F xk (l • w)‖ ≤ (1 - l) * a + l * (ρ1 * a) := by
                rw [hconvx]
                calc _ ≤ ‖(1 - l) • F xk‖ + ‖l • (F xk + fderiv ℝ F xk w)‖ := norm_add_le _ _
                  _ = (1 - l) * a + l * (ρ1 * a) := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
                      abs_of_nonneg (by linarith), hR1]
              rw [heqη] at hnc
              have hJw : ‖fderiv ℝ F xk w‖ ≤ ρ1 * a + a := by
                calc _ = ‖(F xk + fderiv ℝ F xk w) - F xk‖ := by congr 1; abel
                  _ ≤ _ := norm_sub_le _ _
                  _ = ρ1 * a + a := by rw [hR1]
              rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0]
              have k1 : l * (1 - ρ1) ≤ 1 - η := by
                have : (l * (1 - ρ1) - (1 - η)) * a ≤ 0 := by linarith
                by_contra hc
                push Not at hc
                have : 0 < (l * (1 - ρ1) - (1 - η)) * a := mul_pos (sub_pos.2 hc) ha
                linarith
              have k2 : l * (1 - ηmax) ≤ 1 - η := by
                have := mul_le_mul_of_nonneg_left (by linarith : 1 - ηmax ≤ 1 - ρ1) hl0
                linarith
              have k3 : l * ‖fderiv ℝ F xk w‖ ≤ l * (2 * a) :=
                mul_le_mul_of_nonneg_left (by
                  have := mul_le_of_le_one_left ha.le (by linarith : ρ1 ≤ 1)
                  linarith) hl0
              have k4 : (1 - ηmax) * (l * ‖fderiv ℝ F xk w‖) ≤ (1 - ηmax) * (l * (2 * a)) :=
                mul_le_mul_of_nonneg_left k3 (by linarith)
              have k5 : (l * (1 - ηmax)) * (2 * a) ≤ (1 - η) * (2 * a) :=
                mul_le_mul_of_nonneg_right k2 (by positivity)
              linarith
        obtain ⟨hmr, heq⟩ := hrun
        have ht0 : 0 < t := hmr.t_mem.1
        have ht1 : t < 1 := hmr.t_mem.2
        have hηmax0 : 0 ≤ ηmax := hmr.ηmax_mem.1
        have hηmax1 : ηmax < 1 := hmr.ηmax_mem.2
        obtain ⟨hθmin0, hθminmax, hθmax1⟩ := hmr.θ_bounds
        have hηbar0 : ∀ k, 0 ≤ ηbar k := fun k => (hmr.ηbar_mem k).1
        have hηbar1 : ∀ k, ηbar k ≤ ηmax := fun k => (hmr.ηbar_mem k).2
        have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
        have hFc : Continuous F := hF.continuous
        have hJc : Continuous (fun y => fderiv ℝ F y) := hF.continuous_fderiv (by norm_num)
        obtain ⟨e, he⟩ := hinv
        set c0 : ℝ := ‖(e.symm : E →L[ℝ] E)‖ + 1 with hc0
        have hc0pos : 0 < c0 := by positivity
        have hlow : ∀ v : E, ‖v‖ ≤ c0 * ‖fderiv ℝ F xstar v‖ := by
          intro v
          have h1 : v = (e.symm : E →L[ℝ] E) (fderiv ℝ F xstar v) := by
            rw [← he]; simp
          calc ‖v‖ = ‖(e.symm : E →L[ℝ] E) (fderiv ℝ F xstar v)‖ := by rw [← h1]
            _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖fderiv ℝ F xstar v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ c0 * ‖fderiv ℝ F xstar v‖ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                rw [hc0]; linarith
        have h1ηmax : 0 < 1 - ηmax := by linarith
        set M : ℝ := 4 * c0 / (1 - ηmax) with hM
        have hMpos : 0 < M := div_pos (by positivity) h1ηmax
        set ε : ℝ := min (1 / (2 * c0)) ((1 - t) / (2 * M)) with hε
        have hεpos : 0 < ε := lt_min (by positivity) (div_pos (by linarith) (by positivity))
        have hε1 : ε * (2 * c0) ≤ 1 := by
          have := min_le_left (1 / (2 * c0)) ((1 - t) / (2 * M))
          rw [← hε] at this
          rw [le_div_iff₀ (by positivity)] at this
          linarith
        have hε2 : 2 * ε * M ≤ 1 - t := by
          have := min_le_right (1 / (2 * c0)) ((1 - t) / (2 * M))
          rw [← hε] at this
          rw [le_div_iff₀ (by positivity)] at this
          linarith
        obtain ⟨r, hr0, hr⟩ : ∃ r > 0, ∀ y, dist y xstar < r →
            dist (fderiv ℝ F y) (fderiv ℝ F xstar) < ε :=
          Metric.continuous_iff.1 hJc xstar ε hεpos
        have hr' : ∀ y, dist y xstar < r → ‖fderiv ℝ F y - fderiv ℝ F xstar‖ < ε := by
          intro y hy; rw [← dist_eq_norm]; exact hr y hy
        -- lower bound for derivatives near xstar
        have hlowk : ∀ y, dist y xstar < r → ∀ v, ‖v‖ ≤ 2 * c0 * ‖fderiv ℝ F y v‖ := by
          intro y hy v
          have h1 : ‖(fderiv ℝ F xstar - fderiv ℝ F y) v‖ ≤ ‖fderiv ℝ F xstar - fderiv ℝ F y‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖fderiv ℝ F xstar - fderiv ℝ F y‖ < ε := by
            rw [norm_sub_rev]; exact hr' y hy
          have h3 : fderiv ℝ F xstar v = fderiv ℝ F y v + (fderiv ℝ F xstar - fderiv ℝ F y) v := by
            simp
          have h4 : ‖fderiv ℝ F xstar v‖ ≤ ‖fderiv ℝ F y v‖ + ε * ‖v‖ := by
            rw [h3]
            calc _ ≤ ‖fderiv ℝ F y v‖ + ‖(fderiv ℝ F xstar - fderiv ℝ F y) v‖ := norm_add_le _ _
              _ ≤ _ := by
                have : ‖fderiv ℝ F xstar - fderiv ℝ F y‖ * ‖v‖ ≤ ε * ‖v‖ :=
                  mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
                linarith
          have h5 := hlow v
          have h6 : c0 * (ε * ‖v‖) ≤ ‖v‖ / 2 := by
            have := mul_le_mul_of_nonneg_right hε1 (norm_nonneg v)
            linarith
          have h7 := mul_le_mul_of_nonneg_left h4 hc0pos.le
          linarith
        -- Taylor estimate
        have htaylor : ∀ y, dist y xstar < r → ∀ s, dist (y + s) xstar < r →
            ‖F (y + s) - F y - fderiv ℝ F y s‖ ≤ 2 * ε * ‖s‖ := by
          intro y hy s hys
          set g : E → E := F - ⇑(fderiv ℝ F y) with hg
          have hgd : ∀ u ∈ Metric.ball xstar r, DifferentiableAt ℝ g u :=
            fun u _ => (hFd u).sub (fderiv ℝ F y).differentiableAt
          have hgb : ∀ u ∈ Metric.ball xstar r, ‖fderiv ℝ g u‖ ≤ 2 * ε := by
            intro u hu
            have : fderiv ℝ g u = fderiv ℝ F u - fderiv ℝ F y := by
              rw [hg, fderiv_sub (hFd u) (fderiv ℝ F y).differentiableAt, ContinuousLinearMap.fderiv]
            rw [this]
            have h1 := hr' u hu
            have h2 := hr' y hy
            calc ‖fderiv ℝ F u - fderiv ℝ F y‖
                = ‖(fderiv ℝ F u - fderiv ℝ F xstar) - (fderiv ℝ F y - fderiv ℝ F xstar)‖ := by
                  congr 1; abel
              _ ≤ ‖fderiv ℝ F u - fderiv ℝ F xstar‖ + ‖fderiv ℝ F y - fderiv ℝ F xstar‖ :=
                  norm_sub_le _ _
              _ ≤ 2 * ε := by linarith
          have := Convex.norm_image_sub_le_of_norm_fderiv_le hgd hgb (convex_ball xstar r)
            (show y ∈ Metric.ball xstar r from hy) (show y + s ∈ Metric.ball xstar r from hys)
          have e1 : g (y + s) - g y = F (y + s) - F y - fderiv ℝ F y s := by
            simp only [hg, Pi.sub_apply, map_add]; abel
          rw [e1, add_sub_cancel_left] at this
          exact this
        -- trial levels
        have htl : ∀ k, ∀ j ≤ m k, 0 < 1 - trialLevel (ηbar k) (θ k) j ∧
            1 - trialLevel (ηbar k) (θ k) j ≤ 1 - ηbar k := by
          intro k j
          induction j with
          | zero =>
            intro _
            simp only [trialLevel]
            constructor
            · linarith [hηbar1 k]
            · exact le_rfl
          | succ j ih =>
            intro hj
            obtain ⟨ih1, ih2⟩ := ih (by omega)
            have hθ := hmr.θ_mem k j (by omega)
            have e1 : 1 - trialLevel (ηbar k) (θ k) (j + 1) = θ k j * (1 - trialLevel (ηbar k) (θ k) j) := by
              simp only [trialLevel]; ring
            rw [e1]
            constructor
            · have : 0 < θ k j := by linarith [hθ.1]
              positivity
            · have : θ k j ≤ 1 := by linarith [hθ.2]
              have := mul_le_mul_of_nonneg_right this ih1.le
              linarith
        have hηk : ∀ k, trialLevel (ηbar k) (θ k) (m k) ∈ Set.Icc (ηbar k) 1 := by
          intro k
          obtain ⟨h1, h2⟩ := htl k (m k) le_rfl
          exact ⟨by linarith, by linarith⟩
        -- Jacobian-image bound along the curve
        have hJbd : ∀ k, ∀ η ∈ Set.Icc (ηbar k) 1,
            (1 - ηmax) * ‖fderiv ℝ F (x k) (σ k η)‖ ≤ 2 * (1 - η) * ‖F (x k)‖ := by
          intro k
          exact hgen (x k) (ηbar k) (σ k) (K k) (z k) (q k) (N k) (hηbar0 k) (heq k) (hcurve k) (hfirst k) hηmax0 hηmax1
        have hstepbd : ∀ k, dist (x k) xstar < r → ∀ η ∈ Set.Icc (ηbar k) 1,
            ‖σ k η‖ ≤ M * (1 - η) * ‖F (x k)‖ := by
          intro k hk η hη
          have h1 := hlowk (x k) hk (σ k η)
          have h2 := hJbd k η hη
          have h3 : ‖fderiv ℝ F (x k) (σ k η)‖ ≤ 2 * (1 - η) * ‖F (x k)‖ / (1 - ηmax) := by
            rw [le_div_iff₀ h1ηmax]; linarith
          calc ‖σ k η‖ ≤ 2 * c0 * ‖fderiv ℝ F (x k) (σ k η)‖ := h1
            _ ≤ 2 * c0 * (2 * (1 - η) * ‖F (x k)‖ / (1 - ηmax)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = M * (1 - η) * ‖F (x k)‖ := by rw [hM]; ring
        have hkey : ∀ k, dist (x k) xstar < r / 2 → ∀ η ∈ Set.Icc (ηbar k) 1,
            M * (1 - η) * ‖F (x k)‖ < r / 2 → SuffDecrease F t (x k) (σ k η) η := by
          intro k hk η hη hsmall
          have hkr : dist (x k) xstar < r := by linarith
          have hs := hstepbd k hkr η hη
          have hs2 : dist (x k + σ k η) xstar < r := by
            calc dist (x k + σ k η) xstar ≤ dist (x k) xstar + ‖σ k η‖ := by
                  rw [dist_eq_norm, dist_eq_norm]
                  calc ‖x k + σ k η - xstar‖ = ‖(x k - xstar) + σ k η‖ := by congr 1; abel
                    _ ≤ _ := norm_add_le _ _
              _ < r := by linarith
          have ht := htaylor (x k) hkr (σ k η) hs2
          have heqk := (heq k).2.2 η hη
          have h1 : ‖F (x k + σ k η)‖ ≤ ‖F (x k) + fderiv ℝ F (x k) (σ k η)‖ +
              ‖F (x k + σ k η) - F (x k) - fderiv ℝ F (x k) (σ k η)‖ := by
            calc ‖F (x k + σ k η)‖ = ‖(F (x k) + fderiv ℝ F (x k) (σ k η)) +
                (F (x k + σ k η) - F (x k) - fderiv ℝ F (x k) (σ k η))‖ := by congr 1; abel
              _ ≤ _ := norm_add_le _ _
          rw [heqk] at h1
          have h1η : 0 ≤ 1 - η := by linarith [hη.2]
          have ha : 0 ≤ ‖F (x k)‖ := norm_nonneg _
          have h2 : 2 * ε * ‖σ k η‖ ≤ 2 * ε * (M * (1 - η) * ‖F (x k)‖) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
          have h3 : 2 * ε * M * ((1 - η) * ‖F (x k)‖) ≤ (1 - t) * ((1 - η) * ‖F (x k)‖) :=
            mul_le_mul_of_nonneg_right hε2 (by positivity)
          unfold SuffDecrease
          linarith
        -- main argument
        have hdec : ∀ k, t * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ ≤
            ‖F (x k)‖ - ‖F (x (k + 1))‖ := by
          intro k
          have := hmr.accepted k
          unfold SuffDecrease at this
          rw [hmr.step k]
          linarith
        have hanti : Antitone (fun k => ‖F (x k)‖) := by
          apply antitone_nat_of_succ_le
          intro k
          have h1 := hdec k
          have h2 : 0 ≤ t * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ := by
            have := (hηk k).2
            have : 0 ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := by linarith
            positivity
          show ‖F (x (k + 1))‖ ≤ ‖F (x k)‖
          linarith
        have hfreqF : ∀ U ∈ 𝓝 xstar, ∃ᶠ k in atTop, x k ∈ U :=
          mapClusterPt_iff_frequently.1 hcluster
        have hF0 : F xstar = 0 := by
          by_contra hne
          have hL : 0 < ‖F xstar‖ := norm_pos_iff.2 hne
          have hge : ∀ k, ‖F xstar‖ ≤ ‖F (x k)‖ := by
            intro k
            by_contra h
            push Not at h
            have hU : {y | ‖F (x k)‖ < ‖F y‖} ∈ 𝓝 xstar :=
              (isOpen_lt continuous_const (continuous_norm.comp hFc)).mem_nhds h
            obtain ⟨n, hn, hxn⟩ := Filter.frequently_atTop.1 (hfreqF _ hU) k
            have := hanti hn
            simp only [Set.mem_ofPred_eq] at hxn
            linarith
          have hlim : Tendsto (fun k => ‖F (x k)‖) atTop (𝓝 (⨅ i, ‖F (x i)‖)) :=
            tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩
          have hdiff : Tendsto (fun k => ‖F (x k)‖ - ‖F (x (k + 1))‖) atTop (𝓝 0) := by
            have := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
            simpa using this
          have hη1 : Tendsto (fun k => 1 - trialLevel (ηbar k) (θ k) (m k)) atTop (𝓝 0) := by
            have hup := hdiff.div_const (t * ‖F xstar‖)
            rw [zero_div] at hup
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
            · intro k
              have := (hηk k).2
              show 0 ≤ 1 - trialLevel (ηbar k) (θ k) (m k)
              linarith
            · intro k
              show 1 - trialLevel (ηbar k) (θ k) (m k) ≤
                (‖F (x k)‖ - ‖F (x (k + 1))‖) / (t * ‖F xstar‖)
              rw [le_div_iff₀ (by positivity)]
              have h1 := hdec k
              have h2 := hge k
              have h3 : 0 ≤ 1 - trialLevel (ηbar k) (θ k) (m k) := by linarith [(hηk k).2]
              have h4 : t * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F xstar‖ ≤
                  t * (1 - trialLevel (ηbar k) (θ k) (m k)) * ‖F (x k)‖ :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
              linarith
          have hev1 : ∀ᶠ k in atTop, 1 - trialLevel (ηbar k) (θ k) (m k) < 1 - ηmax :=
            hη1.eventually (eventually_lt_nhds h1ηmax)
          have hev2 : ∀ᶠ k in atTop,
              (M * ‖F (x 0)‖ + 1) * (1 - trialLevel (ηbar k) (θ k) (m k)) < θmin * r / 2 := by
            have := hη1.const_mul (M * ‖F (x 0)‖ + 1)
            rw [mul_zero] at this
            exact this.eventually (eventually_lt_nhds (by positivity))
          obtain ⟨k, hk1, hk2, hk3⟩ := ((hfreqF _ (Metric.ball_mem_nhds xstar (half_pos hr0))).and_eventually
            (hev1.and hev2)).exists
          have hk1' : dist (x k) xstar < r / 2 := hk1
          have hm : m k ≠ 0 := by
            intro h0
            rw [h0] at hk2
            simp only [trialLevel] at hk2
            linarith [hηbar1 k]
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm
          apply hmr.rejected k j (by omega)
          obtain ⟨hp1, hp2⟩ := htl k j (by omega)
          apply hkey k hk1' _ ⟨by linarith, by linarith⟩
          have hθ := hmr.θ_mem k j (by omega)
          have e1 : 1 - trialLevel (ηbar k) (θ k) (m k) =
              θ k j * (1 - trialLevel (ηbar k) (θ k) j) := by
            rw [hj]; simp only [trialLevel]; ring
          rw [e1] at hk3
          have ha0 : ‖F (x k)‖ ≤ ‖F (x 0)‖ := hanti (Nat.zero_le k)
          have ha : 0 ≤ ‖F (x k)‖ := norm_nonneg _
          have g1 : θmin * (1 - trialLevel (ηbar k) (θ k) j) ≤ θ k j * (1 - trialLevel (ηbar k) (θ k) j) :=
            mul_le_mul_of_nonneg_right hθ.1 hp1.le
          have g2 : M * ‖F (x k)‖ * (θmin * (1 - trialLevel (ηbar k) (θ k) j)) ≤
              (M * ‖F (x 0)‖ + 1) * (θ k j * (1 - trialLevel (ηbar k) (θ k) j)) := by
            have : M * ‖F (x k)‖ ≤ M * ‖F (x 0)‖ + 1 := by
              have := mul_le_mul_of_nonneg_left ha0 hMpos.le
              linarith
            have h0 : 0 ≤ θmin * (1 - trialLevel (ηbar k) (θ k) j) := by positivity
            calc _ ≤ (M * ‖F (x 0)‖ + 1) * (θmin * (1 - trialLevel (ηbar k) (θ k) j)) :=
                  mul_le_mul_of_nonneg_right this h0
              _ ≤ _ := mul_le_mul_of_nonneg_left g1 (by positivity)
          have g3 : θmin * (M * (1 - trialLevel (ηbar k) (θ k) j) * ‖F (x k)‖) < θmin * (r / 2) := by
            linarith
          exact lt_of_mul_lt_mul_left g3 hθmin0.le
        -- smallness of residuals
        have hsmall : ∀ δ > 0, ∀ᶠ k in atTop, ‖F (x k)‖ < δ := by
          intro δ hδ
          have hU : {y | ‖F y‖ < δ} ∈ 𝓝 xstar :=
            (isOpen_lt (continuous_norm.comp hFc) continuous_const).mem_nhds (by simp [hF0, hδ])
          obtain ⟨k0, hk0⟩ := (hfreqF _ hU).exists
          exact eventually_atTop.2 ⟨k0, fun k hk => lt_of_le_of_lt (hanti hk) hk0⟩
        have hconv : Tendsto x atTop (𝓝 xstar) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          set δ' := min δ r with hδ'
          have hδ'pos : 0 < δ' := lt_min hδ hr0
          obtain ⟨k, hk1, hk2⟩ := ((hfreqF (Metric.ball xstar (δ' / 2))
            (Metric.ball_mem_nhds _ (by positivity))).and_eventually
            (hsmall (t * δ' / 2 / M) (by positivity))).exists
          have hk1' : dist (x k) xstar < δ' / 2 := hk1
          have hk2' : M * ‖F (x k)‖ < t * δ' / 2 := by
            rw [lt_div_iff₀ hMpos] at hk2; linarith
          have hclose : ∀ n, t * dist (x n) (x k) ≤ M * (‖F (x k)‖ - ‖F (x n)‖) →
              dist (x n) xstar < δ' := by
            intro n hn
            have hFn : 0 ≤ ‖F (x n)‖ := norm_nonneg _
            have : t * dist (x n) (x k) < t * (δ' / 2) := by
              have := mul_nonneg hMpos.le hFn
              linarith
            have := lt_of_mul_lt_mul_left this ht0.le
            calc dist (x n) xstar ≤ dist (x n) (x k) + dist (x k) xstar := dist_triangle _ _ _
              _ < δ' := by linarith
          have hind : ∀ n ≥ k, t * dist (x n) (x k) ≤ M * (‖F (x k)‖ - ‖F (x n)‖) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ n hn ih =>
              have hxn : dist (x n) xstar < r :=
                lt_of_lt_of_le (hclose n ih) (min_le_right _ _)
              have hs := hstepbd n hxn _ (hηk n)
              have hd := hdec n
              have e1 : dist (x (n + 1)) (x n) = ‖σ n (trialLevel (ηbar n) (θ n) (m n))‖ := by
                rw [dist_eq_norm, hmr.step n]; congr 1; abel
              have h1 : dist (x (n + 1)) (x k) ≤ dist (x (n + 1)) (x n) + dist (x n) (x k) :=
                dist_triangle _ _ _
              have h2 : t * ‖σ n (trialLevel (ηbar n) (θ n) (m n))‖ ≤
                  t * (M * (1 - trialLevel (ηbar n) (θ n) (m n)) * ‖F (x n)‖) :=
                mul_le_mul_of_nonneg_left hs ht0.le
              have h3 : M * (t * (1 - trialLevel (ηbar n) (θ n) (m n)) * ‖F (x n)‖) ≤
                  M * (‖F (x n)‖ - ‖F (x (n + 1))‖) := mul_le_mul_of_nonneg_left hd hMpos.le
              have h4 := mul_le_mul_of_nonneg_left h1 ht0.le
              rw [e1] at h4
              linarith
          refine ⟨k, fun n hn => ?_⟩
          exact lt_of_lt_of_le (hclose n (hind n hn)) (min_le_left _ _)
        refine ⟨hF0, hconv, ?_⟩
        have hev1 : ∀ᶠ k in atTop, x k ∈ Metric.ball xstar (r / 2) :=
          hconv.eventually (Metric.ball_mem_nhds xstar (half_pos hr0))
        have hev2 := hsmall (r / 2 / M) (by positivity)
        filter_upwards [hev1, hev2] with k hk1 hk2
        have hk1' : dist (x k) xstar < r / 2 := hk1
        by_contra hne
        have hm : m k ≠ 0 := by
          intro h0; apply hne; rw [h0]; rfl
        apply hmr.rejected k 0 (Nat.pos_of_ne_zero hm)
        have h0 : trialLevel (ηbar k) (θ k) 0 = ηbar k := rfl
        rw [h0]
        apply hkey k hk1' (ηbar k) ⟨le_rfl, by linarith [hηbar1 k]⟩
        rw [lt_div_iff₀ hMpos] at hk2
        have := hηbar0 k
        have ha : 0 ≤ ‖F (x k)‖ := norm_nonneg _
        have hb : 0 ≤ M * ηbar k * ‖F (x k)‖ := mul_nonneg (mul_nonneg hMpos.le this) ha
        have hc : M * (1 - ηbar k) * ‖F (x k)‖ = ‖F (x k)‖ * M - M * ηbar k * ‖F (x k)‖ := by ring
        linarith
