-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:57.089329+00:00
-- url     : https://prove2.me/submissions/f835652d-c4ef-48dd-81e2-68b43e2559d8

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_95.hex_21.Def_GlobalInexactNewton_Backtracking_Supplement_PiecewiseInexact

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (F : E → E) (hF : ContDiff ℝ 1 F)
    (ηmax t θmin θmax : ℝ) (x : ℕ → E) (ηbar : ℕ → ℝ)
    (σ : ℕ → ℝ → E) (θ : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (hrun : IsMRRun F ηmax t θmin θmax x ηbar σ θ m)
    (hcurve : ∀ k, IsPiecewiseInexactCurve F (x k) ηmax (ηbar k) (σ k))
    (xstar : E) (hcluster : MapClusterPt xstar atTop x)
    (hinv : (fderiv ℝ F xstar).IsInvertible) :
    F xstar = 0 ∧ Tendsto x atTop (𝓝 xstar) ∧
      ∀ᶠ k in atTop, trialLevel (ηbar k) (θ k) (m k) = ηbar k := by
        classical
        obtain ⟨A, hA⟩ := hinv
        have hA_bound (v : E) : ‖v‖ ≤ (‖(A.symm : E →L[ℝ] E)‖ + 1) * ‖fderiv ℝ F xstar v‖ := by
          calc
            ‖v‖ = ‖A.symm (A v)‖ := by rw [A.symm_apply_apply]
            _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖A v‖ := (A.symm : E →L[ℝ] E).le_opNorm _
            _ ≤ (‖(A.symm : E →L[ℝ] E)‖ + 1) * ‖fderiv ℝ F xstar v‖ := by
              rw [← hA]
              change ‖(A.symm : E →L[ℝ] E)‖ * ‖A v‖ ≤ (‖(A.symm : E →L[ℝ] E)‖ + 1) * ‖A v‖
              nlinarith [norm_nonneg (A v)]
        let B : ℝ := ‖(A.symm : E →L[ℝ] E)‖ + 1
        have hB : 0 < B := by dsimp [B]; positivity
        have hstrict := hF.hasStrictFDerivAt (x := xstar) (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
        have hlocal : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
            (∀ z, dist z xstar < r → ∀ v : E, ‖v‖ ≤ (2 * B) * ‖fderiv ℝ F z v‖) ∧
            (∀ y z, dist y xstar < r → dist z xstar < r →
              ‖F y - F z - fderiv ℝ F z (y - z)‖ ≤ ε * ‖y - z‖) ∧
            (∀ y z, dist y xstar < r → dist z xstar < r →
              ‖y - z‖ ≤ (2 * B) * ‖F y - F z‖) := by
          intro ε hε
          let c := min (ε / 2) (1 / (2 * B))
          have hc : 0 < c := by dsimp [c]; positivity
          have hcε : c + c ≤ ε := by dsimp [c]; have := min_le_left (ε / 2) (1 / (2 * B)); linarith
          have hcB : B * c ≤ 1 / 2 := by
            have := min_le_right (ε / 2) (1 / (2 * B))
            dsimp [c]
            calc
              B * min (ε / 2) (1 / (2 * B)) ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left this hB.le
              _ = 1 / 2 := by field_simp
          have hd : ∀ᶠ z in 𝓝 xstar, ‖fderiv ℝ F z - fderiv ℝ F xstar‖ < c := by
            have := ((hF.continuous_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).continuousAt (x := xstar)).eventually (Metric.ball_mem_nhds _ hc)
            simpa [Metric.mem_ball, dist_eq_norm] using this
          obtain ⟨r₁, hr₁, hdr⟩ := Metric.mem_nhds_iff.mp hd
          have hs := hstrict.isLittleO.bound hc
          obtain ⟨r₂, hr₂, hsr⟩ := Metric.mem_nhds_iff.mp hs
          refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_, ?_⟩
          · intro z hz v
            have hz' := hdr (lt_of_lt_of_le hz (min_le_left _ _))
            have he : ‖fderiv ℝ F xstar v‖ ≤ ‖fderiv ℝ F z v‖ + c * ‖v‖ := by
              calc
                _ ≤ ‖fderiv ℝ F z v‖ + ‖(fderiv ℝ F z - fderiv ℝ F xstar) v‖ := by
                  have hh := norm_sub_le (fderiv ℝ F z v) ((fderiv ℝ F z - fderiv ℝ F xstar) v)
                  simpa only [sub_apply, sub_sub_cancel] using hh
                _ ≤ _ := add_le_add le_rfl ((fderiv ℝ F z - fderiv ℝ F xstar).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hz'.le (norm_nonneg v)))
            have hv := hA_bound v
            change ‖v‖ ≤ B * ‖fderiv ℝ F xstar v‖ at hv
            have := mul_le_mul_of_nonneg_left he hB.le
            have := mul_le_mul_of_nonneg_right hcB (norm_nonneg v)
            nlinarith
          · intro y z hy hz
            have hp : dist (y,z) (xstar,xstar) < r₂ := by
              rw [Prod.dist_eq]
              exact max_lt (lt_of_lt_of_le hy (min_le_right _ _)) (lt_of_lt_of_le hz (min_le_right _ _))
            have hs' := hsr hp
            have hd' := hdr (lt_of_lt_of_le hz (min_le_left _ _))
            calc
              _ ≤ ‖F y - F z - fderiv ℝ F xstar (y-z)‖ + ‖(fderiv ℝ F xstar - fderiv ℝ F z) (y-z)‖ := by
                convert norm_add_le (F y - F z - fderiv ℝ F xstar (y-z)) ((fderiv ℝ F xstar - fderiv ℝ F z) (y-z)) using 1 <;> simp <;> abel
              _ ≤ c * ‖y-z‖ + c * ‖y-z‖ := by
                apply add_le_add hs'
                exact ((fderiv ℝ F xstar - fderiv ℝ F z).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hd'.le) (norm_nonneg _))
              _ ≤ ε * ‖y-z‖ := by nlinarith [norm_nonneg (y-z)]
          · intro y z hy hz
            have hp : dist (y,z) (xstar,xstar) < r₂ := by
              rw [Prod.dist_eq]
              exact max_lt (lt_of_lt_of_le hy (min_le_right _ _)) (lt_of_lt_of_le hz (min_le_right _ _))
            have hs' := hsr hp
            have he : ‖fderiv ℝ F xstar (y-z)‖ ≤ ‖F y-F z‖ + c * ‖y-z‖ := by
              calc
                _ ≤ ‖F y-F z‖ + ‖F y-F z-fderiv ℝ F xstar (y-z)‖ := by
                  have hh := norm_sub_le (F y-F z) (F y-F z-fderiv ℝ F xstar (y-z))
                  simpa only [sub_sub_cancel] using hh
                _ ≤ _ := add_le_add le_rfl hs'
            have hv := hA_bound (y-z)
            change ‖y-z‖ ≤ B * ‖fderiv ℝ F xstar (y-z)‖ at hv
            have := mul_le_mul_of_nonneg_left he hB.le
            have := mul_le_mul_of_nonneg_right hcB (norm_nonneg (y-z))
            nlinarith
        have hηmax : ηmax < 1 := hrun.ηmax_mem.2
        have hθmin : 0 < θmin := hrun.θ_bounds.1
        have hθmax : θmax < 1 := hrun.θ_bounds.2.2
        have hθmin1 : θmin < 1 := lt_trans hrun.θ_bounds.2.1 hθmax
        let C : ℝ := 4 * B / (1 - ηmax)
        have hC : 0 < C := by dsimp [C]; positivity
        have hcurvebound : ∀ k, (∀ v : E, ‖v‖ ≤ (2 * B) * ‖fderiv ℝ F (x k) v‖) →
            ∀ η ∈ Set.Icc (ηbar k) 1, ‖σ k η‖ ≤ C * (1 - η) * ‖F (x k)‖ := by
          intro k hder η hη
          obtain ⟨N, level, v, hN, hl0, hv0, hlN, hl1, hdec, hvertices, hparam⟩ := hcurve k
          have hlmono : ∀ i j : ℕ, i ≤ j → j ≤ N → level j ≤ level i := by
            intro i j hij hj
            induction hij with
            | refl => rfl
            | @step j hij ih => exact (hdec j (by omega)).le.trans (ih (by omega))
          have hlbound : ∀ j, j ≤ N → level j ∈ Set.Icc (ηbar k) 1 := by
            intro j hj
            constructor
            · rw [← hlN]; exact hlmono j N hj le_rfl
            · rw [← hl0]; exact hlmono 0 j (Nat.zero_le _) hj
          have hvbound : ∀ j, j ≤ N → ‖v j‖ ≤ C * (1 - level j) * ‖F (x k)‖ := by
            intro j hj
            by_cases hj0 : j = 0
            · simp [hj0, hv0, hl0]
            have hj1 : 1 ≤ j := by omega
            have hlj : level j ≤ ηmax := (hlmono 1 j hj1 hj).trans hl1
            have hlj1 := (hlbound j hj).2
            have hvres := hvertices j hj1 hj
            change ‖F (x k) + fderiv ℝ F (x k) (v j)‖ ≤ level j * ‖F (x k)‖ at hvres
            have hdv : ‖fderiv ℝ F (x k) (v j)‖ ≤ 2 * ‖F (x k)‖ := by
              have hh := norm_sub_le (F (x k) + fderiv ℝ F (x k) (v j)) (F (x k))
              simp only [add_sub_cancel_left] at hh
              nlinarith [norm_nonneg (F (x k))]
            have hcoeff : 4 * B ≤ C * (1 - level j) := by
              dsimp [C]
              rw [div_mul_eq_mul_div]
              apply (le_div_iff₀ (sub_pos.mpr hηmax)).2
              nlinarith
            calc
              ‖v j‖ ≤ 2 * B * ‖fderiv ℝ F (x k) (v j)‖ := hder _
              _ ≤ 4 * B * ‖F (x k)‖ := by nlinarith
              _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
          have hseg : ∃ j, j < N ∧ η ∈ Set.Icc (level (j+1)) (level j) := by
            by_contra hn
            have hs : ∀ j < N, η ≤ level j → η < level (j+1) := by
              intro j hj hle
              by_contra hh
              exact hn ⟨j, hj, le_of_not_gt hh, hle⟩
            have hle : ∀ j, j ≤ N → η ≤ level j := by
              intro j hj
              induction j with
              | zero => simpa [hl0] using hη.2
              | succ j ih => exact (hs j (by omega) (ih (by omega))).le
            have hh := hs (N-1) (by omega) (hle (N-1) (by omega))
            have heq : N - 1 + 1 = N := by omega
            rw [heq, hlN] at hh
            exact (not_lt_of_ge hη.1) hh
          obtain ⟨j, hj, hηj⟩ := hseg
          have hden : 0 < level j - level (j+1) := sub_pos.mpr (hdec j hj)
          have ha : 0 ≤ (η - level (j+1)) / (level j - level (j+1)) := div_nonneg (sub_nonneg.mpr hηj.1) hden.le
          have hb : 0 ≤ (level j - η) / (level j - level (j+1)) := div_nonneg (sub_nonneg.mpr hηj.2) hden.le
          rw [hparam j hj η hηj]
          calc
            _ ≤ ‖((η - level (j+1)) / (level j - level (j+1))) • v j‖ +
                ‖((level j - η) / (level j - level (j+1))) • v (j+1)‖ := norm_add_le _ _
            _ = ((η - level (j+1)) / (level j - level (j+1))) * ‖v j‖ +
                ((level j - η) / (level j - level (j+1))) * ‖v (j+1)‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ ((η - level (j+1)) / (level j - level (j+1))) * (C * (1-level j) * ‖F (x k)‖) +
                ((level j - η) / (level j - level (j+1))) * (C * (1-level (j+1)) * ‖F (x k)‖) :=
              add_le_add (mul_le_mul_of_nonneg_left (hvbound j (by omega)) ha)
                (mul_le_mul_of_nonneg_left (hvbound (j+1) (by omega)) hb)
            _ = _ := by field_simp; ring
        have hlevels : ∀ k j, j ≤ m k → ηbar k ≤ trialLevel (ηbar k) (θ k) j ∧
            0 ≤ trialLevel (ηbar k) (θ k) j ∧ trialLevel (ηbar k) (θ k) j < 1 := by
          intro k j hj
          induction j with
          | zero => simpa [trialLevel] using And.intro (hrun.ηbar_mem k).1 (lt_of_le_of_lt (hrun.ηbar_mem k).2 hηmax)
          | succ j ih =>
            obtain ⟨ha, hb, hc⟩ := ih (by omega)
            obtain ⟨htlo, hthi⟩ := hrun.θ_mem k j (by omega)
            have ht0 : 0 < θ k j := lt_of_lt_of_le hθmin htlo
            have ht1 : θ k j < 1 := lt_of_le_of_lt hthi hθmax
            simp only [trialLevel]
            constructor
            · nlinarith
            constructor <;> nlinarith
        let q : ℕ → ℝ := fun k => trialLevel (ηbar k) (θ k) (m k)
        have hq (k : ℕ) : q k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hlevels k (m k) le_rfl).2.1, (hlevels k (m k) le_rfl).2.2⟩
        have hqbar (k : ℕ) : ηbar k ≤ q k := (hlevels k (m k) le_rfl).1
        have hdecr (k : ℕ) : ‖F (x (k+1))‖ ≤ (1-t*(1-q k))*‖F (x k)‖ := by
          rw [hrun.step k]
          exact hrun.accepted k
        have hmono : Antitone (fun k => ‖F (x k)‖) := by
          apply antitone_nat_of_succ_le
          intro k
          have := hdecr k
          have hnon := mul_nonneg (mul_nonneg hrun.t_mem.1.le (sub_pos.mpr (hq k).2).le) (norm_nonneg (F (x k)))
          nlinarith
        obtain ⟨φ, hφ, hsub⟩ := hcluster.tendsto_subseq
        have hRlim : Tendsto (fun k => ‖F (x k)‖) atTop (𝓝 ‖F xstar‖) := by
          have hbdd : BddBelow (Set.range (fun k => ‖F (x k)‖)) := ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
          have ht := tendsto_atTop_ciInf hmono hbdd
          have heq := tendsto_nhds_unique (ht.comp hφ.tendsto_atTop) ((hF.continuous.tendsto xstar).comp hsub |>.norm)
          rwa [heq] at ht
        have hRlower (k : ℕ) : ‖F xstar‖ ≤ ‖F (x k)‖ := hmono.le_of_tendsto hRlim k
        let ε : ℝ := (1-t) / C
        have hε : 0 < ε := div_pos (sub_pos.mpr hrun.t_mem.2) hC
        have hεC : ε * C = 1-t := by dsimp [ε]; field_simp
        obtain ⟨r, hr, hder, htaylor, hinj⟩ := hlocal ε hε
        have hcb (k : ℕ) (hk : dist (x k) xstar < r) (η : ℝ) (hη : η ∈ Set.Icc (ηbar k) 1) :
            ‖σ k η‖ ≤ C * (1-η) * ‖F (x k)‖ := hcurvebound k (hder _ hk) η hη
        have hsuff (k : ℕ) (hk : dist (x k) xstar < r) (η : ℝ)
            (hη : η ∈ Set.Icc (ηbar k) 1) (hy : dist (x k + σ k η) xstar < r) :
            SuffDecrease F t (x k) (σ k η) η := by
          have hrem := htaylor (x k + σ k η) (x k) hy hk
          simp only [add_sub_cancel_left] at hrem
          have hi := hrun.curve k η hη
          change ‖F (x k) + fderiv ℝ F (x k) (σ k η)‖ ≤ η * ‖F (x k)‖ at hi
          have hbound := hcb k hk η hη
          change ‖F (x k + σ k η)‖ ≤ _
          calc
            _ ≤ ‖F (x k) + fderiv ℝ F (x k) (σ k η)‖ +
                ‖F (x k + σ k η) - F (x k) - fderiv ℝ F (x k) (σ k η)‖ := by
              convert norm_add_le (F (x k) + fderiv ℝ F (x k) (σ k η))
                (F (x k + σ k η) - F (x k) - fderiv ℝ F (x k) (σ k η)) using 1 <;> congr 1 <;> abel
            _ ≤ η * ‖F (x k)‖ + ε * ‖σ k η‖ := add_le_add hi hrem
            _ ≤ η * ‖F (x k)‖ + ε * (C * (1-η) * ‖F (x k)‖) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound hε.le)
            _ = (η + (ε*C)*(1-η)) * ‖F (x k)‖ := by ring
            _ = _ := by rw [hεC]; ring
        have hzero : F xstar = 0 := by
          by_contra hnzero
          have hRpos : 0 < ‖F xstar‖ := norm_pos_iff.mpr hnzero
          let δ : ℝ := min ((1-ηmax)/2) (r / (4*C*(‖F (x 0)‖+1)))
          have hδ : 0 < δ := by dsimp [δ]; positivity
          have hδη : δ ≤ 1-ηmax := by
            have := min_le_left ((1-ηmax)/2) (r / (4*C*(‖F (x 0)‖+1)))
            dsimp [δ]; linarith
          have hδr : C * δ * ‖F (x 0)‖ < r / 2 := by
            have hle := min_le_right ((1-ηmax)/2) (r / (4*C*(‖F (x 0)‖+1)))
            change δ ≤ r / (4*C*(‖F (x 0)‖+1)) at hle
            have hd : 0 < 4*C*(‖F (x 0)‖+1) := by positivity
            have hm := (le_div_iff₀ hd).mp hle
            nlinarith [mul_pos hC hδ]
          have hacc (k : ℕ) (hk : dist (x k) xstar < r/2) (η : ℝ)
              (hη : η ∈ Set.Icc (ηbar k) 1) (hηlo : 1-δ ≤ η) :
              SuffDecrease F t (x k) (σ k η) η := by
            have hk' : dist (x k) xstar < r := by linarith
            apply hsuff k hk' η hη
            have hs := hcb k hk' η hη
            have hstep : ‖σ k η‖ < r / 2 := by
              calc
                _ ≤ C * (1-η) * ‖F (x k)‖ := hs
                _ ≤ C * δ * ‖F (x k)‖ := by gcongr; linarith
                _ ≤ C * δ * ‖F (x 0)‖ := mul_le_mul_of_nonneg_left (hmono (Nat.zero_le k)) (by positivity)
                _ < _ := hδr
            have hh := dist_triangle (x k + σ k η) (x k) xstar
            rw [show dist (x k + σ k η) (x k) = ‖σ k η‖ by simp [dist_eq_norm]] at hh
            linarith
          have hqgap (k : ℕ) (hk : dist (x k) xstar < r/2) : θmin * δ ≤ 1-q k := by
            by_cases hm : m k = 0
            · have hqeq : q k = ηbar k := by simp [q, hm, trialLevel]
              rw [hqeq]
              have hb := (hrun.ηbar_mem k).2
              have hh : θmin * δ ≤ δ := by nlinarith
              linarith
            · have hmpos : 0 < m k := Nat.pos_of_ne_zero hm
              have hj : m k - 1 < m k := by omega
              have hprev : trialLevel (ηbar k) (θ k) (m k - 1) < 1-δ := by
                by_contra hh
                apply hrun.rejected k (m k - 1) hj
                exact hacc k hk _ ⟨(hlevels k _ (by omega)).1, (hlevels k _ (by omega)).2.2.le⟩ (le_of_not_gt hh)
              have hth := (hrun.θ_mem k (m k - 1) hj).1
              have heq : m k - 1 + 1 = m k := by omega
              have hqeq : q k = 1 - θ k (m k - 1) * (1-trialLevel (ηbar k) (θ k) (m k - 1)) := by
                change trialLevel (ηbar k) (θ k) (m k) = _
                conv_lhs => rw [← heq, trialLevel]
              rw [hqeq]
              have hprod := mul_le_mul hth (by linarith : δ ≤ 1-trialLevel (ηbar k) (θ k) (m k - 1)) hδ.le (by linarith : 0 ≤ θ k (m k - 1))
              linarith
          let d : ℝ := t * (θmin * δ) * ‖F xstar‖
          have hd : 0 < d := mul_pos (mul_pos hrun.t_mem.1 (mul_pos hθmin hδ)) hRpos
          have hdiff : Tendsto (fun k => ‖F (x k)‖ - ‖F (x (k+1))‖) atTop (𝓝 0) := by
            have hh := hRlim.sub (hRlim.comp (tendsto_add_atTop_nat 1))
            simpa using hh
          have hevent : ∀ᶠ k in atTop, ‖F (x k)‖ - ‖F (x (k+1))‖ < d := hdiff.eventually (gt_mem_nhds hd)
          have hfreq : ∃ᶠ k in atTop, dist (x k) xstar < r/2 := hcluster.frequently (Metric.ball_mem_nhds _ (by positivity))
          obtain ⟨k, hk, hdif⟩ := (hfreq.and_eventually hevent).exists
          have hgap := hqgap k hk
          have hprod : d ≤ t * (1-q k) * ‖F (x k)‖ := by
            dsimp [d]
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hgap hrun.t_mem.1.le
            · exact hRlower k
            · exact norm_nonneg _
            · exact mul_nonneg hrun.t_mem.1.le (sub_nonneg.mpr (hq k).2.le)
          have hh := hdecr k
          nlinarith
        have hR0 : Tendsto (fun k => ‖F (x k)‖) atTop (𝓝 0) := by simpa [hzero] using hRlim
        have hdistbound (k : ℕ) (hk : dist (x k) xstar < r) : dist (x k) xstar ≤ 2*B*‖F (x k)‖ := by
          have hh := hinj (x k) xstar hk (by simpa using hr)
          simpa [dist_eq_norm, hzero] using hh
        have hstepbound (k : ℕ) (hk : dist (x k) xstar < r) : ‖σ k (q k)‖ ≤ C * ‖F (x k)‖ := by
          have hh := hcb k hk (q k) ⟨hqbar k, (hq k).2.le⟩
          have hη : C * (1-q k) ≤ C := by nlinarith [(hq k).1]
          exact hh.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
        have hx : Tendsto x atTop (𝓝 xstar) := by
          let a : ℝ := r / (2*B+C+1)
          have ha : 0 < a := by dsimp [a]; positivity
          have hevent : ∀ᶠ k in atTop, ‖F (x k)‖ < a := hR0.eventually (gt_mem_nhds ha)
          obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
          have hfreq : ∃ᶠ k in atTop, dist (x k) xstar < r := hcluster.frequently (Metric.ball_mem_nhds _ hr)
          obtain ⟨n, hnN, hnx⟩ := frequently_atTop.mp hfreq N
          have hstay : ∀ k, n ≤ k → dist (x k) xstar < r := by
            refine Nat.le_induction (P := fun k _ => dist (x k) xstar < r) hnx ?_
            intro k hnk ih
            have hres := hN k (hnN.trans hnk)
            have hsmall : (2*B+C)*‖F (x k)‖ < r := by
              have hh := (lt_div_iff₀ (by positivity : 0 < 2*B+C+1)).mp hres
              nlinarith [norm_nonneg (F (x k))]
            rw [hrun.step k]
            calc
              dist (x k + σ k (q k)) xstar ≤ ‖σ k (q k)‖ + dist (x k) xstar := by
                simpa [dist_eq_norm] using dist_triangle (x k + σ k (q k)) (x k) xstar
              _ ≤ C * ‖F (x k)‖ + 2*B*‖F (x k)‖ := add_le_add (hstepbound k ih) (hdistbound k ih)
              _ < r := by nlinarith
          apply Metric.tendsto_atTop.mpr
          intro e he
          have hevent' : ∀ᶠ k in atTop, ‖F (x k)‖ < e / (2*B) := hR0.eventually (gt_mem_nhds (by positivity))
          obtain ⟨M, hM⟩ := eventually_atTop.mp hevent'
          refine ⟨max n M, ?_⟩
          intro k hk
          have hkn : n ≤ k := (le_max_left n M).trans hk
          have hkm : M ≤ k := (le_max_right n M).trans hk
          have hh := hM k hkm
          have hd := hdistbound k (hstay k hkn)
          have hh' := (lt_div_iff₀ (by positivity : 0 < 2*B)).mp hh
          nlinarith
        refine ⟨hzero, hx, ?_⟩
        have heventx : ∀ᶠ k in atTop, dist (x k) xstar < r/2 := hx.eventually (Metric.ball_mem_nhds _ (by positivity))
        have heventR : ∀ᶠ k in atTop, ‖F (x k)‖ < r/(2*C) := hR0.eventually (gt_mem_nhds (by positivity))
        filter_upwards [heventx, heventR] with k hk hRk
        have hk' : dist (x k) xstar < r := by linarith
        have hη : ηbar k ∈ Set.Icc (ηbar k) 1 := ⟨le_rfl, (hrun.ηbar_mem k).2.trans hηmax.le⟩
        have hs := hcb k hk' (ηbar k) hη
        have hs' : ‖σ k (ηbar k)‖ < r/2 := by
          have hh : C * (1-ηbar k) ≤ C := by nlinarith [(hrun.ηbar_mem k).1]
          have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg (F (x k)))
          have hm := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hRk
          nlinarith
        have hy : dist (x k + σ k (ηbar k)) xstar < r := by
          have hh := dist_triangle (x k + σ k (ηbar k)) (x k) xstar
          rw [show dist (x k + σ k (ηbar k)) (x k) = ‖σ k (ηbar k)‖ by simp [dist_eq_norm]] at hh
          linarith
        have haccept := hsuff k hk' (ηbar k) hη hy
        have hm : m k = 0 := by
          by_contra hm
          have hh := hrun.rejected k 0 (Nat.pos_of_ne_zero hm)
          exact hh (by simpa [trialLevel] using haccept)
        simp [hm, trialLevel]
