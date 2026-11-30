-- Prove2me | solution 1 for GenEmpLik.Coverage.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:10.210355+00:00
-- url     : https://prove2.me/submissions/f2ae5635-2e9f-4f09-8578-5171590673fb

import Mathlib
import Definitions.hex_ac.hex_70.Def_GenEmpLik_Coverage_AssumptionA
import Definitions.hex_26.hex_62.Def_GenEmpLik_Coverage_AssumptionB
import Definitions.hex_86.hex_be.Def_GenEmpLik_Coverage_Supplement_uniformRemainder

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open GenEmpLik
open GenEmpLik.Coverage
open GenEmpLik.Coverage.Supplement

/-- Theorem 2, p. 7: the full compact Lipschitz class, with signed losses
and no positive-variance restriction. The remainder is the actual difference in (10).
The existential exceedance event is equivalent to the uniform sup-norm limit. -/
theorem solution
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → Ξ) (d : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (M : Ξ → ℝ)
    (f : ℝ → EReal) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hA : GenEmpLik.Coverage.AssumptionA f)
    (hB : GenEmpLik.Coverage.AssumptionB X ℓ M)
    (hℓmeas : ∀ x ∈ X, Measurable (ℓ x))
    (hM2 : Integrable (fun z => M z ^ 2) (μ.map (ξ 0)))
    (hℓ2 : ∃ x0 ∈ X, Integrable (fun z => ℓ x0 z ^ 2) (μ.map (ξ 0)))
    (hξmeas : ∀ i, Measurable (ξ i))
    (hξindep : iIndepFun ξ μ)
    (hξident : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => μ {ω | ∃ x ∈ X,
      δ < Real.sqrt (n : ℝ) *
        |uniformRemainder f ρ (fun i : Fin n => ℓ x (ξ i ω))|}) atTop (𝓝 0) := by
          classical
          obtain ⟨⟨hbot, htop, hone, hconv⟩, -, a, b, ha0, ha1, hb1, hg, hg1, hg2⟩ := hA
          obtain ⟨hXc, hMm, hM0, hLip⟩ := hB
          -- Taylor
          have taylor : ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ t : ℝ, |t| ≤ ε →
              |(f (1 + t)).toReal - t ^ 2| ≤ c * t ^ 2 := by
            intro c hc
            set g : ℝ → ℝ := fun t => (f t).toReal with hgdef
            have h2 : deriv (deriv g) 1 = 2 := by
              have := hg2
              rw [iteratedDeriv_succ, iteratedDeriv_one] at this
              exact this
            have hd2 : HasDerivAt (deriv g) 2 1 := by
              rw [← h2]
              apply DifferentiableAt.hasDerivAt
              apply differentiableAt_of_deriv_ne_zero
              rw [h2]; norm_num
            have hlo := hd2.isLittleO
            have hev := hlo.def hc
            have hev2 : ∀ᶠ s in 𝓝 (1:ℝ), s ∈ Set.Ioo a b := Ioo_mem_nhds ha1 hb1
            obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and hev2)
            refine ⟨min (r/2) (1/2), by positivity, ?_, ?_⟩
            · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
            intro t ht
            have htr : |t| < r := by
              have := le_trans ht (min_le_left _ _); linarith
            have hdiff : ∀ s ∈ Set.uIcc (1:ℝ) (1+t), HasDerivWithinAt (fun s => g s - (s-1)^2)
                (deriv g s - 2 * (s-1)) (Set.uIcc (1:ℝ) (1+t)) s := by
              intro s hs
              have hs1 : |s - 1| ≤ |t| := by
                have := Set.abs_sub_left_of_mem_uIcc hs
                simpa using this
              have hsm := (hball (y := s) (by rw [Real.dist_eq]; linarith)).2
              have hdg : DifferentiableAt ℝ g s :=
                (hg.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hsm.1 hsm.2)
              have h3 : HasDerivAt (fun s : ℝ => (s-1)^2) (2*(s-1)) s := by
                have := ((hasDerivAt_id' s).sub_const 1).fun_pow 2
                simpa using this
              exact (hdg.hasDerivAt.sub h3).hasDerivWithinAt
            have hbd : ∀ s ∈ Set.uIcc (1:ℝ) (1+t), ‖deriv g s - 2 * (s-1)‖ ≤ c * |t| := by
              intro s hs
              have hs1 : |s - 1| ≤ |t| := by
                have := Set.abs_sub_left_of_mem_uIcc hs
                simpa using this
              have := (hball (y := s) (by rw [Real.dist_eq]; linarith)).1
              have hg1' : deriv g 1 = 0 := hg1
              rw [hg1'] at this
              simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs] at this ⊢
              rw [mul_comm 2 (s-1)]
              exact this.trans (mul_le_mul_of_nonneg_left hs1 hc.le)
            have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_uIcc _ _)
              (Set.left_mem_uIcc) (Set.right_mem_uIcc)
            have hg0 : g 1 = 0 := by simp [hgdef, hone]
            simp only [hg0, Real.norm_eq_abs, add_sub_cancel_left, sub_self] at this
            have h5 : c * |t| * |t| = c * t^2 := by rw [mul_assoc, abs_mul_abs_self]; ring
            rw [h5] at this
            simpa using this
          have hcoe : ∀ t : ℝ, 0 < t → f t = ((f t).toReal : EReal) := fun t ht =>
            (EReal.coe_toReal (htop t ht) (hbot t)).symm
          have bounds : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
              (∀ t : ℝ, |t| ≤ ε → f (1 + t) ≤ (((1 + θ)^2 * t ^ 2 : ℝ) : EReal)) ∧
              (∀ t : ℝ, |t| ≤ ε → ((t ^ 2 / (1 + θ)^2 : ℝ) : EReal) ≤ f (1 + t)) ∧
              (∀ t : ℝ, -1 ≤ t → ε < |t| → ((ε * |t| / (1 + θ)^2 : ℝ) : EReal) ≤ f (1 + t)) := by
            intro θ hθ hθ1
            obtain ⟨ε, hε, hε1, hT⟩ := taylor (θ/2) (by positivity)
            have hlow : ∀ t : ℝ, |t| ≤ ε → t ^ 2 / (1 + θ)^2 ≤ (f (1 + t)).toReal := by
              intro t ht
              have h1 := (abs_le.mp (hT t ht)).1
              have h2 : t^2 * (1 - θ/2) ≤ (f (1+t)).toReal := by linarith
              refine le_trans ?_ h2
              rw [div_le_iff₀ (by positivity)]
              have : 1 ≤ (1 - θ/2) * (1+θ)^2 := by
                have h3 : 0 ≤ θ * (3 - θ * θ) := mul_nonneg hθ.le (by
                  have := mul_le_mul hθ1 hθ1 hθ.le zero_le_one
                  linarith only [this])
                linarith only [h3]
              calc t^2 = t^2 * 1 := (mul_one _).symm
                _ ≤ t^2 * ((1 - θ/2) * (1+θ)^2) := mul_le_mul_of_nonneg_left this (sq_nonneg t)
                _ = _ := by ring
            refine ⟨ε, hε, hε1, ?_, ?_, ?_⟩
            · intro t ht
              have h0 : 0 < 1 + t := by have := (abs_le.mp ht).1; linarith
              rw [hcoe _ h0, EReal.coe_le_coe_iff]
              have h1 := (abs_le.mp (hT t ht)).2
              have h2 : 0 ≤ t^2 * (θ * (3/2 + θ)) := by positivity
              linarith only [h1, h2]
            · intro t ht
              have h0 : 0 < 1 + t := by have := (abs_le.mp ht).1; linarith
              rw [hcoe _ h0, EReal.coe_le_coe_iff]
              exact hlow t ht
            · intro t ht1 ht
              by_cases hft : f (1+t) = ⊤
              · rw [hft]; exact le_top
              have htp : 0 < |t| := hε.trans ht
              set q := ε / |t| with hq
              have hq0 : 0 < q := by positivity
              have hq1 : q ≤ 1 := by rw [hq, div_le_one htp]; exact ht.le
              have hc := hconv (1+t) 1 q (by linarith) zero_le_one hq0.le hq1
              have hfc : f (1+t) = ((f (1+t)).toReal : EReal) := (EReal.coe_toReal hft (hbot _)).symm
              have harg : q * (1+t) + (1-q) * 1 = 1 + q * t := by ring
              have hqt : |q * t| = ε := by
                rw [abs_mul, abs_of_pos hq0, hq]; field_simp
              rw [harg, hone, mul_zero, add_zero] at hc
              have h0 : 0 < 1 + q * t := by
                have := (abs_le.mp hqt.le).1; linarith
              rw [hcoe _ h0, hfc, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hc
              have hl := hlow (q*t) hqt.le
              rw [hfc, EReal.coe_le_coe_iff]
              have h6 : (q*t)^2 = ε^2 := by rw [← sq_abs, hqt]
              rw [h6] at hl
              have h7 := hl.trans hc
              have h8 : ε * |t| / (1+θ)^2 = (ε^2/(1+θ)^2) * (|t|/ε) := by field_simp
              rw [h8]
              calc _ ≤ (q * (f (1+t)).toReal) * (|t|/ε) := by
                    apply mul_le_mul_of_nonneg_right h7; positivity
                _ = _ := by rw [hq]; field_simp
          -- deterministic core
          have core : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (z : Fin n → ℝ) (η : ℝ),
              0 < n → 0 ≤ η →
              (∀ i, |z i - VarianceRegularization.Expansion.empMean z| ≤ η * Real.sqrt n) →
              Real.sqrt n * |uniformRemainder f ρ z| ≤
                θ * Real.sqrt ρ * Real.sqrt (VarianceRegularization.Expansion.empVar z) + 4 * ρ * η / ε := by
            intro θ hθ hθ1
            obtain ⟨ε, hε, hε1, hup, hlo1, hlo2⟩ := bounds θ hθ hθ1
            refine ⟨ε, hε, ?_⟩
            intro n z η hn hη hz
            have hnR : (0:ℝ) < n := by exact_mod_cast hn
            set m := VarianceRegularization.Expansion.empMean z with hm
            set v := VarianceRegularization.Expansion.empVar z with hv
            set w : Fin n → ℝ := fun i => z i - m with hw
            have hsumz : ∑ i, z i = n * m := by
              rw [hm, VarianceRegularization.Expansion.empMean]; field_simp
            have hsumw : ∑ i, w i = 0 := by
              simp only [hw, Finset.sum_sub_distrib, hsumz]; simp
            have hsumw2 : ∑ i, (w i)^2 = n * v := by
              have h1 : ∑ i, (z i)^2 = n * (v + m^2) := by
                rw [hv, VarianceRegularization.Expansion.empVar, ← hm]; field_simp; ring
              have h2 : ∀ i, (w i)^2 = (z i)^2 - 2 * m * z i + m^2 := by intro i; simp only [hw]; ring
              simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumz, h1]
              simp; ring
            have hv0 : 0 ≤ v := by
              have : 0 ≤ (n:ℝ) * v := by rw [← hsumw2]; positivity
              exact nonneg_of_mul_nonneg_right this hnR
            set s := Real.sqrt v with hs
            have hs0 : 0 ≤ s := Real.sqrt_nonneg _
            have hs2 : s^2 = v := Real.sq_sqrt hv0
            set N := Real.sqrt n with hN
            have hN0 : 0 < N := Real.sqrt_pos.mpr hnR
            have hN2 : N^2 = n := Real.sq_sqrt hnR.le
            set r := Real.sqrt ρ with hr
            have hr0 : 0 ≤ r := Real.sqrt_nonneg _
            have hr2 : r^2 = ρ := Real.sq_sqrt hρ
            -- membership
            have hmem : ∀ p : Fin n → ℝ, p ∈ PhiDivRobust.Counterpart.probUncertaintySet f
                (fun _ => (1 : ℝ) / n) (ρ / n) ↔ 0 ≤ p ∧ ∑ i, p i = 1 ∧
                ∑ i, (((1:ℝ)/n : ℝ) : EReal) * f (1 + (n * p i - 1)) ≤ ((ρ / n : ℝ) : EReal) := by
              intro p
              simp only [PhiDivRobust.Counterpart.probUncertaintySet, PhiDivRobust.Counterpart.phiDiv,
                Set.mem_ofPred_eq]
              have : ∀ i, p i / ((1:ℝ)/n) = 1 + (n * p i - 1) := by intro i; field_simp; ring
              simp only [this]
            have hdiff : ∀ p : Fin n → ℝ, ∑ i, p i = 1 →
                n * (∑ i, p i * z i - m) = ∑ i, (n * p i - 1) * w i := by
              intro p hp
              have h1 : ∀ i, (n * p i - 1) * w i = n * (p i * z i) - n * m * p i - w i := by
                intro i; simp only [hw]; ring
              simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hsumw]
              ring
            -- upper bound for each p
            have hub : ∀ p ∈ PhiDivRobust.Counterpart.probUncertaintySet f
                (fun _ => (1 : ℝ) / n) (ρ / n),
                N * (∑ i, p i * z i - m) ≤ (1 + θ) * r * s + 4 * ρ * η / ε := by
              intro p hp
              obtain ⟨hp0, hp1, hpf⟩ := (hmem p).mp hp
              set t : Fin n → ℝ := fun i => n * p i - 1 with ht
              have ht1 : ∀ i, -1 ≤ t i := by
                intro i
                have : 0 ≤ p i := hp0 i
                have h3 := mul_nonneg hnR.le this
                simp only [ht]; linarith only [h3]
              set φ : ℝ → ℝ := fun x => if |x| ≤ ε then x^2/(1+θ)^2 else ε*|x|/(1+θ)^2 with hφ
              have hφle : ∀ i, ((φ (t i) : ℝ) : EReal) ≤ f (1 + t i) := by
                intro i
                simp only [hφ]
                split_ifs with h
                · exact hlo1 _ h
                · exact hlo2 _ (ht1 i) (not_le.mp h)
              have hsumφ : ∑ i, φ (t i) ≤ ρ := by
                have h1 : ((∑ i, (1/n:ℝ) * φ (t i) : ℝ) : EReal) ≤ ((ρ / n : ℝ) : EReal) := by
                  refine le_trans ?_ hpf
                  rw [show ((∑ i, (1/n:ℝ) * φ (t i) : ℝ) : EReal) =
                    ∑ i, (((1/n:ℝ) * φ (t i) : ℝ) : EReal) from by
                      exact map_sum (⟨⟨(fun x : ℝ => (x : EReal)), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _]
                  apply Finset.sum_le_sum
                  intro i _
                  rw [EReal.coe_mul]
                  apply mul_le_mul_of_nonneg_left (hφle i)
                  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
                rw [EReal.coe_le_coe_iff, ← Finset.mul_sum] at h1
                have : (1/n:ℝ) * ∑ i, φ (t i) = (∑ i, φ (t i)) / n := by ring
                rw [this] at h1
                exact (div_le_div_iff_of_pos_right hnR).mp h1
              set S := Finset.univ.filter (fun i => |t i| ≤ ε) with hS
              set T := Finset.univ.filter (fun i => ¬ |t i| ≤ ε) with hTd
              have hsplit : ∀ F : Fin n → ℝ, ∑ i, F i = ∑ i ∈ S, F i + ∑ i ∈ T, F i := by
                intro F; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              have hSφ : ∑ i ∈ S, φ (t i) = (∑ i ∈ S, (t i)^2) / (1+θ)^2 := by
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl
                intro i hi
                have : |t i| ≤ ε := (Finset.mem_filter.mp hi).2
                simp only [hφ, if_pos this]
              have hTφ : ∑ i ∈ T, φ (t i) = ε * (∑ i ∈ T, |t i|) / (1+θ)^2 := by
                rw [Finset.mul_sum, Finset.sum_div]
                apply Finset.sum_congr rfl
                intro i hi
                have : ¬ |t i| ≤ ε := (Finset.mem_filter.mp hi).2
                simp only [hφ, if_neg this]
              have hSn : 0 ≤ ∑ i ∈ S, (t i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
              have hTn : 0 ≤ ∑ i ∈ T, |t i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
              have hθ2 : 0 < (1+θ)^2 := by positivity
              rw [hsplit, hSφ, hTφ, ← add_div, div_le_iff₀ hθ2] at hsumφ
              have hSle : ∑ i ∈ S, (t i)^2 ≤ ((1+θ) * r)^2 := by
                have : ((1+θ) * r)^2 = ρ * (1+θ)^2 := by rw [mul_pow, hr2]; ring
                rw [this]; linarith only [hsumφ, mul_nonneg hε.le hTn]
              have hTle : ∑ i ∈ T, |t i| ≤ 4 * ρ / ε := by
                rw [le_div_iff₀ hε]
                have : ρ * (1+θ)^2 ≤ ρ * 4 := by
                  apply mul_le_mul_of_nonneg_left _ hρ
                  calc (1+θ)^2 ≤ 2^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hθ1]) 2
                    _ = 4 := by norm_num
                linarith only [this, hsumφ, hSn]
              have hCS : ∑ i ∈ S, t i * w i ≤ ((1+θ)*r) * (N * s) := by
                have h1 := Real.sum_mul_le_sqrt_mul_sqrt S t w
                refine h1.trans ?_
                apply mul_le_mul _ _ (Real.sqrt_nonneg _) (by positivity)
                · exact Real.sqrt_le_iff.mpr ⟨by positivity, hSle⟩
                · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
                  rw [mul_pow, hN2, hs2, ← hsumw2]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
              have hTw : ∑ i ∈ T, t i * w i ≤ 4 * ρ / ε * (η * N) := by
                calc ∑ i ∈ T, t i * w i ≤ ∑ i ∈ T, |t i| * (η * N) := by
                      apply Finset.sum_le_sum
                      intro i _
                      calc t i * w i ≤ |t i * w i| := le_abs_self _
                        _ = |t i| * |w i| := abs_mul _ _
                        _ ≤ _ := mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
                  _ = (∑ i ∈ T, |t i|) * (η * N) := by rw [Finset.sum_mul]
                  _ ≤ _ := mul_le_mul_of_nonneg_right hTle (by positivity)
              have hd := hdiff p hp1
              have h9 : N * (N * (∑ i, p i * z i - m)) ≤ N * ((1 + θ) * r * s + 4 * ρ * η / ε) := by
                have : N * (N * (∑ i, p i * z i - m)) = n * (∑ i, p i * z i - m) := by
                  rw [← hN2]; ring
                rw [this, hd]
                have h10 := hsplit (fun i => t i * w i)
                have h11 : ∑ i, (n * p i - 1) * w i = ∑ i, t i * w i := rfl
                rw [h11, h10]
                have h12 : N * ((1 + θ) * r * s + 4 * ρ * η / ε) =
                  ((1+θ)*r) * (N * s) + 4 * ρ / ε * (η * N) := by ring
                rw [h12]; exact add_le_add hCS hTw
              exact le_of_mul_le_mul_left h9 hN0
            -- the uniform weights
            have hfeas : ∀ t : Fin n → ℝ, ∑ i, t i = 0 → (∀ i, |t i| ≤ ε) →
                (1+θ)^2 * ∑ i, (t i)^2 ≤ ρ →
                (fun i => (1 + t i)/n) ∈ PhiDivRobust.Counterpart.probUncertaintySet f
                (fun _ => (1 : ℝ) / n) (ρ / n) := by
              intro t ht0 htε htρ
              rw [hmem]
              refine ⟨?_, ?_, ?_⟩
              · intro i
                have := (abs_le.mp (htε i)).1
                show (0:ℝ) ≤ (1 + t i)/n
                apply div_nonneg _ hnR.le; linarith
              · rw [← Finset.sum_div, Finset.sum_add_distrib, ht0]
                simp [hnR.ne']
              · have harg : ∀ i, (1 + (n * ((1 + t i)/n) - 1) : ℝ) = 1 + t i := by
                  intro i; field_simp; ring
                simp only [harg]
                have h1 : ((∑ i, (1/n:ℝ) * ((1+θ)^2 * (t i)^2) : ℝ) : EReal) ≤ ((ρ / n : ℝ) : EReal) := by
                  rw [EReal.coe_le_coe_iff, ← Finset.mul_sum, ← Finset.mul_sum]
                  rw [one_div, inv_mul_eq_div]
                  exact (div_le_div_iff_of_pos_right hnR).mpr htρ
                refine le_trans ?_ h1
                rw [show ((∑ i, (1/n:ℝ) * ((1+θ)^2 * (t i)^2) : ℝ) : EReal) =
                    ∑ i, (((1/n:ℝ) * ((1+θ)^2 * (t i)^2) : ℝ) : EReal) from by
                      exact map_sum (⟨⟨(fun x : ℝ => (x : EReal)), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _]
                apply Finset.sum_le_sum
                intro i _
                rw [EReal.coe_mul]
                apply mul_le_mul_of_nonneg_left (hup _ (htε i))
                rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
            set R := GenEmpLik.Expansion.robustMean f ρ z with hR
            have hbdd : BddAbove ((fun p : Fin n → ℝ => ∑ i, p i * z i) ''
                PhiDivRobust.Counterpart.probUncertaintySet f (fun _ => (1 : ℝ) / n) (ρ / n)) := by
              refine ⟨m + ((1 + θ) * r * s + 4 * ρ * η / ε)/N, ?_⟩
              rintro _ ⟨p, hp, rfl⟩
              have := hub p hp
              rw [mul_comm, ← le_div_iff₀ hN0] at this
              show ∑ i, p i * z i ≤ _
              linarith
            have hRge : ∀ t : Fin n → ℝ, ∑ i, t i = 0 → (∀ i, |t i| ≤ ε) →
                (1+θ)^2 * ∑ i, (t i)^2 ≤ ρ → ∑ i, t i * w i ≤ n * (R - m) := by
              intro t h1 h2 h3
              have hf := hfeas t h1 h2 h3
              have h4 : ∑ i, ((1 + t i)/n) * z i ≤ R := le_csSup hbdd ⟨_, hf, rfl⟩
              have h5 := hdiff _ hf.2.1
              have h6 : ∀ i, (n * ((1 + t i)/n) - 1 : ℝ) = t i := by intro i; field_simp; ring
              simp only [h6] at h5
              rw [← h5]
              exact mul_le_mul_of_nonneg_left (by linarith) hnR.le
            have hRm : 0 ≤ N * (R - m) := by
              have := hRge (fun _ => 0) (by simp) (by simp [hε.le]) (by simpa using hρ)
              simp only [zero_mul, Finset.sum_const_zero] at this
              exact mul_nonneg hN0.le (nonneg_of_mul_nonneg_right this hnR)
            have hupper : N * (R - m) ≤ (1 + θ) * r * s + 4 * ρ * η / ε := by
              have : R ≤ m + ((1 + θ) * r * s + 4 * ρ * η / ε)/N := by
                apply csSup_le
                · exact ⟨_, _, hfeas (fun _ => 0) (by simp) (by simp [hε.le]) (by simpa using hρ), rfl⟩
                rintro _ ⟨p, hp, rfl⟩
                have := hub p hp
                rw [mul_comm, ← le_div_iff₀ hN0] at this
                show ∑ i, p i * z i ≤ _
                linarith
              rw [mul_comm, ← le_div_iff₀ hN0]; linarith
            have hlower : (1 - θ) * r * s - 4 * ρ * η / ε ≤ N * (R - m) := by
              by_cases hcase : s ≤ r * η / ε
              · refine le_trans ?_ hRm
                have h1 : r * s ≤ ρ * η / ε := by
                  calc r * s ≤ r * (r * η / ε) := mul_le_mul_of_nonneg_left hcase hr0
                    _ = ρ * η / ε := by rw [← hr2]; ring
                have h2 : 0 ≤ ρ * η / ε := by positivity
                have h3 : 4 * ρ * η / ε = 4 * (ρ * η / ε) := by ring
                have h4 : 0 ≤ θ * (r * s) := by positivity
                rw [h3]; linarith only [h1, h2, h4]
              · rw [not_le] at hcase
                have hsp : 0 < s := lt_of_le_of_lt (by positivity) hcase
                set lam := r / ((1+θ) * N * s) with hlam
                have hlam0 : 0 ≤ lam := by positivity
                have := hRge (fun i => lam * w i) (by rw [← Finset.mul_sum, hsumw, mul_zero]) ?_ ?_
                · have h1 : ∑ i, lam * w i * w i = N * (r * s / (1+θ)) := by
                    have : ∀ i, lam * w i * w i = lam * (w i)^2 := by intro i; ring
                    simp only [this]
                    rw [← Finset.mul_sum, hsumw2, ← hN2, ← hs2, hlam]; field_simp
                  rw [h1, ← hN2] at this
                  have h2 : N * (r * s / (1+θ)) ≤ N * (N * (R - m)) := by
                    refine this.trans (le_of_eq (by ring))
                  have h3 := le_of_mul_le_mul_left h2 hN0
                  refine le_trans ?_ h3
                  rw [le_div_iff₀ (by positivity)]
                  have h4 : 0 ≤ 4 * ρ * η / ε := by positivity
                  have h5 : 0 ≤ r * s := by positivity
                  linarith only [h4, mul_nonneg h4 hθ.le, mul_nonneg h5 (mul_nonneg hθ.le hθ.le)]
                · intro i
                  rw [abs_mul, abs_of_nonneg hlam0]
                  calc lam * |w i| ≤ lam * (η * N) := mul_le_mul_of_nonneg_left (hz i) hlam0
                    _ = (r * η) / ((1+θ) * s) := by rw [hlam]; field_simp
                    _ ≤ ε := by
                      rw [div_le_iff₀ (by positivity)]
                      rw [div_lt_iff₀ hε] at hcase
                      linarith only [hcase, mul_pos (mul_pos hε hsp) hθ]
                · have : ∀ i, (lam * w i)^2 = lam^2 * (w i)^2 := by intro i; ring
                  simp only [this]
                  rw [← Finset.mul_sum, hsumw2, ← hN2, ← hs2, hlam, ← hr2]
                  apply le_of_eq; field_simp
            have hsq : N * Real.sqrt (ρ / n * v) = r * s := by
              rw [hN, hr, hs, ← Real.sqrt_mul hnR.le, ← Real.sqrt_mul hρ]
              congr 1; field_simp
            have hfin : N * |uniformRemainder f ρ z| = |N * (R - m) - r * s| := by
              rw [← hsq, uniformRemainder, ← hR, ← hm, ← hv, ← mul_sub, abs_mul, abs_of_pos hN0]
            rw [hfin, abs_le]
            constructor
            · linarith only [hlower]
            · linarith only [hupper]
          -- envelope
          obtain ⟨x0, hx0, hx0int⟩ := hℓ2
          obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ X, ‖x - x0‖ ≤ D := by
            obtain ⟨D, hD⟩ := hXc.isBounded.subset_closedBall x0
            refine ⟨max D 0, le_max_right _ _, fun x hx => ?_⟩
            have := hD hx
            rw [Metric.mem_closedBall, dist_eq_norm] at this
            exact this.trans (le_max_left _ _)
          set E : Ξ → ℝ := fun z => |ℓ x0 z| + M z * D with hE
          have hE0 : ∀ z, 0 ≤ E z := fun z => add_nonneg (abs_nonneg _) (mul_nonneg (hM0 z) hD0)
          have hEm : Measurable E := ((hℓmeas x0 hx0).abs).add (hMm.mul_const D)
          have henv : ∀ x ∈ X, ∀ z, |ℓ x z| ≤ E z := by
            intro x hx z
            have h1 := hLip z x hx x0 hx0
            have h2 : M z * ‖x - x0‖ ≤ M z * D := mul_le_mul_of_nonneg_left (hD x hx) (hM0 z)
            have h3 : |ℓ x z| ≤ |ℓ x0 z| + |ℓ x z - ℓ x0 z| := by
              have := abs_add_le (ℓ x0 z) (ℓ x z - ℓ x0 z)
              simpa using this
            simp only [hE]; linarith
          set P := μ.map (ξ 0) with hP
          have hEint : Integrable (fun z => E z ^ 2) P := by
            have hdom : Integrable (fun z => 2 * (ℓ x0 z ^ 2) + 2 * D^2 * (M z ^ 2)) P :=
              (hx0int.const_mul 2).add (hM2.const_mul (2 * D^2))
            refine hdom.mono' (hEm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            simp only [hE]
            linarith only [sq_nonneg (|ℓ x0 z| - M z * D), sq_abs (ℓ x0 z)]
          -- ENNReal version
          set L : ENNReal := ∫⁻ z, ENNReal.ofReal (E z ^ 2) ∂P with hL
          have hLfin : L ≠ ⊤ := by
            have := hEint.lintegral_lt_top
            exact this.ne
          have hlaw : ∀ i, μ.map (ξ i) = P := fun i => (hξident i).map_eq
          have hlint : ∀ (i : ℕ), ∫⁻ ω, ENNReal.ofReal (E (ξ i ω) ^ 2) ∂μ = L := by
            intro i
            rw [hL, ← hlaw i, lintegral_map (by fun_prop) (hξmeas i)]
          -- tail of the second moment
          have htail : ∀ τ : ℝ, 0 < τ → Tendsto (fun n : ℕ => (n : ENNReal) *
              P {z | τ * Real.sqrt n < E z}) atTop (𝓝 0) := by
            intro τ hτ
            have hmset : ∀ n : ℕ, MeasurableSet {z | τ * Real.sqrt n < E z} := fun n =>
              measurableSet_lt measurable_const hEm
            have hdct : Tendsto (fun n : ℕ => ∫⁻ z, ({z | τ * Real.sqrt n < E z}).indicator
                (fun z => ENNReal.ofReal (E z ^ 2)) z ∂P) atTop (𝓝 (∫⁻ z, 0 ∂P)) := by
              apply tendsto_lintegral_of_dominated_convergence (fun z => ENNReal.ofReal (E z ^ 2))
              · intro n
                exact Measurable.indicator (by fun_prop) (hmset n)
              · intro n
                exact ae_of_all _ fun z => Set.indicator_le_self _ _ _
              · exact hLfin
              · refine ae_of_all _ fun z => ?_
                apply tendsto_const_nhds.congr'
                have hto : Tendsto (fun n : ℕ => τ * Real.sqrt n) atTop atTop :=
                  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hτ
                filter_upwards [hto.eventually_ge_atTop (E z)] with n hn
                rw [Set.indicator_of_notMem]
                simp only [Set.mem_ofPred_eq, not_lt]; exact hn
            rw [lintegral_zero] at hdct
            have hdct2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1/τ^2)) hdct
              (Or.inr ENNReal.ofReal_ne_top)
            rw [mul_zero] at hdct2
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdct2
              (fun n => bot_le) (fun n => ?_)
            show (n : ENNReal) * P {z | τ * Real.sqrt n < E z} ≤ _
            rw [lintegral_indicator (hmset n)]
            have h1 : ENNReal.ofReal (τ^2 * n) * P {z | τ * Real.sqrt n < E z} ≤
                ∫⁻ z in {z | τ * Real.sqrt n < E z}, ENNReal.ofReal (E z ^ 2) ∂P := by
              rw [← setLIntegral_const]
              apply setLIntegral_mono (by fun_prop)
              intro z hz
              apply ENNReal.ofReal_le_ofReal
              have h2 : 0 ≤ τ * Real.sqrt n := by positivity
              have h3 : (τ * Real.sqrt n)^2 = τ^2 * n := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              rw [← h3]
              exact pow_le_pow_left₀ h2 (le_of_lt hz) 2
            calc (n : ENNReal) * P {z | τ * Real.sqrt n < E z}
                = ENNReal.ofReal (1/τ^2) * (ENNReal.ofReal (τ^2 * n) * P {z | τ * Real.sqrt n < E z}) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                  have : 1/τ^2 * (τ^2 * n) = (n:ℝ) := by field_simp
                  rw [this, ENNReal.ofReal_natCast]
              _ ≤ _ := mul_le_mul_right h1 _
          intro δ hδ
          rw [ENNReal.tendsto_nhds_zero]
          intro κ hκ
          -- choose K
          obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ L / ENNReal.ofReal K ≤ κ / 2 := by
            by_cases hκt : κ = ⊤
            · refine ⟨1, one_pos, ?_⟩
              rw [hκt, ENNReal.top_div_of_ne_top (by norm_num)]; exact le_top
            have hk2 : κ / 2 ≠ 0 := (ENNReal.half_pos hκ.ne').ne'
            have hk3 : κ / 2 ≠ ⊤ := ENNReal.div_ne_top hκt (by norm_num)
            have hkr : 0 < (κ/2).toReal := ENNReal.toReal_pos hk2 hk3
            refine ⟨L.toReal / (κ/2).toReal + 1, by positivity, ?_⟩
            apply ENNReal.div_le_of_le_mul
            have hk4 : (κ/2).toReal * (L.toReal / (κ/2).toReal + 1) = L.toReal + (κ/2).toReal := by
              field_simp
            calc L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hLfin).symm
              _ ≤ ENNReal.ofReal ((κ/2).toReal * (L.toReal / (κ/2).toReal + 1)) :=
                  ENNReal.ofReal_le_ofReal (by linarith)
              _ = κ / 2 * ENNReal.ofReal (L.toReal / (κ/2).toReal + 1) := by
                  rw [ENNReal.ofReal_mul hkr.le, ENNReal.ofReal_toReal hk3]
          -- choose θ
          set c := Real.sqrt ρ * Real.sqrt K with hc
          have hc0 : 0 ≤ c := by positivity
          obtain ⟨θ, hθ, hθ1, hθc⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * c ≤ δ / 2 := by
            refine ⟨min 1 (δ / (2 * (c + 1))), by positivity, min_le_left _ _, ?_⟩
            calc min 1 (δ / (2 * (c + 1))) * c ≤ δ / (2 * (c + 1)) * c :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hc0
              _ ≤ δ / 2 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith only [hδ]
          obtain ⟨ε, hε, hcore⟩ := core θ hθ hθ1
          obtain ⟨τ, hτ, hτc⟩ : ∃ τ : ℝ, 0 < τ ∧ 4 * ρ * (2 * τ) / ε ≤ δ / 2 := by
            refine ⟨δ * ε / (16 * (ρ + 1)), by positivity, ?_⟩
            rw [div_le_iff₀ hε]
            have : 4 * ρ * (2 * (δ * ε / (16 * (ρ+1)))) = δ * ε / 2 * (ρ / (ρ+1)) := by
              field_simp; ring
            rw [this]
            have h1 : ρ / (ρ+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            have h2 : 0 ≤ δ * ε / 2 := by positivity
            have h3 := mul_le_of_le_one_right h2 h1
            linarith only [h3]
          have hk2 : 0 < κ / 2 := ENNReal.half_pos hκ.ne'
          have htl := (ENNReal.tendsto_nhds_zero.mp (htail τ hτ)) (κ/2) hk2
          filter_upwards [htl, eventually_gt_atTop 0] with n hn hnpos
          have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
          have hsub : {ω | ∃ x ∈ X, δ < Real.sqrt (n : ℝ) *
                |uniformRemainder f ρ (fun i : Fin n => ℓ x (ξ i ω))|} ⊆
              {ω | ENNReal.ofReal (n * K) ≤ ∑ i : Fin n, ENNReal.ofReal (E (ξ i ω) ^ 2)} ∪
              ⋃ i : Fin n, (ξ i) ⁻¹' {z | τ * Real.sqrt n < E z} := by
            rintro ω ⟨x, hx, hxd⟩
            by_contra hnot
            simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, not_or,
              not_exists, not_lt, not_le] at hnot
            obtain ⟨hV, hmax⟩ := hnot
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
              ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hV
            set z : Fin n → ℝ := fun i => ℓ x (ξ i ω) with hz
            have hzE : ∀ i, |z i| ≤ E (ξ i ω) := fun i => henv x hx _
            have hmean : |VarianceRegularization.Expansion.empMean z| ≤ τ * Real.sqrt n := by
              rw [VarianceRegularization.Expansion.empMean, abs_mul, abs_of_pos (inv_pos.mpr hnR),
                inv_mul_le_iff₀ hnR]
              calc |∑ i, z i| ≤ ∑ i, |z i| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i : Fin n, τ * Real.sqrt n :=
                    Finset.sum_le_sum fun i _ => (hzE i).trans (hmax i)
                _ = n * (τ * Real.sqrt n) := by simp
            have hdev : ∀ i, |z i - VarianceRegularization.Expansion.empMean z| ≤
                (2 * τ) * Real.sqrt n := by
              intro i
              have h1 := abs_sub (z i) (VarianceRegularization.Expansion.empMean z)
              have h2 := (hzE i).trans (hmax i)
              linarith
            have hvar : VarianceRegularization.Expansion.empVar z ≤ K := by
              rw [VarianceRegularization.Expansion.empVar]
              have h1 : (n:ℝ)⁻¹ * ∑ i, (z i)^2 ≤ K := by
                rw [inv_mul_le_iff₀ hnR]
                refine le_trans (Finset.sum_le_sum fun i _ => ?_) hV.le
                rw [← sq_abs (z i)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hzE i) 2
              linarith only [h1, sq_nonneg (VarianceRegularization.Expansion.empMean z)]
            have hfinal := hcore n z (2*τ) hnpos (by positivity) hdev
            have h1 : θ * Real.sqrt ρ * Real.sqrt (VarianceRegularization.Expansion.empVar z) ≤ θ * c := by
              rw [hc, mul_assoc]
              apply mul_le_mul_of_nonneg_left _ hθ.le
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar) (Real.sqrt_nonneg _)
            linarith
          refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
          have hA1 : μ {ω | ENNReal.ofReal (n * K) ≤ ∑ i : Fin n, ENNReal.ofReal (E (ξ i ω) ^ 2)} ≤ κ/2 := by
            have hme : ∀ i : Fin n, Measurable (fun ω => ENNReal.ofReal (E (ξ i ω) ^ 2)) := fun i =>
              ENNReal.measurable_ofReal.comp ((hEm.comp (hξmeas i)).pow_const 2)
            have hmk := mul_meas_ge_le_lintegral₀ (μ := μ)
              (f := fun ω => ∑ i : Fin n, ENNReal.ofReal (E (ξ i ω) ^ 2))
              (Finset.measurable_fun_sum _ (fun i _ => hme i)).aemeasurable (ENNReal.ofReal (n * K))
            rw [lintegral_finsetSum _ (fun i _ => hme i)] at hmk
            simp only [hlint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmk
            rw [ENNReal.ofReal_mul hnR.le, ENNReal.ofReal_natCast, mul_assoc] at hmk
            have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast hnpos.ne'
            have h2 := (ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)).mp hmk
            refine le_trans ?_ hK
            rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hK0)) (Or.inl ENNReal.ofReal_ne_top),
              mul_comm]
            rw [ENNReal.ofReal_mul hnR.le, ENNReal.ofReal_natCast]
            exact h2
          have hA2 : μ (⋃ i : Fin n, (ξ i) ⁻¹' {z | τ * Real.sqrt n < E z}) ≤ κ/2 := by
            refine le_trans (measure_iUnion_fintype_le _ _) ?_
            have : ∀ i : Fin n, μ ((ξ i) ⁻¹' {z | τ * Real.sqrt n < E z}) =
                P {z | τ * Real.sqrt n < E z} := by
              intro i
              rw [← hlaw i, Measure.map_apply (hξmeas i) (measurableSet_lt measurable_const hEm)]
            simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact hn
          exact (add_le_add hA1 hA2).trans (ENNReal.add_halves κ).le
