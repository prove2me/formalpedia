-- Prove2me | solution 1 for OTSensitivity.MaxFun.Supplement.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:08.463874+00:00
-- url     : https://prove2.me/submissions/83fc368e-cd7e-4058-8565-c4baeb683000

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_99.hex_d2.Def_OTSensitivity_MaxFun_Setting
import Definitions.hex_7c.hex_40.Def_OTSensitivity_MaxFun_Supplement_Entropic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open OTSensitivity
open OTSensitivity.MaxFun
open OTSensitivity.MaxFun.Supplement

/-- Lemma 10, p. 11: strict convexity (26) of `K_ε(ν, ·)` between Dirac masses at two distinct
points of `supp ν`, for every `ε ≥ 0`, when `𝒦(ν × ν) < ∞`. Disclosed correction: the
strict inequality holds exactly when the mixed-target cost is finite. If the right side is
finite this is the case treated by the proof (p. 36); if only the mixed-target cost is finite
the inequality is immediate. An infinite mixed-target cost makes both sides `+∞`. -/
theorem solution {𝒴 : Type*} [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴]
    [BorelSpace 𝒴] (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : OTSensitivity.MaxFun.IsCost k) (ε : ℝ≥0)
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] (hν : OTSensitivity.MaxFun.MK k ν < ⊤)
    (y₁ y₂ : 𝒴) (hy₁ : y₁ ∈ ν.support) (hy₂ : y₂ ∈ ν.support) (hne : y₁ ≠ y₂)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (entropicTransportCost k ε ν
        (ENNReal.ofReal (1 - t) • Measure.dirac y₁ + ENNReal.ofReal t • Measure.dirac y₂) <
      ENNReal.ofReal (1 - t) * entropicTransportCost k ε ν (Measure.dirac y₁) +
        ENNReal.ofReal t * entropicTransportCost k ε ν (Measure.dirac y₂)) ↔
      entropicTransportCost k ε ν
        (ENNReal.ofReal (1 - t) • Measure.dirac y₁ + ENNReal.ofReal t • Measure.dirac y₂) < ⊤ := by
          classical
          refine ⟨fun h => lt_of_lt_of_le h le_top, fun hfin => ?_⟩
          obtain ⟨hcont, hzero⟩ := hk
          obtain ⟨ht0, ht1⟩ := ht
          have ht1' : 0 < 1 - t := by linarith
          have hkm : Measurable (Function.uncurry k) := hcont.measurable
          have hcm : ∀ y : 𝒴, Measurable (fun x => k x y) := fun y =>
            hkm.comp (measurable_id.prodMk measurable_const)
          -- lower bound for Dirac targets
          have hlow : ∀ y : 𝒴, ∫⁻ x, k x y ∂ν ≤ entropicTransportCost k ε ν (Measure.dirac y) := by
            intro y
            unfold entropicTransportCost
            refine le_iInf fun π => le_iInf fun hπ => ?_
            obtain ⟨hπp, hπ1, hπ2⟩ := hπ
            refine le_trans (le_of_eq ?_) le_self_add
            have hae : ∀ᵐ w ∂π, w.2 = y := by
              have h1 : ∀ᵐ z ∂(π.map Prod.snd), z = y := by
                rw [hπ2, ae_dirac_eq]; rfl
              exact ae_of_ae_map measurable_snd.aemeasurable h1
            rw [← hπ1, lintegral_map (hcm y) measurable_fst]
            refine lintegral_congr_ae ?_
            filter_upwards [hae] with w hw
            rw [hw]
          set c₁ : 𝒴 → ℝ≥0∞ := fun x => k x y₁ with hc₁
          set c₂ : 𝒴 → ℝ≥0∞ := fun x => k x y₂ with hc₂
          have hc₁m : Measurable c₁ := hcm y₁
          have hc₂m : Measurable c₂ := hcm y₂
          have hpt : ENNReal.ofReal t ≠ 0 := by simpa using ht0
          have hpt' : ENNReal.ofReal (1 - t) ≠ 0 := by simpa using ht1
          have hRHS : ENNReal.ofReal (1 - t) * ∫⁻ x, c₁ x ∂ν + ENNReal.ofReal t * ∫⁻ x, c₂ x ∂ν ≤
              ENNReal.ofReal (1 - t) * entropicTransportCost k ε ν (Measure.dirac y₁) +
                ENNReal.ofReal t * entropicTransportCost k ε ν (Measure.dirac y₂) := by
            gcongr
            · exact hlow y₁
            · exact hlow y₂
          by_cases hC₁ : ∫⁻ x, c₁ x ∂ν = ⊤
          · refine lt_of_lt_of_le hfin (le_trans ?_ hRHS)
            rw [hC₁, ENNReal.mul_top hpt']; simp
          by_cases hC₂ : ∫⁻ x, c₂ x ∂ν = ⊤
          · refine lt_of_lt_of_le hfin (le_trans ?_ hRHS)
            rw [hC₂, ENNReal.mul_top hpt]; simp
          refine lt_of_lt_of_le ?_ hRHS
          clear hRHS hlow hfin
          -- real versions
          have hf₁ : ∀ᵐ x ∂ν, c₁ x < ⊤ := ae_lt_top hc₁m hC₁
          have hf₂ : ∀ᵐ x ∂ν, c₂ x < ⊤ := ae_lt_top hc₂m hC₂
          have hi₁ : Integrable (fun x => (c₁ x).toReal) ν := integrable_toReal_of_lintegral_ne_top hc₁m.aemeasurable hC₁
          have hi₂ : Integrable (fun x => (c₂ x).toReal) ν := integrable_toReal_of_lintegral_ne_top hc₂m.aemeasurable hC₂
          have hc₁c : Continuous c₁ := hcont.comp (Continuous.prodMk continuous_id continuous_const)
          have hc₂c : Continuous c₂ := hcont.comp (Continuous.prodMk continuous_id continuous_const)
          let U₁ : Set 𝒴 := {x | c₁ x < c₂ x}
          let U₂ : Set 𝒴 := {x | c₂ x < c₁ x}
          have hU₁o : IsOpen U₁ := isOpen_lt hc₁c hc₂c
          have hU₂o : IsOpen U₂ := isOpen_lt hc₂c hc₁c
          have hU₁m : MeasurableSet U₁ := hU₁o.measurableSet
          have hU₂m : MeasurableSet U₂ := hU₂o.measurableSet
          have hy₁U : y₁ ∈ U₁ := by
            change k y₁ y₁ < k y₁ y₂
            rw [(hzero y₁ y₁).2 rfl, pos_iff_ne_zero]
            exact fun h => hne ((hzero _ _).1 h)
          have hy₂U : y₂ ∈ U₂ := by
            change k y₂ y₂ < k y₂ y₁
            rw [(hzero y₂ y₂).2 rfl, pos_iff_ne_zero]
            exact fun h => hne ((hzero _ _).1 h).symm
          have hνU₁ : 0 < ν U₁ := (Measure.mem_support_iff_forall y₁).1 hy₁ U₁ (hU₁o.mem_nhds hy₁U)
          have hνU₂ : 0 < ν U₂ := (Measure.mem_support_iff_forall y₂).1 hy₂ U₂ (hU₂o.mem_nhds hy₂U)
          let a : ℝ := ν.real U₂
          let b : ℝ := ν.real U₁
          have ha0 : 0 < a := ENNReal.toReal_pos hνU₂.ne' (measure_ne_top _ _)
          have hb0 : 0 < b := ENNReal.toReal_pos hνU₁.ne' (measure_ne_top _ _)
          have ha1 : a ≤ 1 := measureReal_le_one
          have hb1 : b ≤ 1 := measureReal_le_one
          let g : 𝒴 → ℝ := fun x => U₁.indicator (fun _ => a) x - U₂.indicator (fun _ => b) x
          have hgm : Measurable g := (measurable_const.indicator hU₁m).sub (measurable_const.indicator hU₂m)
          have hdisj : ∀ x, x ∈ U₁ → x ∉ U₂ := fun x h1 h2 => lt_asymm (show c₁ x < c₂ x from h1) h2
          have hg1 : ∀ x ∈ U₁, g x = a := fun x hx => by simp [g, hx, hdisj x hx]
          have hg2 : ∀ x ∈ U₂, g x = -b := fun x hx => by
            have : x ∉ U₁ := fun h => hdisj x h hx
            simp [g, hx, this]
          have hg3 : ∀ x, x ∉ U₁ → x ∉ U₂ → g x = 0 := fun x h1 h2 => by simp [g, h1, h2]
          have hgb : ∀ x, |g x| ≤ 1 := by
            intro x
            by_cases h1 : x ∈ U₁
            · rw [hg1 x h1, abs_of_pos ha0]; exact ha1
            by_cases h2 : x ∈ U₂
            · rw [hg2 x h2, abs_neg, abs_of_pos hb0]; exact hb1
            rw [hg3 x h1 h2]; simp
          have hgi : Integrable g ν := ((integrable_const a).indicator hU₁m).sub ((integrable_const b).indicator hU₂m)
          have hg0 : ∫ x, g x ∂ν = 0 := by
            have : ∫ x, g x ∂ν = ∫ x, U₁.indicator (fun _ => a) x ∂ν - ∫ x, U₂.indicator (fun _ => b) x ∂ν :=
              integral_sub ((integrable_const a).indicator hU₁m) ((integrable_const b).indicator hU₂m)
            rw [this, integral_indicator_const _ hU₁m, integral_indicator_const _ hU₂m]
            simp only [smul_eq_mul, a, b]; ring
          have hig : ∀ f : 𝒴 → ℝ, Integrable f ν → Integrable (fun x => g x * f x) ν := fun f hf =>
            hf.bdd_mul hgm.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun x => by simpa using hgb x)
          have hig₁ := hig _ hi₁
          have hig₂ := hig _ hi₂
          let D : ℝ := ∫ x, g x * (c₂ x).toReal - g x * (c₁ x).toReal ∂ν
          have hD : 0 < D := by
            refine (integral_pos_iff_support_of_nonneg_ae ?_ (hig₂.sub hig₁)).2 ?_
            · filter_upwards [hf₁, hf₂] with x h1 h2
              change 0 ≤ g x * (c₂ x).toReal - g x * (c₁ x).toReal
              rw [← mul_sub]
              by_cases hx1 : x ∈ U₁
              · rw [hg1 x hx1]
                have := (ENNReal.toReal_lt_toReal h1.ne h2.ne).2 hx1
                exact mul_nonneg ha0.le (by linarith)
              by_cases hx2 : x ∈ U₂
              · rw [hg2 x hx2]
                have := (ENNReal.toReal_lt_toReal h2.ne h1.ne).2 hx2
                exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
              rw [hg3 x hx1 hx2]; simp
            · refine lt_of_lt_of_le hνU₁ (measure_mono_ae ?_)
              filter_upwards [hf₁, hf₂] with x h1 h2 hx1
              change x ∈ U₁ at hx1
              change g x * (c₂ x).toReal - g x * (c₁ x).toReal ≠ 0
              rw [← mul_sub, hg1 x hx1]
              have := (ENNReal.toReal_lt_toReal h1.ne h2.ne).2 hx1
              exact (mul_pos ha0 (by linarith)).ne'
          have hDeq : D = ∫ x, g x * (c₂ x).toReal ∂ν - ∫ x, g x * (c₁ x).toReal ∂ν := integral_sub hig₂ hig₁
          obtain ⟨s, hs0, hs1, hsD⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ (ε : ℝ) * s ^ 2 < s * (t * (1 - t) * D) := by
            have hA : 0 < t * (1 - t) * D := by positivity
            have hε : (0 : ℝ) ≤ ε := ε.2
            refine ⟨min 1 (t * (1 - t) * D / (ε + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
            set s := min 1 (t * (1 - t) * D / (ε + 1)) with hs
            have hspos : 0 < s := lt_min one_pos (by positivity)
            have hsle : s ≤ t * (1 - t) * D / (ε + 1) := min_le_right _ _
            rw [le_div_iff₀ (by positivity)] at hsle
            nlinarith
          let h₁ : 𝒴 → ℝ := fun x => 1 + s * t * g x
          let h₂ : 𝒴 → ℝ := fun x => 1 - s * (1 - t) * g x
          have hh₁m : Measurable h₁ := measurable_const.add (measurable_const.mul hgm)
          have hh₂m : Measurable h₂ := measurable_const.sub (measurable_const.mul hgm)
          have hst : s * t ≤ 1 := by nlinarith
          have hst' : s * (1 - t) ≤ 1 := by nlinarith
          have hst0 : 0 < s * t := by positivity
          have hst0' : 0 < s * (1 - t) := by positivity
          have hh₁0 : ∀ x, 0 ≤ h₁ x := fun x => by
            have := (abs_le.1 (hgb x)).1
            change 0 ≤ 1 + s * t * g x
            nlinarith
          have hh₂0 : ∀ x, 0 ≤ h₂ x := fun x => by
            have := (abs_le.1 (hgb x)).2
            change 0 ≤ 1 - s * (1 - t) * g x
            nlinarith
          have hh₁s : ∀ x, (h₁ x - 1) ^ 2 ≤ s ^ 2 := fun x => by
            rw [sq_le_sq, abs_of_pos hs0]
            have : h₁ x - 1 = s * t * g x := by simp [h₁]
            rw [this, abs_mul, abs_of_pos hst0]
            have := hgb x
            nlinarith [abs_nonneg (g x)]
          have hh₂s : ∀ x, (h₂ x - 1) ^ 2 ≤ s ^ 2 := fun x => by
            rw [sq_le_sq, abs_of_pos hs0]
            have : h₂ x - 1 = - (s * (1 - t) * g x) := by simp [h₂]
            rw [this, abs_neg, abs_mul, abs_of_pos hst0']
            have := hgb x
            nlinarith [abs_nonneg (g x)]
          have hI₁ : ∫⁻ x, ENNReal.ofReal (h₁ x) ∂ν = 1 := by
            rw [← ofReal_integral_eq_lintegral_ofReal (f := h₁) ((integrable_const _).add (hgi.const_mul _)) (Filter.Eventually.of_forall hh₁0)]
            have : ∫ x, h₁ x ∂ν = 1 := by
              have : ∫ x, h₁ x ∂ν = ∫ x, (1 : ℝ) ∂ν + ∫ x, s * t * g x ∂ν := integral_add (integrable_const _) (hgi.const_mul _)
              rw [this, integral_const_mul, hg0]; simp
            rw [this]; simp
          have hI₂ : ∫⁻ x, ENNReal.ofReal (h₂ x) ∂ν = 1 := by
            rw [← ofReal_integral_eq_lintegral_ofReal (f := h₂) ((integrable_const _).sub (hgi.const_mul _)) (Filter.Eventually.of_forall hh₂0)]
            have : ∫ x, h₂ x ∂ν = 1 := by
              have : ∫ x, h₂ x ∂ν = ∫ x, (1 : ℝ) ∂ν - ∫ x, s * (1 - t) * g x ∂ν := integral_sub (integrable_const _) (hgi.const_mul _)
              rw [this, integral_const_mul, hg0]; simp
            rw [this]; simp
          have hsum : ∀ x, ENNReal.ofReal (1 - t) * ENNReal.ofReal (h₁ x) + ENNReal.ofReal t * ENNReal.ofReal (h₂ x) = 1 := by
            intro x
            rw [← ENNReal.ofReal_mul ht1'.le, ← ENNReal.ofReal_mul ht0.le,
              ← ENNReal.ofReal_add (mul_nonneg ht1'.le (hh₁0 x)) (mul_nonneg ht0.le (hh₂0 x))]
            have : (1 - t) * h₁ x + t * h₂ x = 1 := by simp only [h₁, h₂]; ring
            rw [this]; simp
          -- the mixed target and the coupling
          set μ : Measure 𝒴 := ENNReal.ofReal (1 - t) • Measure.dirac y₁ + ENNReal.ofReal t • Measure.dirac y₂ with hμ
          have hμp : IsProbabilityMeasure μ := by
            constructor
            simp only [hμ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
            rw [← ENNReal.ofReal_add ht1'.le ht0.le]; simp
          let H : 𝒴 × 𝒴 → ℝ := fun w => if w.2 = y₁ then h₁ w.1 else h₂ w.1
          have hHm : Measurable H := Measurable.ite (measurable_snd (measurableSet_singleton y₁))
            (hh₁m.comp measurable_fst) (hh₂m.comp measurable_fst)
          have hH0 : ∀ w, 0 ≤ H w := fun w => by
            simp only [H]; split_ifs
            · exact hh₁0 _
            · exact hh₂0 _
          have hHs : ∀ w, (H w - 1) ^ 2 ≤ s ^ 2 := fun w => by
            simp only [H]; split_ifs
            · exact hh₁s _
            · exact hh₂s _
          have hHem : Measurable (fun w => ENNReal.ofReal (H w)) := hHm.ennreal_ofReal
          let π : Measure (𝒴 × 𝒴) := (ν.prod μ).withDensity (fun w => ENNReal.ofReal (H w))
          have hπi : ∀ F : 𝒴 × 𝒴 → ℝ≥0∞, Measurable F → ∫⁻ w, F w ∂π =
              ENNReal.ofReal (1 - t) * ∫⁻ x, ENNReal.ofReal (h₁ x) * F (x, y₁) ∂ν +
              ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal (h₂ x) * F (x, y₂) ∂ν := by
            intro F hF
            simp only [π]
            rw [lintegral_withDensity_eq_lintegral_mul _ hHem hF, lintegral_prod_symm' _ (hHem.mul hF), hμ,
              lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
            simp [H, hne.symm]
          have hfst : π.map Prod.fst = ν := by
            ext A hA
            rw [Measure.map_apply measurable_fst hA, ← lintegral_indicator_one (measurable_fst hA),
              hπi _ (measurable_one.indicator (measurable_fst hA)), ← lintegral_const_mul _ (by
                exact hh₁m.ennreal_ofReal.mul ((measurable_one.indicator (measurable_fst hA)).comp (measurable_id.prodMk measurable_const))),
              ← lintegral_const_mul _ (by
                exact hh₂m.ennreal_ofReal.mul ((measurable_one.indicator (measurable_fst hA)).comp (measurable_id.prodMk measurable_const))),
              ← lintegral_add_left (by
                exact (hh₁m.ennreal_ofReal.mul ((measurable_one.indicator (measurable_fst hA)).comp (measurable_id.prodMk measurable_const))).const_mul _),
              ← lintegral_indicator_one hA]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ A
            · simp [Set.indicator, hx, hsum x]
            · simp [Set.indicator, hx]
          have hsnd : π.map Prod.snd = μ := by
            ext A hA
            rw [Measure.map_apply measurable_snd hA, ← lintegral_indicator_one (measurable_snd hA),
              hπi _ (measurable_one.indicator (measurable_snd hA))]
            have e : ∀ y, ∀ x : 𝒴, (Prod.snd ⁻¹' A).indicator (1 : 𝒴 × 𝒴 → ℝ≥0∞) (x, y) = A.indicator 1 y := by
              intro y x; simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
            simp only [e]
            rw [lintegral_mul_const _ hh₁m.ennreal_ofReal, lintegral_mul_const _ hh₂m.ennreal_ofReal, hI₁, hI₂]
            simp [hμ, Measure.dirac_apply' _ hA]
          have hπp : IsProbabilityMeasure π := by
            constructor
            have : (π.map Prod.fst) Set.univ = 1 := by rw [hfst]; exact measure_univ
            rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
          have hkl : InformationTheory.klDiv π (ν.prod μ) ≤ ENNReal.ofReal (s ^ 2) := by
            rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
            calc ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (π.rnDeriv (ν.prod μ) x).toReal) ∂(ν.prod μ)
                ≤ ∫⁻ x, ENNReal.ofReal (s ^ 2) ∂(ν.prod μ) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [Measure.rnDeriv_withDensity (ν.prod μ) hHem] with w hw
                  change π.rnDeriv (ν.prod μ) w = _ at hw
                  rw [hw, ENNReal.toReal_ofReal (hH0 w)]
                  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hHs w))
                  rw [InformationTheory.klFun_apply]
                  rcases (hH0 w).eq_or_lt with h | h
                  · rw [← h]; simp
                  · have := Real.log_le_sub_one_of_pos h
                    nlinarith
              _ = ENNReal.ofReal (s ^ 2) := by simp
          -- cost
          let E₁ : ℝ := ∫ x, (c₁ x).toReal ∂ν
          let E₂ : ℝ := ∫ x, (c₂ x).toReal ∂ν
          let G₁ : ℝ := ∫ x, g x * (c₁ x).toReal ∂ν
          let G₂ : ℝ := ∫ x, g x * (c₂ x).toReal ∂ν
          have hE₁ : ∫⁻ x, c₁ x ∂ν = ENNReal.ofReal E₁ := by
            rw [ofReal_integral_eq_lintegral_ofReal hi₁ (Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
            refine lintegral_congr_ae ?_
            filter_upwards [hf₁] with x hx
            rw [ENNReal.ofReal_toReal hx.ne]
          have hE₂ : ∫⁻ x, c₂ x ∂ν = ENNReal.ofReal E₂ := by
            rw [ofReal_integral_eq_lintegral_ofReal hi₂ (Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
            refine lintegral_congr_ae ?_
            filter_upwards [hf₂] with x hx
            rw [ENNReal.ofReal_toReal hx.ne]
          have hE₁0 : 0 ≤ E₁ := integral_nonneg fun x => ENNReal.toReal_nonneg
          have hE₂0 : 0 ≤ E₂ := integral_nonneg fun x => ENNReal.toReal_nonneg
          have hI₁r : ∫ x, h₁ x * (c₁ x).toReal ∂ν = E₁ + s * t * G₁ := by
            have : ∫ x, h₁ x * (c₁ x).toReal ∂ν = ∫ x, ((c₁ x).toReal + s * t * (g x * (c₁ x).toReal)) ∂ν := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              simp only [h₁]; ring
            rw [this, integral_add hi₁ (hig₁.const_mul _), integral_const_mul]
          have hI₂r : ∫ x, h₂ x * (c₂ x).toReal ∂ν = E₂ - s * (1 - t) * G₂ := by
            have : ∫ x, h₂ x * (c₂ x).toReal ∂ν = ∫ x, ((c₂ x).toReal - s * (1 - t) * (g x * (c₂ x).toReal)) ∂ν := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              simp only [h₂]; ring
            rw [this, integral_sub hi₂ (hig₂.const_mul _), integral_const_mul]
          have hint₁ : Integrable (fun x => h₁ x * (c₁ x).toReal) ν := by
            refine (hi₁.add (hig₁.const_mul (s * t))).congr (Filter.Eventually.of_forall fun x => ?_)
            simp only [h₁, Pi.add_apply]; ring
          have hint₂ : Integrable (fun x => h₂ x * (c₂ x).toReal) ν := by
            refine (hi₂.sub (hig₂.const_mul (s * (1 - t)))).congr (Filter.Eventually.of_forall fun x => ?_)
            simp only [h₂, Pi.sub_apply]; ring
          have hJ₁ : ∫⁻ x, ENNReal.ofReal (h₁ x) * c₁ x ∂ν = ENNReal.ofReal (E₁ + s * t * G₁) := by
            rw [← hI₁r, ofReal_integral_eq_lintegral_ofReal hint₁
              (Filter.Eventually.of_forall fun x => mul_nonneg (hh₁0 x) ENNReal.toReal_nonneg)]
            refine lintegral_congr_ae ?_
            filter_upwards [hf₁] with x hx
            rw [ENNReal.ofReal_mul (hh₁0 x), ENNReal.ofReal_toReal hx.ne]
          have hJ₂ : ∫⁻ x, ENNReal.ofReal (h₂ x) * c₂ x ∂ν = ENNReal.ofReal (E₂ - s * (1 - t) * G₂) := by
            rw [← hI₂r, ofReal_integral_eq_lintegral_ofReal hint₂
              (Filter.Eventually.of_forall fun x => mul_nonneg (hh₂0 x) ENNReal.toReal_nonneg)]
            refine lintegral_congr_ae ?_
            filter_upwards [hf₂] with x hx
            rw [ENNReal.ofReal_mul (hh₂0 x), ENNReal.ofReal_toReal hx.ne]
          have hN₁ : 0 ≤ E₁ + s * t * G₁ := by
            rw [← hI₁r]; exact integral_nonneg fun x => mul_nonneg (hh₁0 x) ENNReal.toReal_nonneg
          have hN₂ : 0 ≤ E₂ - s * (1 - t) * G₂ := by
            rw [← hI₂r]; exact integral_nonneg fun x => mul_nonneg (hh₂0 x) ENNReal.toReal_nonneg
          have hcost : ∫⁻ w, k w.1 w.2 ∂π = ENNReal.ofReal ((1 - t) * (E₁ + s * t * G₁) + t * (E₂ - s * (1 - t) * G₂)) := by
            rw [hπi (fun w => k w.1 w.2) hkm]
            change ENNReal.ofReal (1 - t) * ∫⁻ x, ENNReal.ofReal (h₁ x) * c₁ x ∂ν +
              ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal (h₂ x) * c₂ x ∂ν = _
            rw [hJ₁, hJ₂, ← ENNReal.ofReal_mul ht1'.le, ← ENNReal.ofReal_mul ht0.le,
              ← ENNReal.ofReal_add (mul_nonneg ht1'.le hN₁) (mul_nonneg ht0.le hN₂)]
          have hle : entropicTransportCost k ε ν μ ≤
              (∫⁻ w, k w.1 w.2 ∂π) + (ε : ℝ≥0∞) * InformationTheory.klDiv π (ν.prod μ) := by
            unfold entropicTransportCost
            exact iInf₂_le π ⟨hπp, hfst, hsnd⟩
          have hεr : (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) := by simp
          have hDG : D = G₂ - G₁ := hDeq
          refine lt_of_le_of_lt (hle.trans (add_le_add le_rfl (mul_le_mul_right hkl _))) ?_
          rw [hcost, hE₁, hE₂, hεr, ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε), ← ENNReal.ofReal_mul ht1'.le,
            ← ENNReal.ofReal_mul ht0.le,
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg ht1'.le hN₁) (mul_nonneg ht0.le hN₂)) (mul_nonneg (NNReal.coe_nonneg ε) (sq_nonneg s)),
            ← ENNReal.ofReal_add (mul_nonneg ht1'.le hE₁0) (mul_nonneg ht0.le hE₂0)]
          have hfinal : (1 - t) * (E₁ + s * t * G₁) + t * (E₂ - s * (1 - t) * G₂) + (ε : ℝ) * s ^ 2 <
              (1 - t) * E₁ + t * E₂ := by
            rw [hDG] at hsD
            nlinarith
          refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 hfinal
          exact add_nonneg (add_nonneg (mul_nonneg ht1'.le hN₁) (mul_nonneg ht0.le hN₂)) (mul_nonneg (NNReal.coe_nonneg ε) (sq_nonneg s))
