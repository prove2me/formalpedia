-- Prove2me | solution 1 for OnlineConvexOpt.BanditConvex.spherical_gradient_estimator_identity_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:40.945181+00:00
-- url     : https://prove2.me/submissions/f63fbba9-67c7-4ff1-9818-4e61356fe6eb

import Mathlib
import Definitions.hex_b2.hex_af.Def_OnlineConvexOpt_BanditConvex_SmoothedFunction
import Definitions.hex_80.hex_15.Def_OnlineConvexOpt_BanditConvex_UniformOnUnitSphere_v2

open MeasureTheory

namespace FKM

open scoped RealInnerProductSpace
open Complex

lemma sphere_inv_integral {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map L = μ)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    ∫ x, f (L x) ∂μ = ∫ x, f x ∂μ := by
  conv_rhs => rw [← hμ L]
  exact (integral_map_equiv L.toHomeomorph.toMeasurableEquiv f).symm

lemma sphere_charFun_norm {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map L = μ)
    (a e : EuclideanSpace ℝ (Fin n)) (h : ‖a‖ = ‖e‖) :
    charFun μ a = charFun μ e := by
  set R := Submodule.reflection (ℝ ∙ (a - e))ᗮ with hR
  have hRa : R a = e := Submodule.reflection_sub h
  have key : ∀ x, ⟪R x, e⟫ = ⟪x, a⟫ := by
    intro x
    rw [← hRa, LinearIsometryEquiv.inner_map_map]
  rw [charFun_apply, charFun_apply]
  rw [← sphere_inv_integral μ hμ R (fun x => cexp (⟪x, e⟫ * I))]
  simp only [key]

/-- Two rotation-invariant probability measures on the unit sphere of `ℝⁿ` coincide. -/
theorem sphere_law_unique {n : ℕ} (hn : 0 < n) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : ∀ᵐ x ∂μ₁, ‖x‖ = 1) (h2 : ∀ᵐ x ∂μ₂, ‖x‖ = 1)
    (i1 : ∀ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ₁.map L = μ₁)
    (i2 : ∀ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ₂.map L = μ₂) :
    μ₁ = μ₂ := by
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 _
  have hnorm : ∀ (r : ℝ) (y : EuclideanSpace ℝ (Fin n)), ‖y‖ = 1 → ‖r • y‖ = ‖r • e₀‖ := by
    intro r y hy
    rw [norm_smul, norm_smul, hy, he₀]
  have main : ∀ r : ℝ, charFun μ₁ (r • e₀) = charFun μ₂ (r • e₀) := by
    intro r
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun x y => cexp (⟪x, r • y⟫ * I)
    have hint : Integrable (Function.uncurry f) (μ₁.prod μ₂) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
      · apply Continuous.aestronglyMeasurable
        unfold f
        fun_prop
      · simp only [Function.uncurry, f]
        rw [Complex.norm_exp_ofReal_mul_I]
    have hswap := integral_integral_swap hint
    have hA : (∫ y, ∫ x, f x y ∂μ₁ ∂μ₂) = charFun μ₁ (r • e₀) := by
      have : (fun y => ∫ x, f x y ∂μ₁) =ᵐ[μ₂] fun _ => charFun μ₁ (r • e₀) := by
        filter_upwards [h2] with y hy
        exact sphere_charFun_norm μ₁ i1 _ _ (hnorm r y hy)
      rw [integral_congr_ae this]
      simp
    have hB : (∫ x, ∫ y, f x y ∂μ₂ ∂μ₁) = charFun μ₂ (r • e₀) := by
      have : (fun x => ∫ y, f x y ∂μ₂) =ᵐ[μ₁] fun _ => charFun μ₂ (r • e₀) := by
        filter_upwards [h1] with x hx
        rw [← sphere_charFun_norm μ₂ i2 _ _ (hnorm r x hx), charFun_apply]
        congr 1
        funext y
        simp only [f, inner_smul_right, real_inner_comm]
      rw [integral_congr_ae this]
      simp
    rw [← hA, ← hB, hswap]
  apply Measure.ext_of_charFun
  funext ξ
  have hξ : ‖ξ‖ = ‖‖ξ‖ • e₀‖ := by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_norm]
  rw [sphere_charFun_norm μ₁ i1 _ _ hξ, sphere_charFun_norm μ₂ i2 _ _ hξ, main]

end FKM

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace FKM

variable {n : ℕ}

local notation "Eu" n => EuclideanSpace ℝ (Fin n)

theorem finrank_eu (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

/-- Polar coordinates for an integrable function on `ℝⁿ`. -/
theorem polar_integral (hn : 0 < n) (H : (EuclideanSpace ℝ (Fin n)) → ℝ) (hH : Integrable H) :
    ∫ x, H x = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * H (r • (u : EuclideanSpace ℝ (Fin n))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
    exact Module.nontrivial_of_finrank_pos this
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  set g : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ)) → ℝ :=
    fun p => H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n)))
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have key : ∀ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _),
      g (homeomorphUnitSphereProd _ x) = H x := by
    intro x
    have hx : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := x.2
    simp only [g, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  have h1 : ∫ x, H x ∂μ = ∫ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), H x ∂(μ.comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 : ∫ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), H x ∂(μ.comap (↑)) =
      ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) g]
    simp only [key]
  have hgint : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have : (g ∘ homeomorphUnitSphereProd _) = fun x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) => H x := funext key
    rw [this]
    exact (integrableOn_iff_comap_subtypeVal (f := H) (measurableSet_singleton _).compl).1
      hH.integrableOn
  rw [h1, h2, integral_prod _ hgint]
  congr 1
  funext u
  simp only [g, Measure.volumeIoiPow, ENNReal.ofReal, finrank_eu]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ ↦ Real.toNNReal (a ^ (n - 1)) • H (a • (u : EuclideanSpace ℝ (Fin n))))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Radial function of the shifted unit ball `closedBall (t • w) 1` in the direction `u`. -/
noncomputable def rho {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  t * ⟪u, w⟫ + Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))

theorem inner_sq_le {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) : ⟪u, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h := abs_real_inner_le_norm u w
  rw [hu, one_mul] at h
  have := sq_abs ⟪u, w⟫
  nlinarith [abs_nonneg ⟪u, w⟫, norm_nonneg w]

theorem rho_facts {u w : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ‖u‖ = 1) (ht : |t| * ‖w‖ < 1) :
    let s := Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))
    0 < s ∧ s ^ 2 = 1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) ∧ |t * ⟪u, w⟫| < s := by
  intro s
  have hc := inner_sq_le (w := w) hu
  have ht2 : t ^ 2 * ‖w‖ ^ 2 < 1 := by
    have h0 : 0 ≤ |t| * ‖w‖ := mul_nonneg (abs_nonneg t) (norm_nonneg w)
    have : (|t| * ‖w‖) ^ 2 < 1 := by nlinarith
    rwa [mul_pow, sq_abs] at this
  have hq : 0 < 1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg ⟪u, w⟫]
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hs2 : s ^ 2 = 1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) := Real.sq_sqrt hq.le
  refine ⟨hs, hs2, ?_⟩
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (t * ⟪u, w⟫ + s), sq_nonneg (t * ⟪u, w⟫ - s)]

theorem rho_pos {u w : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ‖u‖ = 1) (ht : |t| * ‖w‖ < 1) :
    0 < rho w t u := by
  obtain ⟨_, _, h3⟩ := rho_facts hu ht
  unfold rho
  have := neg_abs_le (t * ⟪u, w⟫)
  linarith

theorem mem_shift_iff {u w : EuclideanSpace ℝ (Fin n)} {t r : ℝ} (hu : ‖u‖ = 1)
    (ht : |t| * ‖w‖ < 1) (hr : 0 < r) :
    ‖r • u - t • w‖ ≤ 1 ↔ r ≤ rho w t u := by
  obtain ⟨hs, hs2, h3⟩ := rho_facts hu ht
  set s := Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))
  have hn2 : ‖r • u - t • w‖ ^ 2 = r ^ 2 - 2 * r * t * ⟪u, w⟫ + t ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hu,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_pow, sq_abs]
    simp only [RCLike.conj_to_real]
    ring
  have hab := abs_lt.1 h3
  unfold rho
  constructor
  · intro h
    have h' : ‖r • u - t • w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (r • u - t • w)]
    rw [hn2] at h'
    nlinarith
  · intro h
    have h' : ‖r • u - t • w‖ ^ 2 ≤ 1 := by
      rw [hn2]; nlinarith
    nlinarith [norm_nonneg (r • u - t • w)]

theorem ball_integral_shift (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (x w : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : |t| * ‖w‖ < 1) :
    ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + t • w + v) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in (0 : ℝ)..(rho w t u), r ^ (n - 1) * f (x + r • (u : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun v => f (x + t • w + v))
  have hGint : Integrable G := by
    refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
    exact (hf.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [← integral_indicator measurableSet_closedBall]
  change ∫ v, G v = _
  rw [← integral_sub_right_eq_self G (t • w)]
  rw [polar_integral hn (fun y => G (y - t • w)) (hGint.comp_sub_right _)]
  congr 1
  funext u
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hρ := rho_pos hu ht
  rw [intervalIntegral.integral_of_le hρ.le, ← Ioi_inter_Iic,
    ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  simp only [G, Set.indicator, mem_closedBall, dist_zero_right, mem_Iic]
  by_cases h : r ≤ rho w t u
  · rw [if_pos ((mem_shift_iff hu ht hr').2 h), if_pos h]
    congr 2; abel
  · rw [if_neg (fun h' => h ((mem_shift_iff hu ht hr').1 h')), if_neg h, mul_zero]

theorem rho_hasDerivAt {u w : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ‖u‖ = 1)
    (ht : |t| * ‖w‖ < 1) :
    HasDerivAt (fun t => rho w t u)
      (⟪u, w⟫ + (-(2 * t * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))) /
        (2 * Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)))) t := by
  obtain ⟨hs, -, -⟩ := rho_facts hu ht
  have h1 : HasDerivAt (fun t : ℝ => t * ⟪u, w⟫) ⟪u, w⟫ t := by
    simpa using (hasDerivAt_id t).mul_const ⟪u, w⟫
  have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))
      (-(2 * t * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2))) t := by
    have := ((hasDerivAt_pow 2 t).mul_const (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)).const_sub 1
    exact this.congr_deriv (by norm_num)
  have hne : (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)) ≠ 0 := by
    intro h0; rw [h0, Real.sqrt_zero] at hs; exact lt_irrefl _ hs
  exact h1.add (h2.sqrt hne)

theorem ball_hasDerivAt_aux (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (x w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in (0 : ℝ)..(rho w t u), r ^ (n - 1) * f (x + r • (u : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + (u : EuclideanSpace ℝ (Fin n))) *
          ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) 0 := by
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set k : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℝ := fun u r => r ^ (n - 1) * f (x + r • (u : EuclideanSpace ℝ (Fin n)))
  have hk : Continuous (Function.uncurry k) := by
    unfold k; fun_prop
  set F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun t u => ∫ r in (0 : ℝ)..(rho w t u), k u r
  set ρ' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun t u => ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ +
    (-(2 * t * (‖w‖ ^ 2 - ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ ^ 2))) /
      (2 * Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ ^ 2)))
  set F' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun t u => k u (rho w t u) * ρ' t u
  have hρc : ∀ t, Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => rho w t u := by
    intro t; unfold rho; fun_prop
  have hFc : ∀ t, Continuous (F t) := fun t =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hk (hρc t)
  have hF'0 : F' 0 = fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => f (x + (u : EuclideanSpace ℝ (Fin n))) *
      ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ := by
    funext u
    simp [F', ρ', k, rho]
  -- uniform bounds
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 2).exists_bound_of_continuousOn hf.continuousOn
  set ε : ℝ := 1 / (2 * (‖w‖ + 1))
  have hε : 0 < ε := by positivity
  have hεw : ε * ‖w‖ < 1 / 2 := by
    have : ε * ‖w‖ = ‖w‖ / (2 * (‖w‖ + 1)) := by ring
    rw [this, div_lt_iff₀ (by positivity)]; linarith [norm_nonneg w]
  have hball : ∀ t ∈ ball (0 : ℝ) ε, |t| * ‖w‖ < 1 / 2 := by
    intro t ht
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    calc |t| * ‖w‖ ≤ ε * ‖w‖ := by gcongr
      _ < 1 / 2 := hεw
  have hbound : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ ball (0 : ℝ) ε, ‖F' t u‖ ≤ 2 ^ (n - 1) * M * (2 * ‖w‖) := by
    intro u t ht
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have ht' := hball t ht
    obtain ⟨hs, hs2, h3⟩ := rho_facts hu (by linarith : |t| * ‖w‖ < 1)
    set a := ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫
    set s := Real.sqrt (1 - t ^ 2 * (‖w‖ ^ 2 - a ^ 2))
    have hc := inner_sq_le (w := w) hu
    have ha : |a| ≤ ‖w‖ := by
      have h := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n)) w
      rwa [hu, one_mul] at h
    have hta : |t * a| ≤ |t| * ‖w‖ := by rw [abs_mul]; gcongr
    have ht2 : t ^ 2 * ‖w‖ ^ 2 ≤ 1 / 4 := by
      have h0 : 0 ≤ |t| * ‖w‖ := mul_nonneg (abs_nonneg t) (norm_nonneg w)
      have : (|t| * ‖w‖) ^ 2 ≤ 1 / 4 := by nlinarith
      rwa [mul_pow, sq_abs] at this
    have hs_ge : 1 / 2 ≤ s := by nlinarith [sq_nonneg t, sq_nonneg a]
    have hs_le : s ≤ 1 := by nlinarith [sq_nonneg t, sq_nonneg (‖w‖ ^ 2 - a ^ 2)]
    have hρ0 : 0 ≤ rho w t u := (rho_pos hu (by linarith)).le
    have hρ2 : rho w t u ≤ 2 := by
      unfold rho; have := le_abs_self (t * a); linarith
    have hfρ : ‖f (x + rho w t u • (u : EuclideanSpace ℝ (Fin n)))‖ ≤ M := by
      apply hM
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact hρ2
    have hpow : ‖rho w t u ^ (n - 1)‖ ≤ 2 ^ (n - 1) := by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact pow_le_pow_left₀ hρ0 hρ2 _
    have hρ' : ‖ρ' t u‖ ≤ 2 * ‖w‖ := by
      simp only [ρ', Real.norm_eq_abs]
      change |a + -(2 * t * (‖w‖ ^ 2 - a ^ 2)) / (2 * s)| ≤ 2 * ‖w‖
      have hq : |(-(2 * t * (‖w‖ ^ 2 - a ^ 2))) / (2 * s)| ≤ ‖w‖ := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * s), div_le_iff₀ (by positivity)]
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ ‖w‖ ^ 2 - a ^ 2),
          abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h0 : 0 ≤ |t| * ‖w‖ := mul_nonneg (abs_nonneg t) (norm_nonneg w)
        nlinarith [norm_nonneg w, abs_nonneg t, sq_nonneg a]
      calc |a + -(2 * t * (‖w‖ ^ 2 - a ^ 2)) / (2 * s)|
          ≤ |a| + |(-(2 * t * (‖w‖ ^ 2 - a ^ 2))) / (2 * s)| := abs_add_le _ _
        _ ≤ ‖w‖ + ‖w‖ := add_le_add ha hq
        _ = 2 * ‖w‖ := by ring
    simp only [F', k, norm_mul]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hfρ
    exact mul_le_mul (mul_le_mul hpow hfρ (norm_nonneg _) (by positivity)) hρ' (norm_nonneg _)
      (by positivity)
  have hint0 : Integrable (F 0) σ :=
    (hFc 0).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hdiff : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ ball (0 : ℝ) ε,
      HasDerivAt (F · u) (F' t u) t := by
    intro u t ht
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have hG : HasDerivAt (fun b => ∫ r in (0 : ℝ)..b, k u r) (k u (rho w t u)) (rho w t u) :=
      ((hk.uncurry_left u).integral_hasStrictDerivAt 0 _).hasDerivAt
    exact hG.comp t (rho_hasDerivAt hu (lt_trans (hball t ht) (by norm_num)))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (F := F) (F' := F')
    (x₀ := 0) (bound := fun _ => 2 ^ (n - 1) * M * (2 * ‖w‖)) (ball_mem_nhds 0 hε)
    (Filter.Eventually.of_forall fun t => (hFc t).aestronglyMeasurable) hint0
    (by rw [hF'0]; fun_prop) (ae_of_all _ fun u t ht => hbound u t ht) (integrable_const _)
    (ae_of_all _ fun u t ht => hdiff u t ht)
  rw [hF'0] at hmain
  exact hmain.2

theorem ball_hasDerivAt (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (x w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + t • w + v))
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + (u : EuclideanSpace ℝ (Fin n))) *
          ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) 0 := by
  refine (ball_hasDerivAt_aux hn f hf x w).congr_of_eventuallyEq ?_
  have hε : (0 : ℝ) < 1 / (‖w‖ + 1) := by positivity
  filter_upwards [ball_mem_nhds (0 : ℝ) hε] with t ht
  apply ball_integral_shift hn f hf x w t
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  calc |t| * ‖w‖ ≤ 1 / (‖w‖ + 1) * ‖w‖ := by gcongr
    _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith

/-- The normalized uniform (surface) measure on the unit sphere of `ℝⁿ`, realized as the
radial projection of the normalized volume of the unit ball. -/
noncomputable def sphereMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ •
    (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).map
      (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖⁻¹ • v)

theorem eu_nontrivial (hn : 0 < n) : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  exact Module.nontrivial_of_finrank_pos this

theorem measurable_radial :
    Measurable (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖⁻¹ • v) := by fun_prop

theorem vol_ball_pos (hn : 0 < n) : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have := eu_nontrivial hn
  exact measure_ball_pos _ _ one_pos

theorem sphereMeasure_isProb (hn : 0 < n) : IsProbabilityMeasure (sphereMeasure n) := by
  constructor
  rw [sphereMeasure, Measure.smul_apply, Measure.map_apply measurable_radial MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (vol_ball_pos hn).ne' measure_ball_lt_top.ne

theorem sphereMeasure_ae (hn : 0 < n) : ∀ᵐ y ∂(sphereMeasure n), ‖y‖ = 1 := by
  have := eu_nontrivial hn
  rw [sphereMeasure]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff measurable_radial.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  have h0 : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), v ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae h0] with v hv
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem sphereMeasure_inv (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (sphereMeasure n).map L = sphereMeasure n := by
  rw [sphereMeasure, Measure.map_smul, Measure.map_map L.continuous.measurable measurable_radial]
  have hcomm : (L ∘ fun v : EuclideanSpace ℝ (Fin n) => ‖v‖⁻¹ • v) =
      (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖⁻¹ • v) ∘ L := by
    funext v; simp
  rw [hcomm, ← Measure.map_map measurable_radial L.continuous.measurable]
  have hpre : L ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ball 0 1 := by
    ext v; simp
  have := (L.measurePreserving.restrict_preimage (s := ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    measurableSet_ball)
  rw [hpre] at this
  rw [this.map_eq]

theorem integral_sphereMeasure (hn : 0 < n) (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : Continuous h) :
    ∫ y, h y ∂(sphereMeasure n) =
      ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹ * (1 / n) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h u
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [sphereMeasure, integral_smul_measure,
    integral_map measurable_radial.aemeasurable hh.aestronglyMeasurable, ENNReal.toReal_inv,
    smul_eq_mul, mul_assoc]
  congr 1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
    hh.continuousOn
  have hNle : ∀ v : EuclideanSpace ℝ (Fin n), ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    intro v
    rw [norm_smul, norm_inv, norm_norm]
    by_cases hv : v = 0
    · simp [hv]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hint : IntegrableOn (fun v : EuclideanSpace ℝ (Fin n) => h (‖v‖⁻¹ • v))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hh.measurable.comp measurable_radial).aestronglyMeasurable C (ae_of_all _ fun v => ?_)
    exact hC _ (by rw [mem_closedBall, dist_zero_right]; exact hNle v)
  rw [← integral_indicator measurableSet_ball,
    polar_integral hn _ ((integrable_indicator_iff measurableSet_ball).2 hint),
    ← integral_const_mul]
  congr 1
  funext u
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have h1 : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) * (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
      (fun v => h (‖v‖⁻¹ • v)) (r • (u : EuclideanSpace ℝ (Fin n))) =
      (Iio (1 : ℝ)).indicator (fun r => r ^ (n - 1) * h u) r := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr']
    simp only [Set.indicator, mem_ball, dist_zero_right, hnorm, mem_Iio]
    split_ifs with h1
    · rw [smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]
    · rw [mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [this]
  simp

theorem smoothed_hasDerivAt (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (δ : ℝ) (hδ : 0 < δ) (x w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => OnlineConvexOpt.BanditConvex.SmoothedFunction f δ (x + t • w))
      ((n / δ) * ∫ y, f (x + δ • y) * ⟪y, w⟫ ∂(sphereMeasure n)) 0 := by
  have := eu_nontrivial hn
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f (δ • y)
  have hg : Continuous g := hf.comp (continuous_const_smul δ)
  have hb := ball_hasDerivAt hn g hg (δ⁻¹ • x) w
  have hc : HasDerivAt (fun t : ℝ => t / δ) (1 / δ) 0 := (hasDerivAt_id (0 : ℝ)).div_const δ
  have hcomp := (HasDerivAt.comp_of_eq (0 : ℝ) hb hc (by simp)).const_mul
    ((volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹
  have hfun : (fun t : ℝ => OnlineConvexOpt.BanditConvex.SmoothedFunction f δ (x + t • w)) =
      fun t => ((volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹ *
        ((fun s : ℝ => ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          g (δ⁻¹ • x + s • w + v)) ∘ fun t : ℝ => t / δ) t := by
    funext t
    simp only [OnlineConvexOpt.BanditConvex.SmoothedFunction, Function.comp, g]
    congr 1
    refine setIntegral_congr_fun measurableSet_closedBall fun v _ => ?_
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul,
      mul_div_cancel₀ _ hδ.ne']
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [integral_sphereMeasure hn _ (by fun_prop), Measure.addHaar_closedBall_eq_addHaar_ball]
  have hD : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g (δ⁻¹ • x + (u : EuclideanSpace ℝ (Fin n))) *
        ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (x + δ • (u : EuclideanSpace ℝ (Fin n))) *
        ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    congr 1; funext u
    simp only [g, smul_add, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  rw [hD]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end FKM


open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace FKM
open OnlineConvexOpt.BanditConvex

theorem law_eq_sphereMeasure {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    (U : Ω → EuclideanSpace ℝ (Fin n)) (hU : IsUniformOnUnitSphere Prob U) :
    Prob.map U = sphereMeasure n := by
  have := sphereMeasure_isProb hn
  have : IsProbabilityMeasure (Prob.map U) := Measure.isProbabilityMeasure_map hU.1.aemeasurable
  refine sphere_law_unique hn _ _ ?_ (sphereMeasure_ae hn) ?_ sphereMeasure_inv
  · rw [ae_map_iff hU.1.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    filter_upwards [hU.2.1] with ω hω
    simpa using hω
  · intro L
    rw [Measure.map_map L.continuous.measurable hU.1]
    exact hU.2.2 L

/-- Directional form of Lemma 6.7: `E[f(x+δU)⟪U,w⟫] = (δ/n) · d/dt f̂_δ(x + t w)|_{t=0}`. -/
theorem smoothed_hasDerivAt_law {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ)
    (x w : EuclideanSpace ℝ (Fin n))
    (U : Ω → EuclideanSpace ℝ (Fin n)) (hU : IsUniformOnUnitSphere Prob U) :
    HasDerivAt (fun t : ℝ => SmoothedFunction f δ (x + t • w))
      ((n / δ) * ∫ ω, f (x + δ • U ω) * ⟪U ω, w⟫ ∂Prob) 0 := by
  have h := smoothed_hasDerivAt hn f hf δ hδ x w
  rw [← law_eq_sphereMeasure hn U hU,
    integral_map hU.1.aemeasurable (by fun_prop : Continuous fun y => f (x + δ • y) * ⟪y, w⟫).aestronglyMeasurable] at h
  exact h

end FKM

open OnlineConvexOpt.BanditConvex in
theorem solution
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω}
    [IsProbabilityMeasure Prob]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfcont : Continuous f)
    (δ : ℝ) (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n))
    (U : Ω → EuclideanSpace ℝ (Fin n)) (hU : IsUniformOnUnitSphere Prob U)
    (grad : EuclideanSpace ℝ (Fin n)) (hgrad : HasGradientAt (SmoothedFunction f δ) grad x)
    (hint : Integrable (fun ω => f (x + δ • U ω) • U ω) Prob) :
    (∫ ω, f (x + δ • U ω) • U ω ∂Prob) = (δ / n) • grad := by
  refine ext_inner_right ℝ fun w => ?_
  have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have h1 : HasDerivAt (fun t : ℝ => SmoothedFunction f δ (x + t • w)) ⟪grad, w⟫ 0 := by
    have := hgrad.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    simp only [InnerProductSpace.toDual_apply_apply] at this
    exact this
  have h2 := FKM.smoothed_hasDerivAt_law hn f hfcont δ hδ x w U hU
  have heq := h1.unique h2
  rw [real_inner_comm, ← integral_inner hint, real_inner_smul_left]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [real_inner_smul_right]
  have hc : ∀ ω, ⟪w, U ω⟫ = ⟪U ω, w⟫ := fun ω => real_inner_comm _ _
  have hg : ⟪w, grad⟫ = ⟪grad, w⟫ := real_inner_comm _ _
  simp_rw [hc]
  first | rw [hg, heq] | rw [heq]
  field_simp

