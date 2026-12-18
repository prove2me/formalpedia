-- Prove2me | solution 1 for IncentInfoAcq.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:57:57.148285+00:00
-- url     : https://prove2.me/submissions/9009b9ab-7082-454f-8c0e-f2de37c1cdba

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer

open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace L9

lemma L9_diff {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Differentiable ℝ ϕ :=
  hϕ.1.differentiable one_ne_zero

lemma L9_cont_deriv {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Continuous (deriv ϕ) :=
  hϕ.1.continuous_deriv le_rfl

lemma L9_deriv_neg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) :
    deriv ϕ (-y) = - deriv ϕ y := by
  have h1 : HasDerivAt (fun x => ϕ (-x)) (deriv ϕ (-y) * (-1)) y :=
    ((L9_diff hϕ) (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
  have h2 : (fun x => ϕ (-x)) = ϕ := funext fun x => hϕ.2.2.2.2.1 x
  rw [h2] at h1
  have := h1.deriv
  linarith

lemma L9_deriv_nonpos_of_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {y : ℝ} (hy : 0 ≤ y) :
    deriv ϕ y ≤ 0 := by
  have hanti : AntitoneOn ϕ (Ici y) :=
    hϕ.2.2.2.2.2.mono (Ici_subset_Ici.mpr hy)
  have h := hanti.derivWithin_nonpos (x := y)
  rwa [((L9_diff hϕ) y).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici y)] at h

lemma L9_mul_deriv_nonpos {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) : y * deriv ϕ y ≤ 0 := by
  rcases le_total 0 y with hy | hy
  · exact mul_nonpos_of_nonneg_of_nonpos hy (L9_deriv_nonpos_of_nonneg hϕ hy)
  · have h := L9_deriv_nonpos_of_nonneg hϕ (neg_nonneg.mpr hy)
    rw [L9_deriv_neg hϕ] at h
    nlinarith

lemma L9_phi_abs {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) : ϕ |y| = ϕ y := by
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, hϕ.2.2.2.2.1]

lemma L9_phi_le_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) : ϕ y ≤ ϕ 0 := by
  rw [← L9_phi_abs hϕ y]
  exact hϕ.2.2.2.2.2 (le_refl (0:ℝ)) (abs_nonneg y) (abs_nonneg y)

lemma L9_hasDerivAt_mul_phi {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) :
    HasDerivAt (fun y => y * ϕ y) (ϕ y + y * deriv ϕ y) y := by
  have h := (hasDerivAt_id y).mul ((L9_diff hϕ) y).hasDerivAt
  simp only [id, one_mul] at h
  exact h

lemma L9_k_cont {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Continuous (fun y => ϕ y + y * deriv ϕ y) :=
  hϕ.1.continuous.add (continuous_id.mul (L9_cont_deriv hϕ))

lemma L9_g_cont {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Continuous (fun y => y * deriv ϕ y) :=
  continuous_id.mul (L9_cont_deriv hϕ)

lemma L9_int_phi_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in (0:ℝ)..R, ϕ y ≤ 1 := by
  rw [intervalIntegral.integral_of_le hR, ← hϕ.2.2.2.1]
  exact setIntegral_le_integral hϕ.2.2.1 (Filter.Eventually.of_forall hϕ.2.1)

lemma L9_g_ioi {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    IntegrableOn (fun y => y * deriv ϕ y) (Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := id) 1 0 ?_
    tendsto_id ?_
  · intro i
    exact ((L9_g_cont hϕ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    have hk := L9_k_cont hϕ
    have hftc : ∫ y in (0:ℝ)..R, (ϕ y + y * deriv ϕ y) = R * ϕ R - 0 * ϕ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => L9_hasDerivAt_mul_phi hϕ y)
        (hk.intervalIntegrable _ _)
    have hsplit : ∫ y in (0:ℝ)..R, (ϕ y + y * deriv ϕ y) =
        (∫ y in (0:ℝ)..R, ϕ y) + ∫ y in (0:ℝ)..R, y * deriv ϕ y :=
      intervalIntegral.integral_add (hϕ.1.continuous.intervalIntegrable _ _)
        ((L9_g_cont hϕ).intervalIntegrable _ _)
    have hnorm : ∫ y in (0:ℝ)..R, ‖id y * deriv ϕ (id y)‖ = - ∫ y in (0:ℝ)..R, y * deriv ϕ y := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hR] at hy
      simp only [id, Real.norm_eq_abs]
      exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy.1 (L9_deriv_nonpos_of_nonneg hϕ hy.1))
    have h1 := L9_int_phi_le hϕ hR
    have hRphi : 0 ≤ R * ϕ R := mul_nonneg hR (hϕ.2.1 R)
    simp only [id] at hnorm ⊢
    rw [hnorm]
    linarith

lemma L9_g_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Integrable (fun y => y * deriv ϕ y) := by
  set g : ℝ → ℝ := fun y => y * deriv ϕ y with hg
  have hgp : Integrable ((Ioi (0:ℝ)).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (L9_g_ioi hϕ)
  have hgn : Integrable (fun y => (Ioi (0:ℝ)).indicator g ((-1) * y)) :=
    hgp.comp_mul_left' (by norm_num)
  have heq : g = fun y => (Ioi (0:ℝ)).indicator g y + (Ioi (0:ℝ)).indicator g ((-1) * y) := by
    funext y
    rcases lt_trichotomy y 0 with h | h | h
    · have h1 : y ∉ Ioi (0:ℝ) := by simp; linarith
      have h2 : (-1) * y ∈ Ioi (0:ℝ) := by simp; linarith
      rw [indicator_of_notMem h1, indicator_of_mem h2]
      simp only [hg, zero_add, neg_one_mul, L9_deriv_neg hϕ]; ring
    · subst h; simp [hg]
    · have h1 : y ∈ Ioi (0:ℝ) := h
      have h2 : (-1) * y ∉ Ioi (0:ℝ) := by simp; linarith
      rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  rw [heq]
  exact hgp.add hgn

/-- Scheffé-type lemma. -/
lemma L9_scheffe {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (F : ι → ℝ → ℝ) (f : ℝ → ℝ)
    (hF0 : ∀ i, ∀ x, 0 ≤ F i x) (hf0 : ∀ x, 0 ≤ f x) (hFi : ∀ᶠ i in l, Integrable (F i)) (hf : Integrable f)
    (hlim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hint : Tendsto (fun i => ∫ x, F i x) l (𝓝 (∫ x, f x))) :
    Tendsto (fun i => ∫ x, |F i x - f x|) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ∫ x, max (f x - F i x) 0) l (𝓝 (∫ _x : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => f x) ?_ ?_ hf ?_
    · filter_upwards [hFi] with i hi
      exact (hf.sub hi).pos_part.aestronglyMeasurable
    · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      have := hF0 i x
      have hfx : 0 ≤ f x := hf0 x
      exact max_le (by linarith) hfx
    · refine Eventually.of_forall fun x => ?_
      have := ((tendsto_const_nhds (x := f x)).sub (hlim x)).max
        (tendsto_const_nhds (x := (0:ℝ)))
      simpa using this
  rw [integral_zero] at h1
  have h2 : Tendsto (fun i => ((∫ x, F i x) - (∫ x, f x)) + 2 * ∫ x, max (f x - F i x) 0) l
      (𝓝 (((∫ x, f x) - (∫ x, f x)) + 2 * 0)) :=
    (hint.sub (tendsto_const_nhds (x := ∫ x, f x))).add (h1.const_mul 2)
  rw [sub_self, mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hFi] with i hi
  have hp : Integrable (fun x => max (f x - F i x) 0) := (hf.sub hi).pos_part
  rw [← integral_sub hi hf, ← integral_const_mul, ← integral_add (f := fun a => F i a - f a) (hi.sub hf) (hp.const_mul 2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rcases le_total (F i x) (f x) with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring

/-- `L¹` continuity of dilations of a continuous nonnegative integrable function. -/
lemma L9_dil {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hg : Integrable g)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun μ => ∫ x, |g (μ * x) - g (lam * x)|) (𝓝 lam) (𝓝 0) := by
  refine L9_scheffe (fun μ x => g (μ * x)) (fun x => g (lam * x)) (fun _ _ => hg0 _) (fun _ => hg0 _) ?_
    (hg.comp_mul_left' hlam.ne') ?_ ?_
  · filter_upwards [eventually_ne_nhds hlam.ne'] with μ hμ
    exact hg.comp_mul_left' hμ
  · intro x
    exact (hgc.tendsto _).comp (tendsto_id.mul_const x)
  · have hc : ∀ μ : ℝ, ∫ x, g (μ * x) = |μ⁻¹| * ∫ y, g y := fun μ => by
      rw [Measure.integral_comp_mul_left (fun y => g y) μ, smul_eq_mul]
    simp only [hc]
    exact ((continuous_abs.tendsto _).comp (tendsto_inv₀ hlam.ne')).mul_const _

/-- The derivative kernel `k_μ(x) = ϕ(μx) + μxϕ'(μx)`. -/
lemma L9_K_cont {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Continuous (fun p : ℝ × ℝ => ϕ (p.1 * p.2) + p.1 * p.2 * deriv ϕ (p.1 * p.2)) := by
  have h1 := hϕ.1.continuous
  have h2 := L9_cont_deriv hϕ
  fun_prop

lemma L9_part14 {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (fun μ => eLpNorm
        (fun x => (ϕ (μ * x) + μ * x * deriv ϕ (μ * x)) -
          (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 volume)
      (𝓝 lam) (𝓝 0) := by
  set m : ℝ → ℝ := fun y => -(y * deriv ϕ y) with hm
  have hmc : Continuous m := (L9_g_cont hϕ).neg
  have hm0 : ∀ y, 0 ≤ m y := fun y => by simp only [hm]; linarith [L9_mul_deriv_nonpos hϕ y]
  have hmi : Integrable m := (L9_g_integrable hϕ).neg
  have hA := L9_dil hϕ.1.continuous hϕ.2.1 hϕ.2.2.1 hlam
  have hB := L9_dil hmc hm0 hmi hlam
  have hS : Tendsto (fun μ => ENNReal.ofReal (∫ x, |ϕ (μ * x) - ϕ (lam * x)|) +
      ENNReal.ofReal (∫ x, |m (μ * x) - m (lam * x)|)) (𝓝 lam) (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal hA).add (ENNReal.tendsto_ofReal hB)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ne_nhds hlam.ne'] with μ hμ
  rw [eLpNorm_one_eq_lintegral_enorm]
  have i1 : Integrable (fun x => ϕ (μ * x) - ϕ (lam * x)) :=
    (hϕ.2.2.1.comp_mul_left' hμ).sub (hϕ.2.2.1.comp_mul_left' hlam.ne')
  have i2 : Integrable (fun x => m (μ * x) - m (lam * x)) :=
    (hmi.comp_mul_left' hμ).sub (hmi.comp_mul_left' hlam.ne')
  have e1 := ofReal_integral_norm_eq_lintegral_enorm i1
  have e2 := ofReal_integral_norm_eq_lintegral_enorm i2
  simp only [Real.norm_eq_abs] at e1 e2
  rw [e1, e2, ← lintegral_add_left]
  · refine lintegral_mono fun x => ?_
    have : (ϕ (μ * x) + μ * x * deriv ϕ (μ * x)) - (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))
        = (ϕ (μ * x) - ϕ (lam * x)) - (m (μ * x) - m (lam * x)) := by
      simp only [hm]; ring
    rw [this]
    exact enorm_sub_le
  · exact ((hϕ.1.continuous.comp (continuous_const.mul continuous_id)).sub
      (hϕ.1.continuous.comp (continuous_const.mul continuous_id))).measurable.enorm

lemma L9_part13 {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (fun h => eLpNorm
        (fun x => (sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h -
          (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 volume)
      (𝓝[≠] 0) (𝓝 0) := by
  set K : ℝ → ℝ → ℝ := fun μ x => ϕ (μ * x) + μ * x * deriv ϕ (μ * x) with hK
  have hKc : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := L9_K_cont hϕ
  have hKc1 : ∀ x, Continuous (fun μ => K μ x) := fun x =>
    hKc.comp (continuous_id.prodMk continuous_const)
  have h14 := L9_part14 hϕ hlam
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hev := (ENNReal.tendsto_nhds_zero.1 h14) ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff.1 hev
  have hball : ∀ᶠ h in 𝓝[≠] (0:ℝ), h ≠ 0 ∧ |h| < δ := by
    refine (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with h hh
    simpa [Real.dist_eq] using hh
  filter_upwards [hball] with h ⟨hh0, hhδ⟩
  -- pointwise representation
  have hpt : ∀ x, (sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h - K lam x
      = h⁻¹ * ∫ μ in lam..lam + h, (K μ x - K lam x) := by
    intro x
    have hftc : ∫ μ in lam..lam + h, K μ x = (lam + h) * ϕ ((lam + h) * x) - lam * ϕ (lam * x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ν => ν * ϕ (ν * x)) (fun ν _ => by
          have hd : Differentiable ℝ ϕ := L9_diff hϕ
          have h1 : HasDerivAt (fun ν => ϕ (ν * x)) (deriv ϕ (ν * x) * x) ν :=
            (hd (ν * x)).hasDerivAt.comp ν (hasDerivAt_mul_const x)
          exact ((hasDerivAt_id' ν).mul h1).congr_deriv (by simp only [hK]; ring))
        ((hKc1 x).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub ((hKc1 x).intervalIntegrable _ _)
      intervalIntegrable_const, hftc, intervalIntegral.integral_const, smul_eq_mul]
    simp only [sigDens, sub_zero]
    field_simp
    ring
  have hptb : ∀ x, ‖(sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h - K lam x‖ₑ
      ≤ ‖h⁻¹‖ₑ * ∫⁻ μ in uIoc lam (lam + h), ‖K μ x - K lam x‖ₑ := by
    intro x
    rw [hpt x, enorm_mul]
    gcongr
    rw [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc,
      ofReal_norm]
    exact enorm_integral_le_lintegral_enorm _
  have hmeas : AEMeasurable (Function.uncurry fun (x μ : ℝ) => ‖K μ x - K lam x‖ₑ)
      (volume.prod (volume.restrict (uIoc lam (lam + h)))) := by
    refine Measurable.aemeasurable ?_
    have : Continuous (Function.uncurry fun (x μ : ℝ) => K μ x - K lam x) := by
      have h3 : Continuous (fun p : ℝ × ℝ => K p.2 p.1) :=
        hKc.comp (continuous_snd.prodMk continuous_fst)
      have h4 : Continuous (fun p : ℝ × ℝ => K lam p.1) :=
        hKc.comp (continuous_const.prodMk continuous_fst)
      exact h3.sub h4
    exact this.measurable.enorm
  have hsub : ∀ μ ∈ uIoc lam (lam + h), ∫⁻ x, ‖K μ x - K lam x‖ₑ ≤ ε := by
    intro μ hμ
    have hμ' : μ ∈ uIcc lam (lam + h) := uIoc_subset_uIcc hμ
    have h1 := abs_sub_left_of_mem_uIcc hμ'
    have h2 : dist μ lam < δ := by
      rw [Real.dist_eq]; simp only [add_sub_cancel_left] at h1; linarith
    have := hδε h2
    rw [eLpNorm_one_eq_lintegral_enorm] at this
    exact this
  calc eLpNorm (fun x => (sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h -
          (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 volume
      = ∫⁻ x, ‖(sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h - K lam x‖ₑ := by
        rw [eLpNorm_one_eq_lintegral_enorm]
    _ ≤ ∫⁻ x, ‖h⁻¹‖ₑ * ∫⁻ μ in uIoc lam (lam + h), ‖K μ x - K lam x‖ₑ := lintegral_mono hptb
    _ = ‖h⁻¹‖ₑ * ∫⁻ x, ∫⁻ μ in uIoc lam (lam + h), ‖K μ x - K lam x‖ₑ :=
        lintegral_const_mul' _ _ enorm_ne_top
    _ = ‖h⁻¹‖ₑ * ∫⁻ μ in uIoc lam (lam + h), ∫⁻ x, ‖K μ x - K lam x‖ₑ := by
        rw [lintegral_lintegral_swap hmeas]
    _ ≤ ‖h⁻¹‖ₑ * ∫⁻ _μ in uIoc lam (lam + h), ε := by
        exact mul_le_mul_right (setLIntegral_mono' measurableSet_uIoc hsub) _
    _ = ε := by
        rw [setLIntegral_const, Real.volume_uIoc, add_sub_cancel_left, Real.enorm_eq_ofReal_abs,
          mul_comm ε, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
          inv_mul_cancel₀ hh0, abs_one, ENNReal.ofReal_one, one_mul]

lemma L9_sig_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x => sigDens ϕ x 0 lam) := by
  unfold sigDens
  simp only [sub_zero]
  exact ((hϕ.2.2.1).comp_mul_left' hlam.ne').const_mul lam

lemma L9_sig_integral {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, sigDens ϕ x 0 lam = 1 := by
  unfold sigDens
  simp only [sub_zero]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ϕ x) lam, hϕ.2.2.2.1, smul_eq_mul,
    mul_one, abs_of_pos (inv_pos.mpr hlam)]
  field_simp

lemma L9_part2 {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (t : ℝ → ℝ) (ht : Measurable t)
    (hM : ∃ M, ∀ x, |t x| ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun μ => Ehat ϕ μ t)
      (∫ x, t x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) lam := by
  obtain ⟨M, hM⟩ := hM
  set K : ℝ → ℝ := fun x => ϕ (lam * x) + lam * x * deriv ϕ (lam * x) with hK
  have hKi : Integrable K := by
    have := (L9_g_integrable hϕ).comp_mul_left' hlam.ne'
    exact (hϕ.2.2.1.comp_mul_left' hlam.ne').add this
  have hbdd : ∀ {g : ℝ → ℝ}, Integrable g → Integrable (fun x => t x * g x) := fun hg =>
    hg.bdd_mul (c := M) ht.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_edist_tendsto_0]
  have h13 := L9_part13 hϕ hlam
  have hT : Tendsto (fun h => ENNReal.ofReal M * eLpNorm
        (fun x => (sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h - K x) 1 volume)
      (𝓝[≠] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul h13 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal M)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => bot_le) ?_
  have hpos : ∀ᶠ h in 𝓝[≠] (0:ℝ), 0 < lam + h := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have : Tendsto (fun h : ℝ => lam + h) (𝓝 0) (𝓝 (lam + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.eventually (lt_mem_nhds hlam)
  filter_upwards [hpos] with h hh
  have hE1 : Ehat ϕ (lam + h) t = ∫ x, t x * sigDens ϕ x 0 (lam + h) := by
    simp only [Ehat, if_pos hh, reportPayoff, sub_zero]
  have hE0 : Ehat ϕ lam t = ∫ x, t x * sigDens ϕ x 0 lam := by
    simp only [Ehat, if_pos hlam, reportPayoff, sub_zero]
  have i1 := hbdd (L9_sig_integrable hϕ hh)
  have i0 := hbdd (L9_sig_integrable hϕ hlam)
  have iK := hbdd hKi
  have heq : h⁻¹ • (Ehat ϕ (lam + h) t - Ehat ϕ lam t) - ∫ x, t x * K x
      = ∫ x, t x * ((sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h - K x) := by
    rw [hE1, hE0, ← integral_sub i1 i0, smul_eq_mul, ← integral_const_mul,
      ← integral_sub (f := fun a => h⁻¹ * (t a * sigDens ϕ a 0 (lam + h) - t a * sigDens ϕ a 0 lam))
        (by exact (i1.sub i0).const_mul _) iK]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    field_simp
  rw [edist_eq_enorm_sub, heq, eLpNorm_one_eq_lintegral_enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [enorm_mul]
  gcongr
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hM x)

lemma L9_payoff_bound {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) (htR : ∀ y, R < |y| → t y ≤ ε)
    {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    reportPayoff ϕ lam t b ≤ ε + 2 * R * (lam * ϕ 0) := by
  unfold reportPayoff
  set S := Icc (b - R) (b + R) with hS
  have hsig0 : ∀ x, 0 ≤ sigDens ϕ x 0 lam := fun x => mul_nonneg hlam.le (hϕ.2.1 _)
  have hsigle : ∀ x, sigDens ϕ x 0 lam ≤ lam * ϕ 0 := fun x =>
    mul_le_mul_of_nonneg_left (L9_phi_le_zero hϕ _) hlam.le
  have iS : Integrable (S.indicator (fun _ => lam * ϕ 0)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have iR : Integrable (fun x => ε * sigDens ϕ x 0 lam + S.indicator (fun _ => lam * ϕ 0) x) :=
    ((L9_sig_integrable hϕ hlam).const_mul ε).add iS
  have hle : (∫ x, t (x - b) * sigDens ϕ x 0 lam) ≤
      ∫ x, (ε * sigDens ϕ x 0 lam + S.indicator (fun _ => lam * ϕ 0) x) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (ht.2.1 _).1 (hsig0 x)) iR (Eventually.of_forall fun x => ?_)
    simp only
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have h1 : t (x - b) * sigDens ϕ x 0 lam ≤ 1 * sigDens ϕ x 0 lam :=
        mul_le_mul_of_nonneg_right (ht.2.1 _).2 (hsig0 x)
      have h2 := hsigle x
      have h3 := mul_nonneg hε (hsig0 x)
      linarith
    · rw [indicator_of_notMem hx]
      have hxR : R < |x - b| := by
        rw [hS, mem_Icc, not_and_or] at hx
        rcases hx with hx | hx
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_right (htR _ hxR) (hsig0 x)
      linarith
  refine hle.trans (le_of_eq ?_)
  rw [integral_add ((L9_sig_integrable hϕ hlam).const_mul ε) iS, integral_const_mul,
    L9_sig_integral hϕ hlam, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

lemma L9_part3 {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (t : ℝ → ℝ) (ht : IsAdmissible t) :
    Tendsto (fun lam => E ϕ lam t) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    simp only [E, if_pos hlam]
    refine lt_of_lt_of_le ha (Real.sSup_nonneg ?_)
    rintro _ ⟨b, rfl⟩
    unfold reportPayoff
    exact integral_nonneg fun x => mul_nonneg (ht.2.1 _).1 (mul_nonneg hlam.le (hϕ.2.1 _))
  · intro a ha
    have hev : ∀ᶠ y in cocompact ℝ, t y < a / 2 := ht.2.2.eventually (gt_mem_nhds (by linarith))
    obtain ⟨C, hC, hCs⟩ := mem_cocompact.1 hev
    obtain ⟨R0, hR0⟩ := hC.isBounded.subset_closedBall 0
    set R := max R0 0 with hR
    have hR0' : 0 ≤ R := le_max_right _ _
    have htR : ∀ y, R < |y| → t y ≤ a / 2 := by
      intro y hy
      have hyC : y ∉ C := by
        intro hyC
        have := hR0 hyC
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        have : R0 ≤ R := le_max_left _ _
        linarith
      exact (hCs hyC).le
    set c := 2 * R * ϕ 0 + 1 with hc
    have hcpos : 0 < c := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR0') (hϕ.2.1 0)
      linarith
    have hδ : 0 < a / (2 * c) := div_pos ha (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hδ] with lam ⟨hlam, hlamδ⟩
    simp only [E, if_pos hlam]
    have hb : ∀ b, reportPayoff ϕ lam t b ≤ a / 2 + 2 * R * (lam * ϕ 0) :=
      L9_payoff_bound hϕ ht (by linarith) hR0' htR hlam
    have hsup : sSup (range fun b => reportPayoff ϕ lam t b) ≤ a / 2 + 2 * R * (lam * ϕ 0) := by
      refine Real.sSup_le ?_ ?_
      · rintro _ ⟨b, rfl⟩; exact hb b
      · have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR0')
          (mul_nonneg hlam.le (hϕ.2.1 0))
        linarith
    have h1 : 2 * R * (lam * ϕ 0) ≤ lam * c := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR0') (hϕ.2.1 0)
      rw [hc]; nlinarith
    have h2 : lam * c < a / 2 := by
      rw [lt_div_iff₀ (by linarith)] at hlamδ
      linarith
    linarith

theorem L9_main (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (∀ lam : ℝ, 0 < lam →
      (∀ x, HasDerivAt (fun μ => sigDens ϕ x 0 μ) (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) lam) ∧
      MeasureTheory.Integrable (fun x => ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) ∧
      Filter.Tendsto
        (fun h => MeasureTheory.eLpNorm
          (fun x => (sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h -
            (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 MeasureTheory.volume)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
      Filter.Tendsto
        (fun μ => MeasureTheory.eLpNorm
          (fun x => (ϕ (μ * x) + μ * x * deriv ϕ (μ * x)) -
            (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 MeasureTheory.volume)
        (nhds lam) (nhds 0)) ∧
    (∀ t : ℝ → ℝ, Measurable t → (∃ M, ∀ x, |t x| ≤ M) → ∀ lam : ℝ, 0 < lam →
      HasDerivAt (fun μ => Ehat ϕ μ t)
        (∫ x, t x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) lam) ∧
    (∀ t : ℝ → ℝ, IsAdmissible t →
      Filter.Tendsto (fun lam => E ϕ lam t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  refine ⟨fun lam hlam => ⟨fun x => ?_, ?_, L9_part13 hϕ hlam, L9_part14 hϕ hlam⟩,
    fun t ht hM lam hlam => L9_part2 hϕ t ht hM hlam, fun t ht => L9_part3 hϕ t ht⟩
  · have hd : Differentiable ℝ ϕ := L9_diff hϕ
    have h1 : HasDerivAt (fun ν => ϕ (ν * x)) (deriv ϕ (lam * x) * x) lam :=
      (hd (lam * x)).hasDerivAt.comp lam (hasDerivAt_mul_const x)
    have h2 := ((hasDerivAt_id' lam).mul h1).congr_deriv
      (show 1 * ϕ (lam * x) + lam * (deriv ϕ (lam * x) * x) =
        ϕ (lam * x) + lam * x * deriv ϕ (lam * x) by ring)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun μ => ?_)
    simp [sigDens]
  · exact (hϕ.2.2.1.comp_mul_left' hlam.ne').add ((L9_g_integrable hϕ).comp_mul_left' hlam.ne')

end L9
end IncentInfoAcq

open IncentInfoAcq in
theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (∀ lam : ℝ, 0 < lam →
      (∀ x, HasDerivAt (fun μ => sigDens ϕ x 0 μ) (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) lam) ∧
      MeasureTheory.Integrable (fun x => ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) ∧
      Filter.Tendsto
        (fun h => MeasureTheory.eLpNorm
          (fun x => (sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h -
            (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 MeasureTheory.volume)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
      Filter.Tendsto
        (fun μ => MeasureTheory.eLpNorm
          (fun x => (ϕ (μ * x) + μ * x * deriv ϕ (μ * x)) -
            (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 MeasureTheory.volume)
        (nhds lam) (nhds 0)) ∧
    (∀ t : ℝ → ℝ, Measurable t → (∃ M, ∀ x, |t x| ≤ M) → ∀ lam : ℝ, 0 < lam →
      HasDerivAt (fun μ => Ehat ϕ μ t)
        (∫ x, t x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) lam) ∧
    (∀ t : ℝ → ℝ, IsAdmissible t →
      Filter.Tendsto (fun lam => E ϕ lam t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :=
  IncentInfoAcq.L9.L9_main ϕ hϕ
