-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_uniform_capped_transition_generator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:28:02.872418+00:00
-- url     : https://prove2.me/submissions/2fbd1ec4-2516-4b06-89e6-541443f6aaf2

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_40.hex_43.Thm_AvramDividend_Classical_avram_locmoll_capped_exponential_remainder
import Theorems.hex_d4.hex_36.Thm_AvramDividend_Classical_avram_locmoll_quadratic_weighted_continuous_test
import Theorems.hex_e7.hex_09.Thm_AvramDividend_Classical_avram_locmoll_quadratic_source_integrable
import Theorems.hex_61.hex_a7.Thm_AvramDividend_Classical_avram_locmoll_quadratic_jump_integrable
import Theorems.hex_4a.hex_3d.Thm_AvramDividend_Classical_avram_locmoll_quadratic_weighted_smalltime
import Theorems.hex_20.hex_c8.Thm_AvramDividend_Classical_levy_transition_exponential_right_generator
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Theorems.hex_ce.hex_ee.Thm_AvramDividend_Classical_generatorIntegrand_exp_mul
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_56.hex_1c.Thm_AvramDividend_Classical_avram_locmoll_compact_eventual_equicontinuity_uniform
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Combine weighted convergence with the uniform exponential Taylor remainder. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0) :
    let f : ℝ → ℝ := fun y => g (min y (R+1))
    ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ y ∈ Icc δ R,
      |Real.exp (-(q*h)) * (∫ ω, f (y + X.X h.toNNReal ω) ∂P) -
        g y - h*(X.generator g y - q*g y)| ≤ h*ε := by
  classical
  intro f
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨H,M,hM,hH,hHb,hHu,hH1,hHeq⟩ :=
    avram_locmoll_capped_exponential_remainder δ R hδ hδR g hg hZero
  let l := 𝓝[>] (0 : ℝ)
  let V (h : ℝ) (ω : Ω) := Real.exp (X.X h.toNNReal ω)
  let W (h : ℝ) (ω : Ω) := (V h ω-1)^2
  let A (h : ℝ) := ((∫ ω, V h ω ∂P)-1)/h
  let C (h : ℝ) := (∫ ω, W h ω ∂P)/h
  let B (h y : ℝ) := (∫ ω, W h ω * H y (V h ω) ∂P)/h
  let J (y : ℝ) := ∫ z in Iio (0 : ℝ), (Real.exp z-1)^2 * H y (Real.exp z) ∂X.ν
  let E (h : ℝ) := Real.exp (-(q*h))
  let D (h : ℝ) := (E h-1)/h
  let F (h y : ℝ) := E h*(deriv g y*A h+B h y)+D h*g y
  have hV (h : ℝ) : Measurable (V h) :=
    Real.measurable_exp.comp ((X.adapted _).mono (𝓕.le _) le_rfl)
  have hVi (h : ℝ) : Integrable (V h) P := by
    simpa [V] using (X.laplace h.toNNReal 1 zero_le_one).1
  have hWi (h : ℝ) : Integrable (W h) P := by
    simpa [W,V] using avram_locmoll_quadratic_source_integrable X h.toNNReal 0 le_rfl
  have hBi (h y : ℝ) (hy : y ∈ Icc δ R) :
      Integrable (fun ω => W h ω * H y (V h ω)) P := by
    apply ((hWi h).const_mul M).mono'
    · exact ((hWi h).aestronglyMeasurable.mul
        ((hH y hy).measurable.comp (hV h)).aestronglyMeasurable)
    · filter_upwards with ω
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left
        (hHb y hy (V h ω) (Real.exp_pos _).le) (sq_nonneg (V h ω-1))
  have hA : Tendsto A l (𝓝 (X.ψ 1)) := by
    have ht := levy_transition_exponential_right_generator X 1 0 zero_le_one
    rw [generator_exp_eq_psi X 1 0] at ht
    simpa [A,V,l,div_eq_mul_inv,mul_comm] using ht
  let c0 := X.σ^2 + ∫ z in Iio (0 : ℝ), (Real.exp z-1)^2 ∂X.ν
  have hC : Tendsto C l (𝓝 c0) := by
    simpa [C,W,V,l,c0] using avram_locmoll_quadratic_weighted_smalltime X 0 1 le_rfl zero_le_one
  have hE : Tendsto E l (𝓝 1) := by
    have hc : Continuous E := by fun_prop
    simpa [E,l] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hD : Tendsto D l (𝓝 (-q)) := by
    have hd : HasDerivAt E (-q) 0 := by
      simpa [E] using ((hasDerivAt_id (0 : ℝ)).const_mul q).neg.exp
    simpa [D,E,l,div_eq_mul_inv,mul_comm,smul_eq_mul] using hd.tendsto_slope_zero_right
  have hJint (y : ℝ) (hy : y ∈ Icc δ R) :
      IntegrableOn (fun z => (Real.exp z-1)^2 * H y (Real.exp z))
        (Iio (0 : ℝ)) X.ν := by
    have hi : IntegrableOn (fun z : ℝ => (Real.exp z-1)^2) (Iio 0) X.ν := by
      simpa using avram_locmoll_quadratic_jump_integrable X 0 le_rfl
    apply (hi.const_mul M).mono'
    · exact (hi.aestronglyMeasurable.mul
        ((hH y hy).measurable.comp Real.measurable_exp).aestronglyMeasurable)
    · filter_upwards with z
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left
        (hHb y hy (Real.exp z) (Real.exp_pos _).le) (sq_nonneg (Real.exp z-1))
  let k (z : ℝ) := Real.exp z-1-z*(Ioo (-1 : ℝ) 1).indicator 1 z
  have hki : IntegrableOn k (Iio 0) X.ν := by
    have hmin_meas : AEStronglyMeasurable (fun y : ℝ => min 1 (y^2)) X.ν := by fun_prop
    have hmin_nonneg : 0 ≤ᵐ[X.ν] (fun y : ℝ => min 1 (y^2)) := by
      filter_upwards with y; positivity
    have hmin : Integrable (fun y : ℝ => min 1 (y^2)) X.ν :=
      (lintegral_ofReal_ne_top_iff_integrable hmin_meas hmin_nonneg).mp (ne_of_lt X.ν_integrable)
    have hi := levy_exponential_generatorIntegrable_of_moment X 1 0 zero_le_one
      (hmin.mono_measure Measure.restrict_le_self)
    unfold SpectrallyNegativeLevy.GeneratorIntegrable at hi
    refine hi.congr (Eventually.of_forall ?_)
    intro z
    rw [generatorIntegrand_exp_mul 1 0 z]
    simp [k]
  have hgen (y : ℝ) (hy : y ∈ Icc δ R) :
      X.generator g y = deriv g y * X.ψ 1 + X.σ^2 * H y 1 + J y := by
    have hEq : (fun z => SpectrallyNegativeLevy.generatorIntegrand g y z) =ᵐ[
        X.ν.restrict (Iio 0)] (fun z => deriv g y*k z+(Real.exp z-1)^2*H y (Real.exp z)) := by
      filter_upwards [MeasureTheory.self_mem_ae_restrict (μ := X.ν) measurableSet_Iio] with z hz
      have hz' : z < 0 := hz
      have he := hHeq y hy z
      rw [min_eq_left (by linarith [hy.2] : y+z ≤ R+1)] at he
      unfold SpectrallyNegativeLevy.generatorIntegrand
      dsimp [k]
      rw [he]
      ring
    have hInt : (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand g y z ∂X.ν) =
        deriv g y*(∫ z in Iio (0 : ℝ), k z ∂X.ν)+J y := by
      rw [integral_congr_ae hEq,integral_add (hki.const_mul _) (hJint y hy),integral_const_mul]
    change X.σ^2/2*iteratedDeriv 2 g y+X.c*deriv g y+
        (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand g y z ∂X.ν) = _
    rw [hInt,hH1 y hy]
    change _ = deriv g y * (X.c*1+X.σ^2*1^2/2+
        (∫ z in Iio (0 : ℝ), (Real.exp (1*z)-1-1*z*(Ioo (-1 : ℝ) 1).indicator 1 z) ∂X.ν))+
        X.σ^2*((iteratedDeriv 2 g y-deriv g y)/2)+J y
    simp only [one_mul,one_pow,mul_one]
    change _ = deriv g y*(X.c+X.σ^2/2+(∫ z in Iio (0 : ℝ), k z ∂X.ν))+
      X.σ^2*((iteratedDeriv 2 g y-deriv g y)/2)+J y
    ring
  have hp (y : ℝ) (hy : y ∈ Icc δ R) :
      Tendsto (fun h => F h y) l (𝓝 (X.generator g y-q*g y)) := by
    have hB := avram_locmoll_quadratic_weighted_continuous_test X (H y) (hH y hy) M (hHb y hy)
    change Tendsto (fun h => B h y) l (𝓝 (X.σ^2*H y 1+J y)) at hB
    have ht := (hE.mul ((hA.const_mul (deriv g y)).add hB)).add (hD.mul_const (g y))
    convert ht using 1
    rw [hgen y hy]
    ring
  have hbound : ∀ᶠ h in l, 0 < h ∧ |A h| ≤ |X.ψ 1|+1 ∧
      |C h| ≤ |c0|+1 ∧ |D h| ≤ |q|+1 := by
    filter_upwards [self_mem_nhdsWithin, hA.abs.eventually (gt_mem_nhds (lt_add_one _)),
      hC.abs.eventually (gt_mem_nhds (lt_add_one _)),
      hD.abs.eventually (gt_mem_nhds (lt_add_one _))] with h hh ha hc hd
    exact ⟨hh,ha.le,hc.le,by simpa using hd.le⟩
  have hBdiff (h y x η : ℝ) (hh : 0 < h)
      (hy : y ∈ Icc δ R) (hx : x ∈ Icc δ R)
      (hη : ∀ z ≥ 0, |H y z-H x z| ≤ η) : |B h y-B h x| ≤ C h*η := by
    dsimp [B,C]
    rw [← sub_div, ← integral_sub (hBi h y hy) (hBi h x hx),abs_div,abs_of_pos hh]
    rw [show ((∫ ω, W h ω ∂P)/h)*η = (η*(∫ ω, W h ω ∂P))/h by ring]
    apply (div_le_div_iff_of_pos_right hh).2
    rw [← integral_const_mul]
    change ‖∫ a, W h a * H y (V h a) - W h a * H x (V h a) ∂P‖ ≤ _
    apply (norm_integral_le_of_norm_le (g := fun ω => η * W h ω) ((hWi h).const_mul η) ?_)
    filter_upwards with ω
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left
      (hη (V h ω) (Real.exp_pos _).le) (sq_nonneg (V h ω-1))
  have hEqc : ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ᶠ h in l,
      ∀ y ∈ Icc δ R, ∀ x ∈ Icc δ R, dist y x < d → |F h y-F h x| < ε := by
    intro ε hε
    let K := |X.ψ 1|+|c0|+|q|+3
    have hK : 0 < K := by dsimp [K]; positivity
    let η := ε/(4*K)
    have hη : 0 < η := div_pos hε (by positivity)
    have h1 : UniformContinuousOn (deriv g) (Icc δ R) := isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.continuous_deriv (by norm_num)).continuousOn
    have h0 : UniformContinuousOn g (Icc δ R) := isCompact_Icc.uniformContinuousOn_of_continuous hg.continuous.continuousOn
    obtain ⟨d1,hd1,hd1p⟩ := Metric.uniformContinuousOn_iff.mp h1 η hη
    obtain ⟨d0,hd0,hd0p⟩ := Metric.uniformContinuousOn_iff.mp h0 η hη
    obtain ⟨d2,hd2,hd2p⟩ := hHu η hη
    refine ⟨min d0 (min d1 d2), by positivity, ?_⟩
    filter_upwards [hbound] with h hh
    intro y hy x hx hdist
    have h0' := hd0p y hy x hx (lt_of_lt_of_le hdist (min_le_left _ _))
    have h1' := hd1p y hy x hx
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2' := hd2p y hy x hx
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hBd := hBdiff h y x η hh.1 hy hx h2'
    have hE0 : 0 ≤ E h := Real.exp_nonneg _
    have hE1 : E h ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le hh.1.le))
    have hcpos : 0 ≤ C h := div_nonneg (integral_nonneg fun ω => sq_nonneg _) hh.1.le
    have hAk : |A h| ≤ K := by
      dsimp [K]
      linarith [hh.2.1,abs_nonneg c0,abs_nonneg q]
    have hCc : C h ≤ |c0|+1 := (le_abs_self _).trans hh.2.2.1
    have hCk : C h ≤ K := by
      dsimp [K]
      linarith [hCc,abs_nonneg (X.ψ 1),abs_nonneg q]
    have hDk : |D h| ≤ K := by
      dsimp [K]
      linarith [hh.2.2.2,abs_nonneg (X.ψ 1),abs_nonneg c0]
    rw [Real.dist_eq] at h0' h1'
    have hrew : F h y-F h x = E h*((deriv g y-deriv g x)*A h+(B h y-B h x))+
        D h*(g y-g x) := by dsimp [F]; ring
    rw [hrew]
    have hinner : |(deriv g y-deriv g x)*A h+(B h y-B h x)| ≤ 2*η*K := by
      have hprod : |(deriv g y-deriv g x)*A h| ≤ η*K := by
        rw [abs_mul]
        exact mul_le_mul h1'.le hAk (abs_nonneg _) hη.le
      have hb' : |B h y-B h x| ≤ η*K := by
        calc
          _ ≤ C h*η := hBd
          _ ≤ K*η := mul_le_mul_of_nonneg_right hCk hη.le
          _ = η*K := by ring
      linarith [abs_add_le ((deriv g y-deriv g x)*A h) (B h y-B h x)]
    have houter : |E h*((deriv g y-deriv g x)*A h+(B h y-B h x))| ≤ 2*η*K := by
      rw [abs_mul,abs_of_nonneg hE0]
      calc
        _ ≤ 1*(2*η*K) := mul_le_mul hE1 hinner (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hlast : |D h*(g y-g x)| ≤ η*K := by
      rw [abs_mul,mul_comm]
      exact mul_le_mul h0'.le hDk (abs_nonneg _) hη.le
    have hsum := abs_add_le (E h*((deriv g y-deriv g x)*A h+(B h y-B h x)))
      (D h*(g y-g x))
    have hηK : η*K = ε/4 := by dsimp [η]; field_simp [hK.ne']
    linarith
  intro ε hε
  have hU := avram_locmoll_compact_eventual_equicontinuity_uniform l (Icc δ R) isCompact_Icc
    F (fun y => X.generator g y-q*g y)
    (avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ hδR q) hp hEqc ε hε
  filter_upwards [hU,self_mem_nhdsWithin] with h hh hpos
  intro y hy
  have hhpos : 0 < h := hpos
  have hlin : Integrable (fun ω => deriv g y*(V h ω-1)) P :=
    ((hVi h).sub (integrable_const _)).const_mul _
  have hpay : (∫ ω, f (y+X.X h.toNNReal ω) ∂P) =
      g y+deriv g y*((∫ ω, V h ω ∂P)-1)+(∫ ω, W h ω*H y (V h ω) ∂P) := by
    have heq : (fun ω => f (y+X.X h.toNNReal ω)) =
        (fun ω => g y+deriv g y*(V h ω-1)+W h ω*H y (V h ω)) := by
      funext ω; exact hHeq y hy _
    have hadd : Integrable (fun ω => g y+deriv g y*(V h ω-1)) P :=
      (integrable_const (g y)).add hlin
    rw [heq, integral_add hadd (hBi h y hy),
      integral_add (integrable_const (g y)) hlin, integral_const_mul,
      integral_sub (hVi h) (integrable_const (1 : ℝ))]
    simp
  have hrew : E h*(∫ ω, f (y+X.X h.toNNReal ω) ∂P)-g y =
      h*F h y := by
    rw [hpay]
    dsimp [F,A,B,D]
    field_simp
    <;> ring
  change |E h*(∫ ω, f (y+X.X h.toNNReal ω) ∂P)-g y-h*(X.generator g y-q*g y)| ≤ h*ε
  rw [hrew,← mul_sub,abs_mul,abs_of_pos hhpos]
  exact mul_le_mul_of_nonneg_left (hh y hy).le hhpos.le
