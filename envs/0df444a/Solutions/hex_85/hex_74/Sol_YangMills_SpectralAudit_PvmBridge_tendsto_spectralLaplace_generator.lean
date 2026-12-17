-- Prove2me | solution 1 for YangMills.SpectralAudit.PvmBridge.tendsto_spectralLaplace_generator
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:09:00.406487+00:00
-- url     : https://prove2.me/submissions/6ed642d6-9f77-49b0-bff9-7133c8756d3e

import Definitions.hex_71.hex_44.Def_YangMillsPvmLaplaceGenerator_Defs
import Definitions.hex_64.hex_07.Def_Spectral_PVM_Unbounded
import Definitions.hex_26.hex_ac.Def_SpectralLaplaceCore_Defs
import Theorems.hex_70.hex_4d.Thm_YangMills_SpectralAudit_PvmBridge_unboundedIntegral_eq_of_ae_eq
import Theorems.hex_7a.hex_69.Thm_PVM_ofReal_norm_sq_integral_sub_unboundedIntegral
import Theorems.hex_cc.hex_22.Thm_PVM_integral_sub
import Theorems.hex_66.hex_07.Thm_PVM_integral_mul
import Theorems.hex_8d.hex_45.Thm_PVM_simpleIntegral_const
import Theorems.hex_8d.hex_45.Thm_PVM_simpleIntegral_const

open MeasureTheory Set Filter Function Topology
open YangMills.SpectralAudit YangMills.SpectralAudit.PvmBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Norm-square convergence to zero in `ENNReal.ofReal` implies convergence in
any normed space.  This makes the PVM's exact squared-error identity directly
usable for strong operator convergence. -/
private theorem tendsto_of_tendsto_ofReal_norm_sq_sub_zero
    {ι : Type*} {l : Filter ι} {u : ι → E} {y : E}
    (h : Tendsto (fun i => ENNReal.ofReal (‖u i - y‖ ^ 2)) l (𝓝 0)) :
    Tendsto u l (𝓝 y) := by
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hsq : Tendsto (fun i => ‖u i - y‖ ^ 2) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_zero] using hreal
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using hnorm

/-- Two nonnegative-time cutoff Laplace kernels differ by at most two. -/
private theorem norm_nonnegativeLaplaceKernel_sub_le_two
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ) :
    ‖nonnegativeLaplaceKernel s r - nonnegativeLaplaceKernel t r‖ ≤ 2 := by
  calc
    _ ≤ ‖nonnegativeLaplaceKernel s r‖ + ‖nonnegativeLaplaceKernel t r‖ :=
      norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add
      (norm_nonnegativeLaplaceKernel_le_one hs r)
      (norm_nonnegativeLaplaceKernel_le_one ht r)
    _ = 2 := by norm_num


/-- Bounded spectral integration of a constant function. -/
private theorem integral_const [CompleteSpace E] (E_pvm : PVM E) (z : ℂ) :
    E_pvm.integral (fun _ : ℝ => z) measurable_const ⟨‖z‖, fun _ => le_refl _⟩ = z • 1 := by
  have hU : TendstoUniformly (fun (_n : ℕ) (_r : ℝ) => SimpleFunc.const ℝ z _r)
      (fun _r : ℝ => z) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    apply Filter.Eventually.of_forall
    intro n r
    change dist z z < ε
    rw [dist_self]
    exact hε
  have hlim := E_pvm.tendsto_simpleIntegral_of_tendstoUniformly
    (fun _ : ℝ => z) measurable_const ⟨‖z‖, fun _ => le_refl _⟩
    (fun _n => SimpleFunc.const ℝ z) hU
  have hconst : Tendsto (fun _n : ℕ => z • (1 : E →L[ℂ] E)) atTop
      (nhds (z • (1 : E →L[ℂ] E))) := tendsto_const_nhds
  apply tendsto_nhds_unique hlim
  simpa only [E_pvm.simpleIntegral_const] using hconst


/-- Scalar multiplication commutes with bounded spectral integration. -/
private theorem integral_const_mul [CompleteSpace E]
    (E_pvm : PVM E) (z : ℂ) (f : ℝ → ℂ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ r, ‖f r‖ ≤ C) :
    E_pvm.integral (fun r => z * f r) (measurable_const.mul hf)
      ⟨‖z‖ * C, fun r => by
        rw [norm_mul]
        exact mul_le_mul (le_refl ‖z‖) (hC r) (norm_nonneg _) (norm_nonneg z)⟩ =
      z • E_pvm.integral f hf ⟨C, hC⟩ := by
  have hmul := E_pvm.integral_mul (fun _ : ℝ => z) f measurable_const hf
    ⟨‖z‖, fun _ => le_refl _⟩ ⟨C, hC⟩
    ⟨‖z‖ * C, fun r => by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul (le_refl ‖z‖) (hC r) (norm_nonneg _) (norm_nonneg z)⟩
  rw [integral_const E_pvm z] at hmul
  simpa only [smul_mul_assoc, one_mul, Pi.mul_def] using hmul


/-- The schematic form of the elementary exponential inequality needed for the
forward-derivative domination. -/
private theorem one_sub_exp_neg_le (u : ℝ) : 1 - Real.exp (-u) ≤ u := by
  have h := Real.add_one_le_exp (-u)
  linarith


/-- At fixed positive step size, the derivative quotient is pointwise bounded
by the positive coordinate.  This supplies a second-moment domination on the
coordinate domain rather than an unjustified global bound by $|r|$. -/
private theorem norm_laplaceDifferenceQuotient_le_coordinate {h : ℝ} (hh : 0 < h) (r : ℝ) :
    ‖laplaceDifferenceQuotient h r‖ ≤ ‖nonnegativeCoordinate r‖ := by
  by_cases hr : r ∈ Ici (0 : ℝ)
  · have hq : laplaceDifferenceQuotient h r = (((1 - Real.exp (-h * r)) / h : ℝ) : ℂ) := by
      simp only [laplaceDifferenceQuotient, nonnegativeLaplaceKernel,
        Set.indicator_of_mem hr, neg_zero, zero_mul, Real.exp_zero]
      norm_cast
    have hexp : 0 ≤ Real.exp (-h * r) := Real.exp_nonneg _
    have hexp_le : Real.exp (-h * r) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) hr)
    rw [hq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hexp_le) hh.le), div_le_iff₀ hh,
      nonnegativeCoordinate, Set.indicator_of_mem hr, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    rw [neg_mul]
    calc
      1 - Real.exp (-(h * r)) ≤ h * r := one_sub_exp_neg_le (h * r)
      _ = r * h := mul_comm h r
  · simp [laplaceDifferenceQuotient, nonnegativeLaplaceKernel, nonnegativeCoordinate,
      Set.indicator_of_notMem hr]


/-- The full coordinate's square-integrable domain lies in the positive
coordinate's square-integrable domain. -/
private theorem nonnegativeCoordinate_mem_domain_of_coordinate [CompleteSpace E]
    (E_pvm : PVM E) (x : E) (hx : x ∈ (E_pvm.unboundedIntegral
      ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable).domain) :
    x ∈ (E_pvm.unboundedIntegral nonnegativeCoordinate
      nonnegativeCoordinate_measurable).domain := by
  rw [PVM.mem_domain_unboundedIntegral]
  calc
    (∫⁻ r, ‖nonnegativeCoordinate r‖₊ ^ 2 ∂(E_pvm.scalarMeasure x)) ≤
        ∫⁻ r, ‖(r : ℂ)‖₊ ^ 2 ∂(E_pvm.scalarMeasure x) := by
      apply lintegral_mono
      intro r
      by_cases hr : r ∈ Ici (0 : ℝ)
      · simp [nonnegativeCoordinate, hr]
      · simp [nonnegativeCoordinate, hr]
    _ < ⊤ := hx


/-- The positive coordinate has the same bounded spectral integral as the full
coordinate on a nonnegative-support vector. -/
private theorem unboundedIntegral_nonnegativeCoordinate_eq_coordinate [CompleteSpace E]
    (E_pvm : PVM E) (x : (E_pvm.unboundedIntegral
      ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable).domain)
    (hsupport : E_pvm.scalarMeasure (x : E) (Iio 0) = 0) :
    E_pvm.unboundedIntegral nonnegativeCoordinate nonnegativeCoordinate_measurable
        ⟨x, nonnegativeCoordinate_mem_domain_of_coordinate E_pvm x x.property⟩ =
      E_pvm.unboundedIntegral ((↑) : ℝ → ℂ)
        Complex.continuous_ofReal.measurable x := by
  apply unboundedIntegral_eq_of_ae_eq E_pvm
  filter_upwards [ae_nonneg_of_measure_Iio_zero hsupport] with r hr
  exact Set.indicator_of_mem hr _


/-- The derivative quotient converges pointwise to the positive coordinate. -/
private theorem tendsto_laplaceDifferenceQuotient_coordinate (r : ℝ) :
    Tendsto (fun h : ℝ => laplaceDifferenceQuotient h r)
      (𝓝[>] 0) (𝓝 (nonnegativeCoordinate r)) := by
  by_cases hr : r ∈ Ici (0 : ℝ)
  · rw [nonnegativeCoordinate, Set.indicator_of_mem hr]
    have hd : HasDerivAt
        (fun u : ℝ => -((Real.exp (-u * r) : ℝ) : ℂ)) (r : ℂ) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).neg.mul_const r).exp.neg.ofReal_comp)
    have hslope := hd.tendsto_slope_zero_right
    apply hslope.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have hne : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    simp only [laplaceDifferenceQuotient, nonnegativeLaplaceKernel,
      Set.indicator_of_mem hr, zero_add, neg_zero, Real.exp_zero,
      sub_neg_eq_add]
    have hcast (z : ℂ) : h⁻¹ • z = ((h : ℂ)⁻¹) * z := by
      rw [Complex.real_smul, ← Complex.ofReal_inv]
    rw [hcast]
    field_simp [hne]
    <;> ring
  · simpa [laplaceDifferenceQuotient, nonnegativeLaplaceKernel,
      nonnegativeCoordinate, Set.indicator_of_notMem hr] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ))
        (𝓝[>] 0) (𝓝 0))


/-- The bounded derivative-quotient integral is the scalar multiple of the
actual spectral Laplace difference on the positive forward-time sector. -/
private theorem laplaceDifferenceQuotient_integral_formula [CompleteSpace E]
    (E_pvm : PVM E) (x : E) {h : ℝ} (hh : 0 < h) :
    E_pvm.integral (laplaceDifferenceQuotient h)
        (laplaceDifferenceQuotient_measurable h)
        (laplaceDifferenceQuotient_bounded hh) x =
      ((h : ℂ)⁻¹) •
        (spectralLaplace E_pvm 0 (le_refl 0) x -
          spectralLaplace E_pvm h hh.le x) := by
  have hfun : laplaceDifferenceQuotient h = fun r =>
      ((h : ℂ)⁻¹) * (nonnegativeLaplaceKernel 0 r - nonnegativeLaplaceKernel h r) := by
    funext r
    simp only [laplaceDifferenceQuotient, div_eq_mul_inv]
    rw [mul_comm]
  simp only [hfun]
  rw [integral_const_mul E_pvm ((h : ℂ)⁻¹)
    (fun r : ℝ => nonnegativeLaplaceKernel 0 r - nonnegativeLaplaceKernel h r)
    ((measurable_nonnegativeLaplaceKernel 0).sub
      (measurable_nonnegativeLaplaceKernel h))
    (norm_nonnegativeLaplaceKernel_sub_le_two (le_refl 0) hh.le)]
  have hsub := E_pvm.integral_sub (nonnegativeLaplaceKernel 0)
    (nonnegativeLaplaceKernel h)
    (measurable_nonnegativeLaplaceKernel 0) (measurable_nonnegativeLaplaceKernel h)
    ⟨1, norm_nonnegativeLaplaceKernel_le_one (le_refl 0)⟩
    ⟨1, norm_nonnegativeLaplaceKernel_le_one hh.le⟩
    ⟨2, norm_nonnegativeLaplaceKernel_sub_le_two (le_refl 0) hh.le⟩
  have hf_eq : (fun r : ℝ => nonnegativeLaplaceKernel 0 r - nonnegativeLaplaceKernel h r) =
      nonnegativeLaplaceKernel 0 - nonnegativeLaplaceKernel h := by
    funext r
    rfl
  have happ := congrArg (fun T : E →L[ℂ] E => T x) hsub
  simp only [hf_eq, ← smul_sub]
  exact congrArg (fun y : E => ((h : ℂ)⁻¹) • y) happ


/-- On positive spectral coordinates, the difference quotient has a
four-times-coordinate-square domination. -/
private theorem norm_quotient_sub_coordinate_sq_le {h : ℝ} (hh : 0 < h) (r : ℝ) :
    ‖laplaceDifferenceQuotient h r - nonnegativeCoordinate r‖ₑ ^ 2 ≤
      4 * ‖(r : ℂ)‖₊ ^ 2 := by
  have hp : ‖nonnegativeCoordinate r‖ ≤ ‖(r : ℂ)‖ := by
    by_cases hr : r ∈ Ici (0 : ℝ)
    · simp [nonnegativeCoordinate, hr]
    · simp [nonnegativeCoordinate, hr]
  have hd : ‖laplaceDifferenceQuotient h r - nonnegativeCoordinate r‖ ≤
      2 * ‖(r : ℂ)‖ := by
    calc
      _ ≤ ‖laplaceDifferenceQuotient h r‖ + ‖nonnegativeCoordinate r‖ :=
        norm_sub_le _ _
      _ ≤ ‖(r : ℂ)‖ + ‖(r : ℂ)‖ := add_le_add
        ((norm_laplaceDifferenceQuotient_le_coordinate hh r).trans hp) hp
      _ = 2 * ‖(r : ℂ)‖ := by ring
  calc
    _ = ENNReal.ofReal (‖laplaceDifferenceQuotient h r - nonnegativeCoordinate r‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    _ ≤ ENNReal.ofReal ((2 * ‖(r : ℂ)‖) ^ 2) := ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * ‖(r : ℂ)‖)).mpr hd)
    _ = ENNReal.ofReal (4 * ‖(r : ℂ)‖ ^ 2) := by
      rw [show (2 * ‖(r : ℂ)‖) ^ 2 = 4 * ‖(r : ℂ)‖ ^ 2 by ring]
    _ = 4 * ‖(r : ℂ)‖₊ ^ 2 := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
        enorm_eq_nnnorm]
      norm_num


/-- The derivative-quotient spectral integral converges strongly to the
positive-coordinate operator on the full coordinate's second-moment domain. -/
private theorem tendsto_laplaceDerivativeOperator_nonnegative [CompleteSpace E]
    (E_pvm : PVM E) (x : (E_pvm.unboundedIntegral
      ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable).domain) :
    Tendsto (fun h : ℝ => laplaceDerivativeOperator E_pvm h x)
      (𝓝[>] 0)
      (𝓝 (E_pvm.unboundedIntegral nonnegativeCoordinate
        nonnegativeCoordinate_measurable
        ⟨x, nonnegativeCoordinate_mem_domain_of_coordinate E_pvm x x.property⟩)) := by
  let xp : (E_pvm.unboundedIntegral nonnegativeCoordinate
      nonnegativeCoordinate_measurable).domain :=
    ⟨x, nonnegativeCoordinate_mem_domain_of_coordinate E_pvm x x.property⟩
  apply tendsto_of_tendsto_ofReal_norm_sq_sub_zero
  have hl2 : Tendsto (fun h : ℝ =>
      (∫⁻ r, ‖laplaceDifferenceQuotient h r - nonnegativeCoordinate r‖₊ ^ 2
        ∂(E_pvm.scalarMeasure (x : E)))) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := E_pvm.scalarMeasure (x : E)) (l := 𝓝[>] (0 : ℝ))
      (F := fun (h : ℝ) (r : ℝ) =>
        (↑(‖laplaceDifferenceQuotient h r - nonnegativeCoordinate r‖₊ ^ 2) : ENNReal))
      (f := fun _ => 0) (fun r => (4 : ENNReal) * (↑(‖(r : ℂ)‖₊ ^ 2) : ENNReal))
      (by
        filter_upwards [self_mem_nhdsWithin] with h hh
        exact (((laplaceDifferenceQuotient_measurable h).sub
          nonnegativeCoordinate_measurable).nnnorm.pow_const 2).coe_nnreal_ennreal)
      (by
        filter_upwards [self_mem_nhdsWithin] with h hh
        exact ae_of_all _ (fun r => norm_quotient_sub_coordinate_sq_le hh r))
      (by
        rw [lintegral_const_mul 4
          (((Complex.continuous_ofReal.measurable.nnnorm.pow_const 2).coe_nnreal_ennreal))]
        exact ENNReal.mul_ne_top (by norm_num) x.property.ne)
      (ae_of_all _ (fun r => ?_))
    · convert h using 1 <;> simp
    · have hz : Tendsto (fun h : ℝ =>
          laplaceDifferenceQuotient h r - nonnegativeCoordinate r)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_laplaceDifferenceQuotient_coordinate r).sub_const
          (nonnegativeCoordinate r)
      have hreal := ENNReal.tendsto_ofReal (hz.norm.pow 2)
      convert hreal using 1
      · ext h
        rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
          enorm_eq_nnnorm, ENNReal.coe_pow]
      · simp
  apply hl2.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [laplaceDerivativeOperator, dif_pos hh]
  have hsq := E_pvm.ofReal_norm_sq_integral_sub_unboundedIntegral
    (laplaceDifferenceQuotient h) (laplaceDifferenceQuotient_measurable h)
    (laplaceDifferenceQuotient_bounded hh)
    nonnegativeCoordinate nonnegativeCoordinate_measurable xp
  exact hsq.symm


/-- On the explicitly nonnegative spectral sector, the right derivative of the
Laplace spectral family has the full coordinate operator as its negative
infinitesimal generator.  The exact coordinate second-moment domain is used. -/
theorem solution [CompleteSpace E]
    (E_pvm : PVM E) (hsupport : ∀ y : E, E_pvm.scalarMeasure y (Iio 0) = 0)
    (x : (E_pvm.unboundedIntegral ((↑) : ℝ → ℂ)
      Complex.continuous_ofReal.measurable).domain) :
    Tendsto (fun h : ℝ => if hh : 0 < h then ((h : ℂ)⁻¹) •
      (spectralLaplace E_pvm 0 (le_refl 0) (x : E) -
        spectralLaplace E_pvm h hh.le (x : E)) else 0)
      (𝓝[>] 0)
      (𝓝 (E_pvm.unboundedIntegral ((↑) : ℝ → ℂ)
        Complex.continuous_ofReal.measurable x)) := by
  have hlim := tendsto_laplaceDerivativeOperator_nonnegative E_pvm x
  rw [unboundedIntegral_nonnegativeCoordinate_eq_coordinate E_pvm x (hsupport x)] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [laplaceDerivativeOperator, dif_pos hh]
  simp only [dif_pos hh]
  exact laplaceDifferenceQuotient_integral_formula E_pvm (x : E) hh

