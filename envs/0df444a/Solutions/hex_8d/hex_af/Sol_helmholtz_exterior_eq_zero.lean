-- Prove2me | solution 1 for helmholtz_exterior_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:19.779095+00:00
-- url     : https://prove2.me/submissions/0a6f9393-27b5-4c83-95c5-99e2d29598ac

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_9b.hex_82.Thm_angCoeff_eq_cf
public import Theorems.hex_d5.hex_f2.Thm_norm_le_tsum_of_cf
public import Theorems.hex_5c.hex_6f.Thm_continuous_polar_comp_ann
public import Theorems.hex_8f.hex_7e.Thm_continuous_fderiv_polar_comp_ann
public import Theorems.hex_35.hex_9f.Thm_angCoeff_bessel_ann
public import Theorems.hex_39.hex_27.Thm_bessel_eq_zero_of_lintegral
public import Theorems.hex_af.hex_bf.Thm_cf_sq_le_lintegral
public import Theorems.hex_13.hex_e9.Thm_lintegral_polar_eq
public import Theorems.hex_ae.hex_61.Thm_lintegral_enorm_sq_lt_top
public import Theorems.hex_17.hex_fe.Thm_cexp_periodic_real
public import Theorems.hex_49.hex_e6.Thm_periodic_polar_comp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) {R0 : ℝ} {w : ℂ → ℂ}
    (hw : IsHelmholtzOn k w {z | R0 < ‖z‖}) (hw2 : MemLp w 2) (hdw2 : MemLp (fderiv ℝ w) 2) :
    ∀ z : ℂ, R0 < ‖z‖ → w z = 0 := by
  classical
  obtain ⟨a, ha_def⟩ : ∃ a, a = max R0 0 := ⟨_, rfl⟩
  have ha : 0 ≤ a := ha_def ▸ le_max_right _ _
  have hRa : R0 ≤ a := ha_def ▸ le_max_left _ _
  set U : Set ℂ := {z | a < ‖z‖} with hU_def
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hUsub : U ⊆ {z | R0 < ‖z‖} := fun z hz => hRa.trans_lt hz
  have hwU : IsHelmholtzOn k w U := hw.mono hUsub
  have hcw : ContinuousOn w U := hwU.1.continuousOn
  have hcdw : ContinuousOn (fderiv ℝ w) U := hwU.1.continuousOn_fderiv_of_isOpen hUo (by norm_num)
  have hann : ∀ ρ, a < ρ → IsHelmholtzOn k w (annulus a (ρ + 1)) := fun ρ _ =>
    hwU.mono fun z hz => hz.1
  have hpol : ∀ ρ θ : ℝ, a < ρ → (ρ : ℂ) * cexp (θ * I) ∈ U := fun ρ θ hρ => by
    show a < ‖(ρ : ℂ) * cexp (θ * I)‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ha.trans_lt hρ)]
    exact hρ
  -- the majorant
  set G : ℂ → ℝ≥0∞ := fun z => ‖w z‖ₑ ^ 2 + ‖fderiv ℝ w z‖ₑ ^ 2 with hG
  set F : ℂ → ℝ≥0∞ := U.piecewise G 0 with hF
  have hFm : Measurable F :=
    ContinuousOn.measurable_piecewise
      (((ENNReal.continuous_pow 2).comp_continuousOn hcw.enorm).add
        ((ENNReal.continuous_pow 2).comp_continuousOn hcdw.enorm))
      continuousOn_const hUo.measurableSet
  have hFfin : ∫⁻ z, F z < ∞ := by
    have h1 : ∫⁻ z, F z ≤ ∫⁻ z, G z := lintegral_mono fun z => by
      by_cases hz : z ∈ U
      · simp [hF, hz]
      · simp [hF, hz]
    refine h1.trans_lt ?_
    rw [hG, lintegral_add_left' ((hw2.aestronglyMeasurable.enorm.pow_const 2))]
    exact ENNReal.add_lt_top.2 ⟨lintegral_enorm_sq_lt_top hw2, lintegral_enorm_sq_lt_top hdw2⟩
  have hFU : ∀ ρ θ : ℝ, a < ρ → F ((ρ : ℂ) * cexp (θ * I)) = G ((ρ : ℂ) * cexp (θ * I)) :=
    fun ρ θ hρ => by simp [hF, hpol ρ θ hρ]
  -- all angular coefficients vanish
  have hcoef : ∀ (n : ℤ) ρ, a < ρ → angCoeff w n ρ = 0 := by
    intro n
    refine bessel_eq_zero_of_lintegral hk ha (f' := angCoeffD w n)
      (fun ρ hρ => (angCoeff_bessel_ann (hann ρ hρ) n ha ⟨hρ, by linarith⟩).1)
      (fun ρ hρ => (angCoeff_bessel_ann (hann ρ hρ) n ha ⟨hρ, by linarith⟩).2) ?_
    refine ne_top_of_le_ne_top (b := 2 * ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ z, F z)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hFfin.ne) ?_
    rw [← lintegral_polar_eq hFm, ← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi ha))
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun ρ hρ => ?_))
    have hρ : a < ρ := hρ
    have habs : |ρ| ∈ Ioo a (ρ + 1) := by
      rw [abs_of_pos (ha.trans_lt hρ)]; exact ⟨hρ, by linarith⟩
    set X := ∫⁻ θ in Ioo (-π) π, F (ρ * cexp (θ * I))
    set C := ENNReal.ofReal (2 * π)⁻¹
    have hbw : ENNReal.ofReal (‖angCoeff w n ρ‖ ^ 2) ≤ C * X := by
      rw [angCoeff_eq_cf]
      refine (cf_sq_le_lintegral (continuous_polar_comp_ann (hann ρ hρ) habs)
        (periodic_polar_comp w ρ) n).trans ?_
      refine mul_le_mul_right (lintegral_mono fun θ => ?_) _
      rw [hFU ρ θ hρ, hG]
      exact le_self_add
    have hbd : ENNReal.ofReal (‖angCoeffD w n ρ‖ ^ 2) ≤ C * X := by
      have hper : Function.Periodic
          (fun θ : ℝ => fderiv ℝ w (ρ * cexp (θ * I)) (cexp (θ * I))) (2 * π) := fun θ => by
        simp only [cexp_periodic_real]
      refine (cf_sq_le_lintegral ((continuous_fderiv_polar_comp_ann (hann ρ hρ) habs).clm_apply
        (by fun_prop)) hper n).trans ?_
      refine mul_le_mul_right (lintegral_mono fun θ => ?_) _
      rw [hFU ρ θ hρ, hG]
      refine le_trans ?_ le_add_self
      gcongr
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (fderiv ℝ w (ρ * cexp (θ * I))).le_opNorm (cexp (θ * I))
      rwa [Complex.norm_exp_ofReal_mul_I, mul_one] at this
    rw [ENNReal.ofReal_mul (ha.trans_lt hρ).le, ENNReal.ofReal_add (by positivity) (by positivity)]
    calc ENNReal.ofReal ρ * (ENNReal.ofReal (‖angCoeffD w n ρ‖ ^ 2) +
          ENNReal.ofReal (‖angCoeff w n ρ‖ ^ 2))
        ≤ ENNReal.ofReal ρ * (C * X + C * X) := by gcongr
      _ = 2 * C * (ENNReal.ofReal ρ * X) := by ring
  -- conclusion
  have hmain : ∀ z : ℂ, a < ‖z‖ → w z = 0 := by
    intro z hz
    set ρ := ‖z‖ with hρdef
    set Φ : ℂ → ℂ := fun v => w (ρ * v)
    have hΦ : ContinuousOn Φ (sphere 0 1) := by
      refine hcw.comp (continuousOn_const.mul continuousOn_id) fun v hv => ?_
      simp only [mem_sphere_iff_norm, sub_zero] at hv
      show a < ‖(ρ : ℂ) * v‖
      rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (ha.trans_lt hz)]
      exact hz
    have hcf : ∀ m : ℤ, cf (fun θ : ℝ => Φ (cexp (θ * I))) m =
        if 0 < m.natAbs then (0 : ℤ → ℂ) m else 0 := by
      intro m
      rw [← angCoeff_eq_cf, hcoef m ρ hz]
      simp
    have hle := norm_le_tsum_of_cf hΦ (N := 0) (b := 0) (by simp) hcf (arg z)
    simp only [Pi.zero_apply, norm_zero, ite_self, tsum_zero, norm_le_zero_iff] at hle
    have : (ρ : ℂ) * cexp (arg z * I) = z := by
      rw [hρdef]; exact Complex.norm_mul_exp_arg_mul_I z
    simpa [Φ, this] using hle
  intro z hz
  by_cases hza : a < ‖z‖
  · exact hmain z hza
  -- the only remaining case is `z = 0` with `R0 < 0`
  have hz0 : z = 0 := by
    have : ‖z‖ ≤ 0 := by
      rcases le_total R0 0 with h | h
      · rw [ha_def, max_eq_right h] at hza; linarith
      · rw [ha_def, max_eq_left h] at hza; linarith
    exact norm_le_zero_iff.1 this
  subst hz0
  have h0a : a = 0 := by
    rw [ha_def]; exact max_eq_right (by simpa using hz.le)
  have hcont : ContinuousAt w 0 :=
    hw.1.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  by_contra hne
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℂ), w x ≠ 0 :=
    (hcont.eventually_ne hne).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx1, hx2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact hx1 (hmain x (by rw [h0a]; exact norm_pos_iff.2 hx2))
