-- Prove2me | solution 1 for SampQueryLB.LSISampling.basic_properties
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T06:32:23.586194+00:00
-- url     : https://prove2.me/submissions/38bce84a-3a37-4de6-960f-4023f6f0d67f

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2

/-!
# (85) — basic properties of the hidden-cap family

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813, §8.1, Definition 8.3 and the paragraph
"Basic properties" with display (85).

Write `b(x) = χ(‖x‖/√d) h_t(s_u(x))` for the perturbation, so that `V_u = B - b`. The three facts
of the source are proved from Lemma 8.2 (`h_t ∈ C^∞`, `0 ≤ h_t ≤ 4t²`, `h_t = 0` on
`|s| ≤ t - w`) as follows.

* `b` is smooth: near the origin the cutoff vanishes, and away from the origin the norm and the
  latitude are smooth.
* `γ_0` is a probability measure (the Gaussian integral is finite and positive), and
  `0 ≤ b ≤ 4t²` gives `1 ≤ Z_u ≤ e^{4t²}`. Tilting the Gibbs law of `B` by `e^{b}/Z_u` gives the
  Gibbs law of `B - b`, because the partition function of `B - b` is `Z_u` times that of `B`.
* `b ≥ 0`, so every zero of `b` is a minimum of `b` and the gradient of `b` vanishes there; `b`
  vanishes outside the shell (support of `χ`) and where `|s_u| ≤ t - w` (Lemma 8.2).
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.HiddenCapBasic

variable {d : ℕ}

/-! ## Gibbs laws -/

theorem gibbsDensity_measurable {V : Point d → ℝ} (hV : Continuous V) :
    Measurable (gibbsDensity V) := by
  unfold gibbsDensity
  exact (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal

/-- The Gibbs law of a potential with finite nonzero partition function is a probability
measure. -/
theorem gibbs_isProbabilityMeasure {V : Point d → ℝ} (h0 : partition V ≠ 0)
    (htop : partition V ≠ ⊤) : IsProbabilityMeasure (gibbs V) := by
  constructor
  unfold gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

/-- Tilting a Gibbs law: if `Z = ∫ e^{b} d(gibbs B)`, then the law with density `e^{b}/Z` with
respect to `gibbs B` is the Gibbs law of `B - b`. -/
theorem gibbs_withDensity_exp {B b : Point d → ℝ} (hB : Continuous B) (hb : Continuous b)
    (h0 : partition B ≠ 0) (htop : partition B ≠ ⊤)
    (hint : Integrable (fun x => Real.exp (b x)) (gibbs B))
    (hZ : 0 < ∫ y, Real.exp (b y) ∂gibbs B) :
    (gibbs B).withDensity
        (fun x => ENNReal.ofReal (Real.exp (b x) / ∫ y, Real.exp (b y) ∂gibbs B)) =
      gibbs (fun x => B x - b x) := by
  set Z := ∫ y, Real.exp (b y) ∂gibbs B with hZdef
  have hgB : Measurable (gibbsDensity B) := gibbsDensity_measurable hB
  have hE : Measurable (fun x => ENNReal.ofReal (Real.exp (b x))) :=
    (Real.continuous_exp.comp hb).measurable.ennreal_ofReal
  -- `e^{-B} e^{b} = e^{-(B - b)}`
  have hdens : gibbsDensity B * (fun x => ENNReal.ofReal (Real.exp (b x))) =
      gibbsDensity (fun x => B x - b x) := by
    funext x
    simp only [Pi.mul_apply, gibbsDensity]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  -- the partition function of `B - b` is `Z` times that of `B`
  have hpart : partition (fun x => B x - b x) = partition B * ENNReal.ofReal Z := by
    have h1 : ENNReal.ofReal Z = (partition B)⁻¹ * partition (fun x => B x - b x) := by
      rw [hZdef, ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
      unfold gibbs
      rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hgB hE, hdens,
        smul_eq_mul]
      rfl
    rw [h1, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
  have hφ : (fun x => ENNReal.ofReal (Real.exp (b x) / Z)) =
      (ENNReal.ofReal Z)⁻¹ • fun x => ENNReal.ofReal (Real.exp (b x)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, mul_comm]
  rw [hφ]
  unfold gibbs
  rw [withDensity_smul_measure, withDensity_smul _ hE, ← withDensity_mul _ hgB hE, hdens, hpart,
    ENNReal.mul_inv (Or.inl h0) (Or.inl htop), mul_smul]

/-! ## The base potential and `γ_0` -/

theorem baseB_contDiff (d : ℕ) : ContDiff ℝ ∞ (baseB d) := by
  unfold baseB
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

/-- The Gaussian integral `∫ e^{-(3/4)‖x‖²} dx = (4π/3)^{d/2}` is positive. -/
theorem integral_exp_neg_baseB_pos (d : ℕ) : 0 < ∫ x : Point d, Real.exp (-baseB d x) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Point d) (b := 3 / 4)
    (by norm_num)
  have heq : (fun x : Point d => Real.exp (-baseB d x)) =
      fun v : Point d => Real.exp (-(3 / 4 : ℝ) * ‖v‖ ^ 2) := by
    funext x
    unfold baseB
    rw [neg_mul]
  rw [heq, h]
  positivity

theorem integrable_exp_neg_baseB (d : ℕ) :
    Integrable (fun x : Point d => Real.exp (-baseB d x)) :=
  Integrable.of_integral_ne_zero (integral_exp_neg_baseB_pos d).ne'

theorem partition_baseB (d : ℕ) :
    partition (baseB d) = ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_baseB d)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  rfl

theorem partition_baseB_ne_zero (d : ℕ) : partition (baseB d) ≠ 0 := by
  rw [partition_baseB]
  exact (ENNReal.ofReal_pos.mpr (integral_exp_neg_baseB_pos d)).ne'

theorem partition_baseB_ne_top (d : ℕ) : partition (baseB d) ≠ ⊤ := by
  rw [partition_baseB]
  exact ENNReal.ofReal_ne_top

/-- `γ_0` is a probability measure. -/
theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) :=
  gibbs_isProbabilityMeasure (partition_baseB_ne_zero d) (partition_baseB_ne_top d)

/-! ## The perturbation `b(x) = χ(‖x‖/√d) h_t(s_u(x))` -/

variable {ϱ χ : ℝ → ℝ} {t : ℝ} {u : Point d}

theorem cutoff_eq_zero (hχ : IsRadialCutoff χ) {r : ℝ}
    (hr : r ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5)) : χ r = 0 := by
  by_contra h
  exact hr (hχ.support (subset_tsupport χ h))

/-- The cutoff vanishes outside the shell `√d/2 < ‖x‖ < 6√d/5`. -/
theorem cutoff_norm_eq_zero (hχ : IsRadialCutoff χ) (hd : 0 < Real.sqrt d) {x : Point d}
    (hx : ‖x‖ ∉ Set.Ioo (Real.sqrt d / 2) (6 * Real.sqrt d / 5)) :
    χ (‖x‖ / Real.sqrt d) = 0 := by
  refine cutoff_eq_zero hχ fun hmem => hx ?_
  obtain ⟨h1, h2⟩ := hmem
  rw [lt_div_iff₀ hd] at h1
  rw [div_lt_iff₀ hd] at h2
  exact ⟨by linarith, by linarith⟩

theorem capBump_nonneg (hχ : IsRadialCutoff χ)
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) (u x : Point d) :
    0 ≤ capBump ϱ χ d t u x := by
  unfold capBump
  exact mul_nonneg (hχ.range _).1 (hh _).1

theorem capBump_le (hχ : IsRadialCutoff χ)
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) (u x : Point d) :
    capBump ϱ χ d t u x ≤ 4 * t ^ 2 := by
  unfold capBump
  calc χ (‖x‖ / Real.sqrt d) * hinge ϱ t (lat d u x) ≤ 1 * (4 * t ^ 2) :=
        mul_le_mul (hχ.range _).2 (hh _).2 (hh _).1 zero_le_one
    _ = 4 * t ^ 2 := one_mul _

/-- The perturbation is smooth: the cutoff vanishes near the origin, where the latitude is
discontinuous, and away from the origin the norm and the latitude are smooth. -/
theorem capBump_contDiff (hχ : IsRadialCutoff χ) (hd : 0 < Real.sqrt d)
    (hh : ContDiff ℝ ∞ (hinge ϱ t)) (u : Point d) : ContDiff ℝ ∞ (capBump ϱ χ d t u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hball : Metric.ball (0 : Point d) (Real.sqrt d / 2) ∈ 𝓝 (0 : Point d) :=
      Metric.ball_mem_nhds _ (half_pos hd)
    have hev : capBump ϱ χ d t u =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hball] with y hy
      rw [mem_ball_zero_iff] at hy
      unfold capBump
      rw [cutoff_norm_eq_zero hχ hd (fun hmem => by linarith [hmem.1]), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : capBump ϱ χ d t u =ᶠ[𝓝 x]
        fun y => χ (‖y‖ / Real.sqrt d) * hinge ϱ t (Real.sqrt d * ⟪u, y⟫ / ‖y‖) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      unfold capBump lat
      rw [if_neg hy]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hnorm : ContDiffAt ℝ ∞ (fun y : Point d => ‖y‖) x := contDiffAt_norm ℝ hx
    have h1 : ContDiffAt ℝ ∞ (fun y : Point d => χ (‖y‖ / Real.sqrt d)) x :=
      hχ.smooth.contDiffAt.comp x (hnorm.div_const _)
    have hinner : ContDiffAt ℝ ∞ (fun y : Point d => ⟪u, y⟫) x :=
      contDiffAt_const.inner ℝ contDiffAt_id
    have h2 : ContDiffAt ℝ ∞ (fun y : Point d => Real.sqrt d * ⟪u, y⟫ / ‖y‖) x :=
      (contDiffAt_const.mul hinner).div hnorm (norm_ne_zero_iff.mpr hx)
    exact h1.mul (hh.contDiffAt.comp x h2)

/-! ## The normalizer -/

theorem integrable_exp_capBump (hcont : Continuous (capBump ϱ χ d t u))
    (hle : ∀ x, capBump ϱ χ d t u x ≤ 4 * t ^ 2) :
    Integrable (fun x => Real.exp (capBump ϱ χ d t u x)) (gamma0 d) := by
  have := gamma0_isProbabilityMeasure d
  refine Integrable.of_bound (Real.continuous_exp.comp hcont).aestronglyMeasurable
    (Real.exp (4 * t ^ 2)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (hle x)

theorem one_le_capZ (hcont : Continuous (capBump ϱ χ d t u))
    (hnn : ∀ x, 0 ≤ capBump ϱ χ d t u x) (hle : ∀ x, capBump ϱ χ d t u x ≤ 4 * t ^ 2) :
    1 ≤ capZ ϱ χ d t u := by
  have := gamma0_isProbabilityMeasure d
  unfold capZ
  calc (1 : ℝ) = ∫ _x, (1 : ℝ) ∂gamma0 d := by simp
    _ ≤ ∫ x, Real.exp (capBump ϱ χ d t u x) ∂gamma0 d :=
      integral_mono (integrable_const _) (integrable_exp_capBump hcont hle)
        fun x => Real.one_le_exp (hnn x)

theorem capZ_le (hcont : Continuous (capBump ϱ χ d t u))
    (hle : ∀ x, capBump ϱ χ d t u x ≤ 4 * t ^ 2) :
    capZ ϱ χ d t u ≤ Real.exp (4 * t ^ 2) := by
  have := gamma0_isProbabilityMeasure d
  unfold capZ
  calc ∫ x, Real.exp (capBump ϱ χ d t u x) ∂gamma0 d
      ≤ ∫ _x, Real.exp (4 * t ^ 2) ∂gamma0 d :=
        integral_mono (integrable_exp_capBump hcont hle) (integrable_const _)
          fun x => Real.exp_le_exp.mpr (hle x)
    _ = Real.exp (4 * t ^ 2) := by simp

/-! ## `π_u` is the target of `V_u` -/

theorem capPi_eq_gibbs (hcont : Continuous (capBump ϱ χ d t u))
    (hle : ∀ x, capBump ϱ χ d t u x ≤ 4 * t ^ 2) (hZ : 0 < capZ ϱ χ d t u) :
    capPi ϱ χ d t u = gibbs (capV ϱ χ d t u) :=
  gibbs_withDensity_exp (baseB_contDiff d).continuous hcont (partition_baseB_ne_zero d)
    (partition_baseB_ne_top d) (integrable_exp_capBump hcont hle) hZ

/-! ## Agreement with the base potential, (85) -/

/-- At a zero of the nonnegative smooth perturbation, `V_u` and `B` have the same value and the
same gradient. -/
theorem capV_agree {x : Point d} (hsm : ContDiff ℝ ∞ (capBump ϱ χ d t u))
    (hnn : ∀ y, 0 ≤ capBump ϱ χ d t u y) (hx : capBump ϱ χ d t u x = 0) :
    capV ϱ χ d t u x = baseB d x ∧ gradient (capV ϱ χ d t u) x = gradient (baseB d) x := by
  have hmin : IsLocalMin (capBump ϱ χ d t u) x :=
    Filter.Eventually.of_forall fun y => by rw [hx]; exact hnn y
  have hfd : fderiv ℝ (capBump ϱ χ d t u) x = 0 := hmin.fderiv_eq_zero
  have hB : DifferentiableAt ℝ (baseB d) x :=
    ((baseB_contDiff d).differentiable (by simp)).differentiableAt
  have hb : DifferentiableAt ℝ (capBump ϱ χ d t u) x :=
    (hsm.differentiable (by simp)).differentiableAt
  have hfun : capV ϱ χ d t u = fun y => baseB d y - capBump ϱ χ d t u y := rfl
  constructor
  · unfold capV
    rw [hx, sub_zero]
  · unfold gradient
    rw [hfun, fderiv_fun_sub hB hb, hfd, sub_zero]

end SampQueryLB.LSISampling.HiddenCapBasic

open SampQueryLB.LSISampling SampQueryLB.LSISampling.HiddenCapBasic

theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        ContDiff ℝ ∞ (capV ϱ χ d t u) ∧
        (1 ≤ capZ ϱ χ d t u ∧ capZ ϱ χ d t u ≤ Real.exp (4 * t ^ 2)) ∧
        capPi ϱ χ d t u = gibbs (capV ϱ χ d t u) ∧
        ∀ x : Point d,
          (‖x‖ ∉ Set.Ioo (Real.sqrt d / 2) (6 * Real.sqrt d / 5) ∨ |lat d u x| ≤ t - capWidth t) →
          capV ϱ χ d t u x = baseB d x ∧ gradient (capV ϱ χ d t u) x = gradient (baseB d) x := by
  obtain ⟨_, _, hhinge⟩ := lemma_8_2 ϱ hϱ
  refine ⟨1, one_pos, fun t ht d hd u _ => ?_⟩
  obtain ⟨hsm, _, hrange, hzero, _⟩ := hhinge t ht
  have ht4 : (0 : ℝ) < t ^ 4 := pow_pos (by linarith) 4
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  -- the perturbation is smooth, and `0 ≤ b ≤ 4t²`
  have hbsm : ContDiff ℝ ∞ (capBump ϱ χ d t u) := capBump_contDiff hχ hsqrt hsm u
  have hnn := capBump_nonneg (d := d) hχ hrange u
  have hle := capBump_le (d := d) hχ hrange u
  have hZ1 : 1 ≤ capZ ϱ χ d t u := one_le_capZ hbsm.continuous hnn hle
  refine ⟨?_, ⟨hZ1, capZ_le hbsm.continuous hle⟩,
    capPi_eq_gibbs hbsm.continuous hle (by linarith), fun x hx => ?_⟩
  · -- `V_u = B - b` is smooth
    exact (baseB_contDiff d).sub hbsm
  · -- (85): `b` vanishes at `x`
    refine capV_agree hbsm hnn ?_
    unfold capBump
    rcases hx with hx | hx
    · rw [cutoff_norm_eq_zero hχ hsqrt hx, zero_mul]
    · rw [hzero _ hx, mul_zero]
