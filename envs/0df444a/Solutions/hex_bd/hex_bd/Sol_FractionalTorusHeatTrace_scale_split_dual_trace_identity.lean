-- Prove2me | solution 1 for FractionalTorusHeatTrace.scale_split_dual_trace_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-02T18:18:48.594248+00:00
-- url     : https://prove2.me/submissions/857630ec-4275-4f40-88a6-5858c271411d

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Theorems.hex_de.hex_b3.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_subordination
import Theorems.hex_45.hex_60.Thm_FractionalTorusHeatTrace_classicalThetaTrace_poisson_identity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- `ENNReal` Gamma integral identity `∫⁻ x in (0, ∞), ofReal (exp (-x) * x^(s-1)) = ofReal (Γ s)`
for `s > 0`. -/
private lemma lintegral_exp_neg_mul_rpow_Ioi (s : ℝ) (hs : 0 < s) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) volume :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hx0.le (s - 1)]
  have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (s + 1)
    have hdom : IntegrableOn (fun x : ℝ => (N.factorial : ℝ) * x ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul (N.factorial : ℝ)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx1 : 1 ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    calc
      Real.exp (-x) * x ^ (s - 1)
          ≤ ((N.factorial : ℝ) / x ^ N) * x ^ (s - 1) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hx0.le _)
      _ = (N.factorial : ℝ) * (x ^ (s - 1) / x ^ (N : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = (N.factorial : ℝ) * x ^ (s - 1 - (N : ℝ)) := by
            rw [← Real.rpow_sub hx0]
      _ ≤ (N.factorial : ℝ) * x ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (Nat.cast_nonneg _)
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
    exact hint_Ioc.union hint_Ioi
  rw [Real.Gamma_eq_integral hs]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))).symm

/-- Scaled Gamma `lintegral`: `∫⁻ λ in (0, ∞), ofReal (exp (-λ u) * λ^(p-1)) = ofReal (Γ(p) u^(-p))`. -/
private lemma lintegral_exp_neg_mul_rpow_scaled (p u : ℝ) (hp : 0 < p) (hu : 0 < u) :
    ∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (p - 1)) =
      ENNReal.ofReal (Real.Gamma p * u ^ (-p)) := by
  have himg : (fun lam : ℝ => lam * u) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      exact mul_pos hlam hu
    · intro hy
      exact ⟨y / u, div_pos hy hu, div_mul_cancel₀ y hu.ne'⟩
  have hf' : ∀ lam ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x * u) u (Set.Ioi 0) lam :=
    fun lam _ => ((hasDerivAt_id lam).mul_const u |>.congr_deriv (one_mul u)).hasDerivWithinAt
  have hinj : Set.InjOn (fun lam : ℝ => lam * u) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ hab => mul_right_cancel₀ hu.ne' hab
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * x ^ (p - 1)))
  have hstep :
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |u| * ENNReal.ofReal (Real.exp (-(lam * u)) * (lam * u) ^ (p - 1)) =
      ENNReal.ofReal (u ^ p) *
        ∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (p - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => ?_)
    dsimp only
    rw [abs_of_pos hu,
      ← ENNReal.ofReal_mul hu.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le p),
      Real.mul_rpow hlam.le hu.le, neg_mul]
    congr 1
    have hup : u * u ^ (p - 1) = u ^ p := by
      have h1 : u * u ^ (p - 1) = u ^ (1 : ℝ) * u ^ (p - 1) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hu, show (1 : ℝ) + (p - 1) = p by ring]
    calc
      u * (Real.exp (-(lam * u)) * (lam ^ (p - 1) * u ^ (p - 1)))
          = (u * u ^ (p - 1)) * (Real.exp (-(lam * u)) * lam ^ (p - 1)) := by ring
      _ = u ^ p * (Real.exp (-(lam * u)) * lam ^ (p - 1)) := by rw [hup]
  have hγ := lintegral_exp_neg_mul_rpow_Ioi p hp
  rw [← himg, hjac, hstep] at hγ
  have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (u ^ (-p)) * z) hγ
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),
    ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _), mul_comm (u ^ (-p))] at hmul
  exact hmul

/-- Power-substituted Gamma `lintegral`:
`∫⁻ λ in (0, ∞), ofReal (exp (-λ^(α/2)) * λ^(p-1)) = ofReal (2 Γ(2p/α) / α)`. -/
private lemma lintegral_exp_neg_rpow_mul_rpow (α p : ℝ) (hα : 0 < α) (hp : 0 < p) :
    ∫⁻ lam in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-lam ^ (α / 2)) * lam ^ (p - 1)) =
      ENNReal.ofReal (2 * Real.Gamma (2 * p / α) / α) := by
  let q : ℝ := 2 / α
  have hq : 0 < q := div_pos two_pos hα
  have himg : (fun w : ℝ => w ^ q) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact Real.rpow_pos_of_pos hw q
    · intro hy
      refine ⟨y ^ (α / 2), Real.rpow_pos_of_pos hy _, ?_⟩
      rw [← Real.rpow_mul hy.le, show α / 2 * q = 1 by dsimp [q]; field_simp [hα.ne'],
        Real.rpow_one]
  have hf' : ∀ w ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ q) (q * w ^ (q - 1)) (Set.Ioi 0) w :=
    fun w hw => (Real.hasDerivAt_rpow_const (p := q) (Or.inl hw.ne')).hasDerivWithinAt
  have hinj : Set.InjOn (fun w : ℝ => w ^ q) (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    have h1 := congrArg (fun x : ℝ => x ^ (α / 2)) hab
    dsimp at h1
    rw [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le,
      show q * (α / 2) = 1 by dsimp [q]; field_simp [hα.ne'],
      Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun lam : ℝ => ENNReal.ofReal (Real.exp (-lam ^ (α / 2)) * lam ^ (p - 1)))
  rw [himg] at hjac
  rw [hjac]
  have hrew :
      ∫⁻ w in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |q * w ^ (q - 1)| *
          ENNReal.ofReal (Real.exp (-(w ^ q) ^ (α / 2)) * (w ^ q) ^ (p - 1)) =
      ENNReal.ofReal q *
        ∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w) * w ^ (2 * p / α - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_)
    dsimp only
    have hpos : 0 < q * w ^ (q - 1) := mul_pos hq (Real.rpow_pos_of_pos hw _)
    rw [abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul hq.le]
    congr 1
    rw [← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le,
      show q * (α / 2) = 1 by dsimp [q]; field_simp [hα.ne'], Real.rpow_one]
    have hexp : w ^ (q - 1) * w ^ (q * (p - 1)) = w ^ (2 * p / α - 1) := by
      rw [← Real.rpow_add hw]
      congr 1
      dsimp [q]
      field_simp [hα.ne']
      ring
    calc
      q * w ^ (q - 1) * (Real.exp (-w) * w ^ (q * (p - 1)))
          = q * (Real.exp (-w) * (w ^ (q - 1) * w ^ (q * (p - 1)))) := by ring
      _ = q * (Real.exp (-w) * w ^ (2 * p / α - 1)) := by rw [hexp]
  rw [hrew, lintegral_exp_neg_mul_rpow_Ioi (2 * p / α) (by positivity),
    ← ENNReal.ofReal_mul hq.le]
  congr 1
  dsimp [q]
  ring

/-- Inverse power moment of the `(α/2)`-stable subordinator measure:
`∫ u in (0, ∞), u^(-p) dμ(u) = 2 Γ(2p/α) / (α Γ(p))` for all `p > 0`. -/
private lemma stableSubordinator_neg_moment
    (α : ℝ) (hα0 : 0 < α)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (p : ℝ) (hp : 0 < p) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (-p) ∂μ =
      2 * Real.Gamma (2 * p / α) / (α * Real.Gamma p) := by
  have : IsProbabilityMeasure μ := hμ.isProb
  have hΓp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hae_pos : ∀ᵐ u ∂μ, u ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_iff]
    simpa [Set.Ioi, Set.Iic, not_lt] using hμ.supported_pos
  have hμ_restrict : μ.restrict (Set.Ioi 0) = μ :=
    Measure.restrict_eq_self_of_ae_mem hae_pos
  -- Laplace transform in `ℝ≥0∞` on `(0, ∞)`
  have hlap_lint : ∀ lam : ℝ, 0 ≤ lam →
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u)) ∂μ =
        ENNReal.ofReal (Real.exp (-lam ^ (α / 2))) := by
    intro lam hlam
    have hint_exp : Integrable (fun u : ℝ => Real.exp (-lam * u)) μ := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1 ?_
      filter_upwards [hae_pos] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hu0.le])
    rw [hμ_restrict, ← ofReal_integral_eq_lintegral_ofReal hint_exp
      (ae_of_all _ fun _ => (Real.exp_pos _).le), hμ.laplace lam hlam]
  -- Tonelli swap on `(0, ∞) × (0, ∞)`
  have hprod_meas : Measurable (Function.uncurry fun u lam : ℝ =>
      ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (p - 1))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (Real.continuous_exp.measurable.comp
      (measurable_snd.neg.mul measurable_fst)).mul (measurable_snd.pow_const (p - 1))
  have htonelli :
      ENNReal.ofReal (Real.Gamma p) * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-p)) ∂μ =
        ENNReal.ofReal (2 * Real.Gamma (2 * p / α) / α) := by
    calc
      ENNReal.ofReal (Real.Gamma p) * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-p)) ∂μ
          = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.Gamma p * u ^ (-p)) ∂μ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_)
            dsimp only
            rw [← ENNReal.ofReal_mul hΓp.le]
      _ = ∫⁻ u in Set.Ioi (0 : ℝ),
            (∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (p - 1))) ∂μ := by
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
            exact (lintegral_exp_neg_mul_rpow_scaled p u hp hu).symm
      _ = ∫⁻ lam in Set.Ioi (0 : ℝ),
            (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (p - 1)) ∂μ) := by
            exact lintegral_lintegral_swap hprod_meas.aemeasurable
      _ = ∫⁻ lam in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-lam ^ (α / 2)) * lam ^ (p - 1)) := by
            refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => ?_)
            have hfac : ∀ u : ℝ,
                ENNReal.ofReal (Real.exp (-lam * u) * lam ^ (p - 1)) =
                  ENNReal.ofReal (lam ^ (p - 1)) * ENNReal.ofReal (Real.exp (-lam * u)) := by
              intro u
              rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
            simp_rw [hfac]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              hlap_lint lam hlam.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), mul_comm]
      _ = ENNReal.ofReal (2 * Real.Gamma (2 * p / α) / α) :=
            lintegral_exp_neg_rpow_mul_rpow α p hα0 hp
  have hlint_val :
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-p)) ∂μ =
        ENNReal.ofReal (2 * Real.Gamma (2 * p / α) / (α * Real.Gamma p)) := by
    have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Real.Gamma p)⁻¹ * z) htonelli
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓp.le),
      inv_mul_cancel₀ hΓp.ne', ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓp.le)] at hmul
    convert hmul using 2
    field_simp [hα0.ne', hΓp.ne']
  have hnonneg : ∀ᵐ u ∂(μ.restrict (Set.Ioi 0)), 0 ≤ u ^ (-p) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => Real.rpow_nonneg hu.le _
  have hint : IntegrableOn (fun u : ℝ => u ^ (-p)) (Set.Ioi 0) μ := by
    refine ⟨(measurable_id.pow_const (-p)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint_val]
    exact ENNReal.ofReal_lt_top
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [hlint_val] at hofReal
  have hΓ2 : 0 < Real.Gamma (2 * p / α) := Real.Gamma_pos_of_pos (by positivity)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg) (by positivity)).mp hofReal

theorem scale_split_dual_trace_identity_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t)
    (u₀ : ℝ) (hu₀ : 0 < u₀) :
    IntegrableOn (fun u : ℝ =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u))) (Set.Ioo 0 u₀) μ ∧
    IntegrableOn (fun u : ℝ =>
      classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ici u₀) μ ∧
    (∫ u in Set.Ioi 0,
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) ∂μ =
      weylLeadingTerm d Λ α t) ∧
    fractionalHeatTrace Λ α t =
      (∫ u in Set.Ioo 0 u₀,
        torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
          (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ) +
      (∫ u in Set.Ici u₀,
        classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ) := by
  obtain ⟨_, hInt_Ioi, hsub⟩ :=
    fractionalHeatTrace_subordination d hd Λ α hα0 hα2 μ hμ t ht
  -- Pointwise Poisson inversion on `(0, u₀)`
  have hpoisson : ∀ u ∈ Set.Ioo (0 : ℝ) u₀,
      classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) =
        torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
          (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) := by
    intro u hu
    have hs : 0 < t ^ ((2 : ℝ) / α) * u := mul_pos (Real.rpow_pos_of_pos ht _) hu.1
    have h := (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs).2.2.2
    simpa [mul_assoc] using h
  -- 1. Integrability on `(0, u₀)`
  have hInt_Ioo_theta : IntegrableOn (fun u : ℝ =>
      classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ioo 0 u₀) μ :=
    hInt_Ioi.mono_set Set.Ioo_subset_Ioi_self
  have hInt_Ioo : IntegrableOn (fun u : ℝ =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u))) (Set.Ioo 0 u₀) μ :=
    hInt_Ioo_theta.congr (ae_restrict_of_forall_mem measurableSet_Ioo hpoisson)
  -- 2. Integrability on `[u₀, ∞)`
  have hInt_Ici : IntegrableOn (fun u : ℝ =>
      classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ici u₀) μ :=
    hInt_Ioi.mono_set (fun u hu => lt_of_lt_of_le hu₀ hu)
  -- 3. Global Weyl inverse-moment identity
  have hweyl :
      ∫ u in Set.Ioi 0,
        torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) ∂μ =
      weylLeadingTerm d Λ α t := by
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
    have hp : 0 < (d : ℝ) / 2 := half_pos hd_pos
    let C : ℝ := torusCovolume Λ * ((4 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * t ^ (-((d : ℝ) / α))
    have hrew : ∀ u ∈ Set.Ioi (0 : ℝ),
        torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) =
          C * u ^ (-((d : ℝ) / 2)) := by
      intro u hu
      have h4π : 0 < 4 * Real.pi := by positivity
      have htpow : 0 < t ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos ht _
      rw [Real.mul_rpow (mul_pos h4π htpow).le hu.le,
        Real.mul_rpow h4π.le htpow.le,
        ← Real.rpow_mul ht.le,
        show (2 : ℝ) / α * (-(d : ℝ) / 2) = -((d : ℝ) / α) by field_simp [hα0.ne'],
        neg_div, Real.rpow_neg h4π.le]
      dsimp [C]
      ring
    rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hrew),
      integral_const_mul,
      stableSubordinator_neg_moment α hα0 μ hμ ((d : ℝ) / 2) hp,
      show 2 * ((d : ℝ) / 2) / α = (d : ℝ) / α by ring]
    unfold weylLeadingTerm weylConstant
    dsimp [C]
    have h4πp : (4 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hΓd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
    field_simp [h4πp, hα0.ne', hΓd]
  -- 4. Scale-split dual trace identity
  have hsplit :
      fractionalHeatTrace Λ α t =
        (∫ u in Set.Ioo 0 u₀,
          torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
            (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ) +
        (∫ u in Set.Ici u₀,
          classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ) := by
    have hpart : Set.Ioo (0 : ℝ) u₀ ∪ Set.Ici u₀ = Set.Ioi 0 := by
      ext u
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact lt_of_lt_of_le hu₀ h2
      · intro h0
        rcases lt_or_ge u u₀ with hlt | hge
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr hge
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) u₀) (Set.Ici u₀) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      exact not_lt_of_ge hu2 hu1.2
    rw [hsub, ← hpart, setIntegral_union hdisj measurableSet_Ici hInt_Ioo_theta hInt_Ici]
    congr 1
    exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hpoisson)
  exact ⟨hInt_Ioo, hInt_Ici, hweyl, hsplit⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : FractionalTorusHeatTrace.IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t)
    (u₀ : ℝ) (hu₀ : 0 < u₀) :
    IntegrableOn (fun u : ℝ =>
      FractionalTorusHeatTrace.torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        (1 + FractionalTorusHeatTrace.dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u))) (Set.Ioo 0 u₀) μ ∧
    IntegrableOn (fun u : ℝ =>
      FractionalTorusHeatTrace.classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ici u₀) μ ∧
    (∫ u in Set.Ioi 0,
      FractionalTorusHeatTrace.torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) ∂μ =
      FractionalTorusHeatTrace.weylLeadingTerm d Λ α t) ∧
    FractionalTorusHeatTrace.fractionalHeatTrace Λ α t =
      (∫ u in Set.Ioo 0 u₀,
        FractionalTorusHeatTrace.torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
          (1 + FractionalTorusHeatTrace.dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ) +
      (∫ u in Set.Ici u₀,
        FractionalTorusHeatTrace.classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ) := by
  exact FractionalTorusHeatTrace.scale_split_dual_trace_identity_proof d hd Λ α hα0 hα2 μ hμ t ht u₀ hu₀
