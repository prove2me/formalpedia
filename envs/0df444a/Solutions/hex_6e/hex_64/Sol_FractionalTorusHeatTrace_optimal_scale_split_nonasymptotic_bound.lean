-- Prove2me | solution 1 for FractionalTorusHeatTrace.optimal_scale_split_nonasymptotic_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T07:06:42.27115+00:00
-- url     : https://prove2.me/submissions/b3643a3b-21b6-4f3b-98f9-7640a20b7473

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Theorems.hex_bd.hex_bd.Thm_FractionalTorusHeatTrace_scale_split_dual_trace_identity
import Theorems.hex_45.hex_60.Thm_FractionalTorusHeatTrace_classicalThetaTrace_poisson_identity
import Theorems.hex_92.hex_52.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_lmin_pos
import Theorems.hex_75.hex_35.Thm_FractionalTorusHeatTrace_summable_exp_neg_mul_norm_sq_lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

/-- Elementary zero-calculus peak bound: for `p > 0`, `c > 0`, and `x ≥ 1`,
`x^p * exp(-c * x) ≤ max 1 ((p / (e * c))^p * exp p) * exp(-c)`. -/
private lemma rpow_mul_exp_neg_le_peak (p c x : ℝ) (hp : 0 < p) (hc : 0 < c) (hx : 1 ≤ x) :
    x ^ p * Real.exp (-c * x) ≤
      max 1 ((p / (Real.exp 1 * c)) ^ p * Real.exp p) * Real.exp (-c) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsimp : (p / (Real.exp 1 * c)) ^ p * Real.exp p = (p / c) ^ p := by
    have hdiv : p / (Real.exp 1 * c) = (p / c) / Real.exp 1 := by ring
    rw [hdiv, Real.div_rpow (div_nonneg hp.le hc.le) (Real.exp_pos 1).le,
      Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul,
      div_mul_cancel₀ _ (Real.exp_pos p).ne']
  rw [hsimp]
  have hfac : x ^ p * Real.exp (-c * x) = (x ^ p * Real.exp (-c * (x - 1))) * Real.exp (-c) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfac]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hlhs : x ^ p * Real.exp (-c * (x - 1)) = Real.exp (p * Real.log x - c * (x - 1)) := by
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
    congr 1
    ring
  rw [hlhs]
  by_cases hpc : p ≤ c
  · refine le_trans ?_ (le_max_left 1 ((p / c) ^ p))
    rw [Real.exp_le_one_iff]
    have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    have h1 : p * Real.log x ≤ p * (x - 1) := mul_le_mul_of_nonneg_left hlog hp.le
    have h2 : p * (x - 1) ≤ c * (x - 1) := mul_le_mul_of_nonneg_right hpc (sub_nonneg.mpr hx)
    linarith
  · push Not at hpc
    refine le_trans ?_ (le_max_right 1 ((p / c) ^ p))
    rw [Real.rpow_def_of_pos (div_pos hp hc)]
    refine Real.exp_le_exp.mpr ?_
    have hy0 : 0 < c * x / p := by positivity
    have hlog := Real.log_le_sub_one_of_pos hy0
    have hmul : p * Real.log (c * x / p) ≤ c * x - p := by
      have h1 := mul_le_mul_of_nonneg_left hlog hp.le
      have hcalc : p * (c * x / p - 1) = c * x - p := by field_simp [hp.ne']
      linarith
    have hlog_eq : Real.log (c * x / p) = Real.log x - Real.log (p / c) := by
      have hrew : c * x / p = x / (p / c) := by field_simp [hc.ne', hp.ne']
      rw [hrew, Real.log_div hx0.ne' (div_pos hp hc).ne']
    rw [hlog_eq] at hmul
    linarith

/-- Markov tail bound for the `(α/2)`-stable subordinator measure:
`μ([u₀, ∞)) ≤ min 1 (2 * u₀^(-α/2))` for all `u₀ > 0`. -/
private lemma stableSubordinator_tail_bound
    (α : ℝ) (_hα0 : 0 < α)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (u₀ : ℝ) (hu₀ : 0 < u₀) :
    (μ (Set.Ici u₀)).toReal ≤ min 1 (2 * (u₀⁻¹) ^ (α / 2)) := by
  have : IsProbabilityMeasure μ := hμ.isProb
  refine le_min ?_ ?_
  · calc
      (μ (Set.Ici u₀)).toReal ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp
  · let lam : ℝ := u₀⁻¹
    have hlam : 0 < lam := inv_pos.mpr hu₀
    have hae_pos : ∀ᵐ u ∂μ, 0 < u := by
      rw [ae_iff]
      simpa [Set.Iic, not_lt] using hμ.supported_pos
    have hint_exp : Integrable (fun u : ℝ => Real.exp (-lam * u)) μ := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1 ?_
      filter_upwards [hae_pos] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hmarkov : (1 - Real.exp (-1)) * (μ (Set.Ici u₀)).toReal ≤
        ∫ u : ℝ, (1 - Real.exp (-lam * u)) ∂μ := by
      have hlhs : (1 - Real.exp (-1)) * (μ (Set.Ici u₀)).toReal =
          ∫ u : ℝ, (Set.Ici u₀).indicator (fun _ => 1 - Real.exp (-1)) u ∂μ := by
        rw [integral_indicator measurableSet_Ici]
        simp only [setIntegral_const, smul_eq_mul, Measure.real]
        ring
      rw [hlhs]
      refine integral_mono_ae
        ((integrable_const _).indicator measurableSet_Ici)
        ((integrable_const 1).sub hint_exp) ?_
      filter_upwards [hae_pos] with u hu
      by_cases hu0 : u₀ ≤ u
      · simp only [Set.indicator, Set.mem_Ici, if_pos hu0]
        have hle : -lam * u ≤ -1 := by
          have h1 : 1 ≤ lam * u := by
            dsimp [lam]
            rw [inv_mul_eq_div, one_le_div hu₀]
            exact hu0
          linarith
        linarith [Real.exp_le_exp.mpr hle]
      · simp only [Set.indicator, Set.mem_Ici, if_neg hu0]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hsub : ∫ u : ℝ, (1 - Real.exp (-lam * u)) ∂μ = 1 - Real.exp (-lam ^ (α / 2)) := by
      rw [integral_sub (integrable_const 1) hint_exp, hμ.laplace lam hlam.le]
      simp [Measure.real]
    rw [hsub] at hmarkov
    have hexp_lb : 1 - lam ^ (α / 2) ≤ Real.exp (-lam ^ (α / 2)) := by
      linarith [Real.add_one_le_exp (-lam ^ (α / 2))]
    have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by norm_num) h2
      linarith
    have hmu_nonneg : 0 ≤ (μ (Set.Ici u₀)).toReal := ENNReal.toReal_nonneg
    have hstep : (1 / 2 : ℝ) * (μ (Set.Ici u₀)).toReal ≤ lam ^ (α / 2) := by
      calc
        (1 / 2 : ℝ) * (μ (Set.Ici u₀)).toReal
            ≤ (1 - Real.exp (-1)) * (μ (Set.Ici u₀)).toReal :=
              mul_le_mul_of_nonneg_right hhalf hmu_nonneg
        _ ≤ 1 - Real.exp (-lam ^ (α / 2)) := hmarkov
        _ ≤ lam ^ (α / 2) := by linarith
    linarith

theorem optimal_scale_split_nonasymptotic_bound_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t) :
    let u₀ := optimalScaleCutoff Λ α t
    let lΛ := shortestNonzeroLength Λ
    let lDual := shortestNonzeroLength (dualLattice Λ)
    Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-Real.pi * (lDual / lΛ) * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2))) ∧
    Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-Real.pi * (lΛ / lDual) * (‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lDual ^ 2))) ∧
    IntegrableOn (fun u : ℝ =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ioo 0 u₀) μ ∧
    IntegrableOn (fun u : ℝ =>
      spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ici u₀) μ ∧
    (∫ u in Set.Ioo 0 u₀,
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
      torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
        spatialPeakFactor d Λ * spatialGaussianFactor Λ *
        Real.exp (-Real.pi * lΛ * lDual)) ∧
    (∫ u in Set.Ici u₀,
      spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
      spectralGaussianFactor Λ * Real.exp (-Real.pi * lΛ * lDual) *
        min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)) ∧
    |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t| ≤
      (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
          spatialPeakFactor d Λ * spatialGaussianFactor Λ +
        spectralGaussianFactor Λ *
          min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)) *
        Real.exp (-Real.pi * lΛ * lDual) +
      (1 + torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) *
        min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t) := by
  dsimp only
  set lΛ : ℝ := shortestNonzeroLength Λ
  set lDual : ℝ := shortestNonzeroLength (dualLattice Λ)
  set u₀ : ℝ := optimalScaleCutoff Λ α t
  have hu₀_eq : u₀ = (lΛ / (4 * Real.pi * lDual)) * t ^ (-(2 : ℝ) / α) := rfl
  obtain ⟨hdiscDual, hlatDual, _, hlΛ_pos, hlDual_pos, hlΛ_le, _⟩ :=
    dualLattice_isZLattice_and_lmin_pos d hd Λ
  have : DiscreteTopology (dualLattice Λ) := hdiscDual
  have : IsZLattice ℝ (dualLattice Λ) := hlatDual
  have : IsProbabilityMeasure μ := hμ.isProb
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  have hu₀_pos : 0 < u₀ := by
    rw [hu₀_eq]
    have htpow : 0 < t ^ (-(2 : ℝ) / α) := Real.rpow_pos_of_pos ht _
    positivity
  -- Nonnegativity of `torusCovolume Λ` via Poisson inversion at `s = 1`
  have hcov_nonneg : 0 ≤ torusCovolume Λ := by
    have hp1 := classicalThetaTrace_poisson_identity d hd Λ 1 one_pos
    have hth_nonneg : 0 ≤ classicalThetaTrace Λ 1 :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    have hfac1 : 0 < (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hfac2 : 0 < 1 + dualSpatialNonzeroSum Λ 1 := by
      have hsp : 0 ≤ dualSpatialNonzeroSum Λ 1 :=
        tsum_nonneg fun _ => (Real.exp_pos _).le
      linarith
    have hprod_pos : 0 < (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ 1) :=
      mul_pos hfac1 hfac2
    have heq : classicalThetaTrace Λ 1 =
        torusCovolume Λ * ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ 1)) := by
      rw [hp1.2.2.2]
      ring
    nlinarith
  -- Balancing scale `s₀ = t^(2/α) * u₀ = lΛ / (4π lDual)`
  have hs₀_eq : t ^ ((2 : ℝ) / α) * u₀ = lΛ / (4 * Real.pi * lDual) := by
    rw [hu₀_eq]
    have hcancel : t ^ ((2 : ℝ) / α) * t ^ (-(2 : ℝ) / α) = 1 := by
      rw [← Real.rpow_add ht, show (2 : ℝ) / α + -(2 : ℝ) / α = 0 by ring, Real.rpow_zero]
    calc
      t ^ ((2 : ℝ) / α) * (lΛ / (4 * Real.pi * lDual) * t ^ (-(2 : ℝ) / α))
          = (lΛ / (4 * Real.pi * lDual)) * (t ^ ((2 : ℝ) / α) * t ^ (-(2 : ℝ) / α)) := by ring
      _ = lΛ / (4 * Real.pi * lDual) := by rw [hcancel, mul_one]
  -- 1. Summability of the spatial Gaussian factor
  have hsum_spatial : Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-Real.pi * (lDual / lΛ) * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2))) := by
    have hbase : Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
        Real.exp (-(Real.pi * (lDual / lΛ)) * ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2)) :=
      (summable_exp_neg_mul_norm_sq_lattice d hd Λ
        (Real.pi * (lDual / lΛ)) (by positivity)).comp_injective Subtype.val_injective
    have hmul := hbase.mul_left (Real.exp (Real.pi * lΛ * lDual))
    have heq : (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
        Real.exp (Real.pi * lΛ * lDual) *
          Real.exp (-(Real.pi * (lDual / lΛ)) * ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2)) =
        (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
          Real.exp (-Real.pi * (lDual / lΛ) * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2))) := by
      ext n
      rw [← Real.exp_add]
      congr 1
      field_simp [hlΛ_pos.ne']
      ring
    rw [← heq]
    exact hmul
  -- 2. Summability of the spectral Gaussian factor
  have hsum_spectral : Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-Real.pi * (lΛ / lDual) * (‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lDual ^ 2))) := by
    have hbase : Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
        Real.exp (-(Real.pi * (lΛ / lDual)) * ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)) :=
      (summable_exp_neg_mul_norm_sq_lattice d hd (dualLattice Λ)
        (Real.pi * (lΛ / lDual)) (by positivity)).comp_injective Subtype.val_injective
    have hmul := hbase.mul_left (Real.exp (Real.pi * lΛ * lDual))
    have heq : (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
        Real.exp (Real.pi * lΛ * lDual) *
          Real.exp (-(Real.pi * (lΛ / lDual)) * ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)) =
        (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
          Real.exp (-Real.pi * (lΛ / lDual) * (‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lDual ^ 2))) := by
      ext k
      rw [← Real.exp_add]
      congr 1
      field_simp [hlDual_pos.ne']
      ring
    rw [← heq]
    exact hmul
  -- Scale-split identity and baseline integrability from Milestone 5
  obtain ⟨hInt_Ioo_full, hInt_Ici_theta, hweyl_int, hsplit⟩ :=
    scale_split_dual_trace_identity d hd Λ α hα0 hα2 μ hμ t ht u₀ hu₀_pos
  let W : ℝ → ℝ := fun u =>
    torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2)
  have hW_meas : AEStronglyMeasurable W μ :=
    (measurable_const.mul
      ((measurable_const.mul measurable_id).pow_const (-(d : ℝ) / 2))).aestronglyMeasurable
  have hW_nonneg : ∀ u : ℝ, 0 < u → 0 ≤ W u := by
    intro u hu
    dsimp [W]
    have hbase : 0 < 4 * Real.pi * t ^ ((2 : ℝ) / α) * u := by
      have htpow : 0 < t ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos ht _
      positivity
    exact mul_nonneg hcov_nonneg (Real.rpow_nonneg hbase.le _)
  -- Integrability of `W` on `(0, u₀)` by comparison with `W * (1 + dualSpatialNonzeroSum)`
  have hInt_Ioo_W : IntegrableOn W (Set.Ioo 0 u₀) μ := by
    refine hInt_Ioo_full.mono' hW_meas.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
    have hW0 : 0 ≤ W u := hW_nonneg u hu.1
    have hsp0 : 0 ≤ dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hW0]
    dsimp [W]
    nlinarith
  -- 3. Integrability of the spatial remainder integrand on `(0, u₀)`
  have hInt_Ioo_sp : IntegrableOn (fun u : ℝ =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ioo 0 u₀) μ := by
    convert hInt_Ioo_full.sub hInt_Ioo_W using 1
    ext u
    dsimp [W]
    ring
  -- 4. Integrability of the spectral remainder integrand on `[u₀, ∞)`
  have htheta_eq_Ici : ∀ u ∈ Set.Ici u₀,
      classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) =
        1 + spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) := by
    intro u hu
    have hs : 0 < t ^ ((2 : ℝ) / α) * u :=
      mul_pos (Real.rpow_pos_of_pos ht _) (lt_of_lt_of_le hu₀_pos hu)
    exact (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs).2.2.1
  have hInt_Ici_spec : IntegrableOn (fun u : ℝ =>
      spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ici u₀) μ := by
    refine (hInt_Ici_theta.sub (integrable_const (1 : ℝ))).congr
      (ae_restrict_of_forall_mem measurableSet_Ici fun u hu => ?_)
    dsimp only [Pi.sub_apply]
    linarith [htheta_eq_Ici u hu]
  -- Pointwise bound and integrability of `W` on `[u₀, ∞)`
  have hW_le_Ici : ∀ u ∈ Set.Ici u₀,
      W u ≤ torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) := by
    intro u hu
    dsimp [W]
    refine mul_le_mul_of_nonneg_left ?_ hcov_nonneg
    have h4πs₀ : 4 * Real.pi * (t ^ ((2 : ℝ) / α) * u₀) = lΛ / lDual := by
      rw [hs₀_eq]
      field_simp [Real.pi_ne_zero, hlDual_pos.ne']
    have hle : lΛ / lDual ≤ 4 * Real.pi * t ^ ((2 : ℝ) / α) * u := by
      rw [← h4πs₀, mul_assoc (4 * Real.pi)]
      have hpos : 0 ≤ 4 * Real.pi * t ^ ((2 : ℝ) / α) := by
        have htpow : 0 < t ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos ht _
        positivity
      rw [← mul_assoc (4 * Real.pi), ← mul_assoc (4 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hu hpos
    have hrpow_le : (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) ≤
        (lΛ / lDual) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hlΛ_pos hlDual_pos) hle (by linarith)
    have hrew : (lΛ / lDual) ^ (-(d : ℝ) / 2) = (lDual / lΛ) ^ ((d : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg (div_nonneg hlΛ_pos.le hlDual_pos.le),
        ← Real.inv_rpow (div_nonneg hlΛ_pos.le hlDual_pos.le), inv_div]
    linarith
  have hInt_Ici_W : IntegrableOn W (Set.Ici u₀) μ := by
    refine (integrable_const (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2))).mono'
      hW_meas.restrict (ae_restrict_of_forall_mem measurableSet_Ici fun u hu => ?_)
    have hW0 : 0 ≤ W u := hW_nonneg u (lt_of_lt_of_le hu₀_pos hu)
    rw [Real.norm_eq_abs, abs_of_nonneg hW0]
    exact hW_le_Ici u hu
  -- Tail probability bound at `u₀`
  let tailB : ℝ := min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)
  have htail_bound : (μ (Set.Ici u₀)).toReal ≤ tailB := by
    have hbase := stableSubordinator_tail_bound α hα0 μ hμ u₀ hu₀_pos
    have hu₀_inv_pow : (u₀⁻¹) ^ (α / 2) = (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t := by
      have hinv : u₀⁻¹ = (4 * Real.pi * lDual / lΛ) * t ^ ((2 : ℝ) / α) := by
        rw [hu₀_eq, mul_inv, inv_div, ← Real.rpow_neg ht.le]
        congr 2
        ring
      rw [hinv, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _),
        ← Real.rpow_mul ht.le, show (2 : ℝ) / α * (α / 2) = 1 by field_simp [hα0.ne'],
        Real.rpow_one]
    dsimp [tailB]
    simpa [hu₀_inv_pow, mul_assoc] using hbase
  -- 5. Small-`u` spatial integral bound
  have hbound_Ioo :
      ∫ u in Set.Ioo 0 u₀,
        torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
          dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
      torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
        spatialPeakFactor d Λ * spatialGaussianFactor Λ *
        Real.exp (-Real.pi * lΛ * lDual) := by
    let Msp : ℝ := torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
      spatialPeakFactor d Λ * spatialGaussianFactor Λ *
      Real.exp (-Real.pi * lΛ * lDual)
    have hGsp_nonneg : 0 ≤ spatialGaussianFactor Λ :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    have hMsp_nonneg : 0 ≤ Msp := by
      dsimp [Msp]
      have hpeak : 0 ≤ spatialPeakFactor d Λ := le_trans zero_le_one (le_max_left _ _)
      have hpow : 0 ≤ (lDual / lΛ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcov_nonneg hpow) hpeak) hGsp_nonneg)
        (Real.exp_pos _).le
    have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) u₀,
        torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
          dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ≤ Msp := by
      intro u hu
      have hu0 : 0 < u := hu.1
      have hult : u < u₀ := hu.2
      let x : ℝ := u₀ / u
      have hx1 : 1 ≤ x := (one_le_div hu0).mpr hult.le
      have hx0 : 0 < x := div_pos hu₀_pos hu0
      have hs_pos : 0 < t ^ ((2 : ℝ) / α) * u := mul_pos (Real.rpow_pos_of_pos ht _) hu0
      have hs_eq : t ^ ((2 : ℝ) / α) * u = lΛ / (4 * Real.pi * lDual * x) := by
        have hux : u = u₀ / x := by dsimp [x]; field_simp [hu0.ne', hu₀_pos.ne']
        calc
          t ^ ((2 : ℝ) / α) * u
              = (t ^ ((2 : ℝ) / α) * u₀) / x := by rw [hux]; ring
          _ = (lΛ / (4 * Real.pi * lDual)) / x := by rw [hs₀_eq]
          _ = lΛ / (4 * Real.pi * lDual * x) := by ring
      have hpref : (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) =
          (lDual / lΛ) ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) := by
        have hbase : 4 * Real.pi * t ^ ((2 : ℝ) / α) * u = (lΛ / lDual) / x := by
          rw [mul_assoc (4 * Real.pi), hs_eq]
          field_simp [Real.pi_ne_zero, hlDual_pos.ne', hx0.ne']
        rw [hbase, neg_div, Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity)]
        have hinv : ((lΛ / lDual) / x)⁻¹ = (lDual / lΛ) * x := by
          field_simp [hlΛ_pos.ne', hlDual_pos.ne', hx0.ne']
        rw [hinv, Real.mul_rpow (by positivity) hx0.le]
      have hsum_u : Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
          Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u)))) :=
        (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs_pos).2.1
      have hSsp_le : dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ≤
          Real.exp (-(Real.pi * lΛ * lDual) * x) * spatialGaussianFactor Λ := by
        rw [dualSpatialNonzeroSum, spatialGaussianFactor, ← tsum_mul_left]
        refine hasSum_le (fun n => ?_) hsum_u.hasSum (hsum_spatial.mul_left _).hasSum
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hn_le : lΛ ≤ ‖(n : EuclideanSpace ℝ (Fin d))‖ := hlΛ_le (n.1 : EuclideanSpace ℝ (Fin d)) n.1.2 n.2
        have hsq_nonneg : 0 ≤ ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2 := by
          have : lΛ ^ 2 ≤ ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
            pow_le_pow_left₀ hlΛ_pos.le hn_le 2
          linarith
        have hexp_eq : -‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u)) =
            -(Real.pi * lΛ * lDual) * x +
              (-Real.pi * (lDual / lΛ) * x * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2)) := by
          rw [hs_eq]
          field_simp [Real.pi_ne_zero, hlΛ_pos.ne', hlDual_pos.ne', hx0.ne']
          ring
        rw [hexp_eq]
        have hc0 : 0 ≤ Real.pi * (lDual / lΛ) * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2) := by
          positivity
        have hstep : Real.pi * (lDual / lΛ) * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2) ≤
            Real.pi * (lDual / lΛ) * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2) * x := by
          nlinarith
        linarith
      have hpeak := rpow_mul_exp_neg_le_peak ((d : ℝ) / 2) (Real.pi * lΛ * lDual) x
        (half_pos hd_pos) (by positivity) hx1
      have hpeak' : x ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi * lΛ * lDual) * x) ≤
          spatialPeakFactor d Λ * Real.exp (-Real.pi * lΛ * lDual) := by
        unfold spatialPeakFactor
        have harg : (d : ℝ) / 2 / (Real.exp 1 * (Real.pi * lΛ * lDual)) =
            (d : ℝ) / (2 * Real.exp 1 * (Real.pi * lΛ * lDual)) := by ring
        have hneg : -(Real.pi * lΛ * lDual) = -Real.pi * lΛ * lDual := by ring
        rw [← harg, ← hneg]
        exact hpeak
      rw [hpref]
      have hfac_nonneg : 0 ≤ torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) :=
        mul_nonneg hcov_nonneg (Real.rpow_nonneg (by positivity) _)
      calc
        torusCovolume Λ * ((lDual / lΛ) ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2)) *
            dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)
            ≤ torusCovolume Λ * ((lDual / lΛ) ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2)) *
                (Real.exp (-(Real.pi * lΛ * lDual) * x) * spatialGaussianFactor Λ) := by
              refine mul_le_mul_of_nonneg_left hSsp_le ?_
              exact mul_nonneg hcov_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (Real.rpow_nonneg hx0.le _))
        _ = (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) * spatialGaussianFactor Λ) *
              (x ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi * lΛ * lDual) * x)) := by ring
        _ ≤ (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) * spatialGaussianFactor Λ) *
              (spatialPeakFactor d Λ * Real.exp (-Real.pi * lΛ * lDual)) :=
              mul_le_mul_of_nonneg_left hpeak' (mul_nonneg hfac_nonneg hGsp_nonneg)
        _ = Msp := by dsimp [Msp]; ring
    have hint_le : ∫ u in Set.Ioo 0 u₀,
          torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
            dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
        (μ (Set.Ioo 0 u₀)).toReal * Msp := by
      have h := integral_mono_ae hInt_Ioo_sp (integrable_const Msp)
        (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
      simpa only [setIntegral_const, smul_eq_mul, Measure.real] using h
    have hmu_le1 : (μ (Set.Ioo 0 u₀)).toReal ≤ 1 := by
      calc
        (μ (Set.Ioo 0 u₀)).toReal ≤ (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp
    calc
      ∫ u in Set.Ioo 0 u₀,
          torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
            dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ
          ≤ (μ (Set.Ioo 0 u₀)).toReal * Msp := hint_le
      _ ≤ 1 * Msp := mul_le_mul_of_nonneg_right hmu_le1 hMsp_nonneg
      _ = Msp := one_mul Msp
  -- 6. Large-`u` spectral integral bound
  have hbound_Ici :
      ∫ u in Set.Ici u₀, spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
      spectralGaussianFactor Λ * Real.exp (-Real.pi * lΛ * lDual) * tailB := by
    let Mspec : ℝ := spectralGaussianFactor Λ * Real.exp (-Real.pi * lΛ * lDual)
    have hMspec_nonneg : 0 ≤ Mspec :=
      mul_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    have hpt : ∀ u ∈ Set.Ici u₀,
        spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ≤ Mspec := by
      intro u hu
      have hs_pos : 0 < t ^ ((2 : ℝ) / α) * u :=
        mul_pos (Real.rpow_pos_of_pos ht _) (lt_of_lt_of_le hu₀_pos hu)
      have hs_ge : lΛ / (4 * Real.pi * lDual) ≤ t ^ ((2 : ℝ) / α) * u := by
        rw [← hs₀_eq]
        exact mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos ht _).le
      have hsum_u : Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
          Real.exp (-4 * Real.pi ^ 2 * (t ^ ((2 : ℝ) / α) * u) *
            ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)) :=
        (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs_pos).1.comp_injective
          Subtype.val_injective
      dsimp [Mspec]
      rw [spectralNonzeroSum, spectralGaussianFactor, mul_comm _ (Real.exp (-Real.pi * lΛ * lDual)),
        ← tsum_mul_left]
      refine hasSum_le (fun k => ?_) hsum_u.hasSum (hsum_spectral.mul_left _).hasSum
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcoeff_nonneg : 0 ≤ 4 * Real.pi ^ 2 * ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
        positivity
      have hle1 : -4 * Real.pi ^ 2 * (t ^ ((2 : ℝ) / α) * u) *
            ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
          -4 * Real.pi ^ 2 * (lΛ / (4 * Real.pi * lDual)) *
            ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hs_ge hcoeff_nonneg
        linarith
      have heq1 : -4 * Real.pi ^ 2 * (lΛ / (4 * Real.pi * lDual)) *
            ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
          -Real.pi * lΛ * lDual +
            -Real.pi * (lΛ / lDual) * (‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lDual ^ 2) := by
        field_simp [Real.pi_ne_zero, hlDual_pos.ne']
        ring
      linarith
    have hint_le : ∫ u in Set.Ici u₀, spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
        (μ (Set.Ici u₀)).toReal * Mspec := by
      have h := integral_mono_ae hInt_Ici_spec (integrable_const Mspec)
        (ae_restrict_of_forall_mem measurableSet_Ici hpt)
      simpa only [setIntegral_const, smul_eq_mul, Measure.real] using h
    calc
      ∫ u in Set.Ici u₀, spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ
          ≤ (μ (Set.Ici u₀)).toReal * Mspec := hint_le
      _ = Mspec * (μ (Set.Ici u₀)).toReal := mul_comm _ _
      _ ≤ Mspec * tailB := mul_le_mul_of_nonneg_left htail_bound hMspec_nonneg
  -- 7. Uniform non-asymptotic Weyl error bound
  have hbound_weyl :
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t| ≤
        (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
            spatialPeakFactor d Λ * spatialGaussianFactor Λ +
          spectralGaussianFactor Λ * tailB) *
          Real.exp (-Real.pi * lΛ * lDual) +
        (1 + torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) * tailB := by
    have hpart : Set.Ioo (0 : ℝ) u₀ ∪ Set.Ici u₀ = Set.Ioi 0 := by
      ext u
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact lt_of_lt_of_le hu₀_pos h2
      · intro h0
        rcases lt_or_ge u u₀ with hlt | hge
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr hge
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) u₀) (Set.Ici u₀) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      exact not_lt_of_ge hu2 hu1.2
    have hweyl_split : weylLeadingTerm d Λ α t =
        (∫ u in Set.Ioo 0 u₀, W u ∂μ) + (∫ u in Set.Ici u₀, W u ∂μ) := by
      rw [← hweyl_int, ← hpart, setIntegral_union hdisj measurableSet_Ici hInt_Ioo_W hInt_Ici_W]
    have hIoo_split :
        ∫ u in Set.Ioo 0 u₀,
          torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
            (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ =
        (∫ u in Set.Ioo 0 u₀, W u ∂μ) +
        (∫ u in Set.Ioo 0 u₀,
          torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
            dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ) := by
      rw [← integral_add hInt_Ioo_W hInt_Ioo_sp]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp [W]
      ring
    have hIci_split :
        ∫ u in Set.Ici u₀, classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ =
        (μ (Set.Ici u₀)).toReal +
        (∫ u in Set.Ici u₀, spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ) := by
      have h1 : ∫ u in Set.Ici u₀, classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ =
          ∫ u in Set.Ici u₀, (1 + spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ :=
        integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ici htheta_eq_Ici)
      rw [h1, integral_add (integrable_const (1 : ℝ)) hInt_Ici_spec]
      simp only [setIntegral_const, smul_eq_mul, Measure.real, mul_one]
    let A : ℝ := ∫ u in Set.Ioo 0 u₀,
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ
    let B : ℝ := ∫ u in Set.Ici u₀, spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ
    let C : ℝ := (μ (Set.Ici u₀)).toReal
    let D : ℝ := ∫ u in Set.Ici u₀, W u ∂μ
    have hdiff : fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t = A + B + C - D := by
      rw [hsplit, hIoo_split, hIci_split, hweyl_split]
      dsimp [A, B, C, D]
      ring
    have hA0 : 0 ≤ A := integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
      mul_nonneg (hW_nonneg u hu.1) (tsum_nonneg fun _ => (Real.exp_pos _).le))
    have hB0 : 0 ≤ B := integral_nonneg_of_ae (ae_of_all _ fun _ =>
      tsum_nonneg fun _ => (Real.exp_pos _).le)
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    have hD0 : 0 ≤ D := integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ici fun u hu =>
      hW_nonneg u (lt_of_lt_of_le hu₀_pos hu))
    have habs : |A + B + C - D| ≤ A + B + C + D :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hD_bound : D ≤ torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) * tailB := by
      have h1 : D ≤ C * (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) := by
        have h := integral_mono_ae hInt_Ici_W
          (integrable_const (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)))
          (ae_restrict_of_forall_mem measurableSet_Ici hW_le_Ici)
        simpa only [setIntegral_const, smul_eq_mul, Measure.real] using h
      have hfac0 : 0 ≤ torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) :=
        mul_nonneg hcov_nonneg (Real.rpow_nonneg (by positivity) _)
      calc
        D ≤ (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) * C := by linarith
        _ ≤ (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) * tailB :=
              mul_le_mul_of_nonneg_left htail_bound hfac0
    rw [hdiff]
    linarith [habs, hbound_Ioo, hbound_Ici, htail_bound, hD_bound]
  exact ⟨hsum_spatial, hsum_spectral, hInt_Ioo_sp, hInt_Ici_spec,
    hbound_Ioo, hbound_Ici, hbound_weyl⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : FractionalTorusHeatTrace.IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t) :
    let u₀ := FractionalTorusHeatTrace.optimalScaleCutoff Λ α t
    let lΛ := FractionalTorusHeatTrace.shortestNonzeroLength Λ
    let lDual := FractionalTorusHeatTrace.shortestNonzeroLength (FractionalTorusHeatTrace.dualLattice Λ)
    Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-Real.pi * (lDual / lΛ) * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lΛ ^ 2))) ∧
    Summable (fun k : { k : FractionalTorusHeatTrace.dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-Real.pi * (lΛ / lDual) * (‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 - lDual ^ 2))) ∧
    IntegrableOn (fun u : ℝ =>
      FractionalTorusHeatTrace.torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        FractionalTorusHeatTrace.dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ioo 0 u₀) μ ∧
    IntegrableOn (fun u : ℝ =>
      FractionalTorusHeatTrace.spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) (Set.Ici u₀) μ ∧
    (∫ u in Set.Ioo 0 u₀,
      FractionalTorusHeatTrace.torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        FractionalTorusHeatTrace.dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
      FractionalTorusHeatTrace.torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
        FractionalTorusHeatTrace.spatialPeakFactor d Λ * FractionalTorusHeatTrace.spatialGaussianFactor Λ *
        Real.exp (-Real.pi * lΛ * lDual)) ∧
    (∫ u in Set.Ici u₀,
      FractionalTorusHeatTrace.spectralNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ≤
      FractionalTorusHeatTrace.spectralGaussianFactor Λ * Real.exp (-Real.pi * lΛ * lDual) *
        min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)) ∧
    |FractionalTorusHeatTrace.fractionalHeatTrace Λ α t - FractionalTorusHeatTrace.weylLeadingTerm d Λ α t| ≤
      (FractionalTorusHeatTrace.torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
          FractionalTorusHeatTrace.spatialPeakFactor d Λ * FractionalTorusHeatTrace.spatialGaussianFactor Λ +
        FractionalTorusHeatTrace.spectralGaussianFactor Λ *
          min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)) *
        Real.exp (-Real.pi * lΛ * lDual) +
      (1 + FractionalTorusHeatTrace.torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) *
        min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t) := by
  exact FractionalTorusHeatTrace.optimal_scale_split_nonasymptotic_bound_proof d hd Λ α hα0 hα2 μ hμ t ht