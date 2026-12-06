-- Prove2me | solution 1 for Loeffen2008.Full.erlang_numerical_certificates
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T02:29:12.503044+00:00
-- url     : https://prove2.me/submissions/6168d0bf-be91-4764-9d4e-0718b1629429

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_8d.hex_a1.Thm_Loeffen2008_Full_erlang_scale_formula
import Theorems.hex_87.hex_9a.Thm_Loeffen2008_Full_erlang_barrier_locations
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace ErlangGeneratorCert

/-! ## Part 1: Compact moment recovery and jump-measure uniqueness on `(-∞, 0)` -/

private theorem continuous_integral_cc {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] :
    Continuous (fun f : C(K, ℝ) => ∫ x, f x ∂μ) := by
  let toLp := ContinuousMap.toLp (E := ℝ) 1 μ ℝ
  have h := (L1.integralCLM (α := K) (E := ℝ) (μ := μ)).continuous.comp toLp.continuous
  refine h.congr ?_
  intro f
  change L1.integralCLM (toLp f) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp _ f)

private theorem unitInterval_measure_eq_of_moments
    {μ ν : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ n : ℕ, (∫ x, (x.1 : ℝ) ^ n ∂μ) = (∫ x, (x.1 : ℝ) ^ n ∂ν)) :
    μ = ν := by
  let I := Set.Icc (0 : ℝ) 1
  have hpoly (p : Polynomial ℝ) :
      (∫ x : I, p.eval x.1 ∂μ) = (∫ x : I, p.eval x.1 ∂ν) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hpcont : Continuous (fun x : I => p.eval x.1) := p.continuous.comp continuous_subtype_val
      have hqcont : Continuous (fun x : I => q.eval x.1) := q.continuous.comp continuous_subtype_val
      simp only [Polynomial.eval_add]
      rw [integral_add (hpcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hqcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          integral_add (hpcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hqcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      let g : I → ℝ := fun x => x.1 ^ n
      rw [integral_const_mul (μ := μ) a g, integral_const_mul (μ := ν) a g]
      exact congrArg (a * ·) (hm n)
  let S : Set C(I, ℝ) := {f | ∫ x, f x ∂μ = ∫ x, f x ∂ν}
  have hclosed : IsClosed S := isClosed_eq (continuous_integral_cc μ) (continuous_integral_cc ν)
  have hsub : (polynomialFunctions I : Set C(I, ℝ)) ⊆ S := by
    rw [polynomialFunctions_coe]
    rintro f ⟨p, rfl⟩
    exact hpoly p
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact closure_minimal hsub hclosed
    (continuousMap_mem_polynomialFunctions_closure 0 1 f.toContinuousMap)

private abbrev NegativeHalfLine := Set.Iio (0 : ℝ)

private def expUnit (y : NegativeHalfLine) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp y.1, (Real.exp_pos _).le, (Real.exp_lt_one_iff.mpr y.2).le⟩

private def expWeight (y : NegativeHalfLine) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - Real.exp y.1) ^ 2)

private theorem expUnit_embedding : MeasurableEmbedding expUnit := by
  have : PolishSpace NegativeHalfLine := isOpen_Iio.polishSpace
  have hc : Continuous expUnit :=
    (Real.continuous_exp.comp continuous_subtype_val).subtype_mk _
  exact hc.measurableEmbedding (fun x y h => Subtype.ext (Real.exp_injective (congrArg Subtype.val h)))

private theorem expWeight_measurable : Measurable expWeight := by
  unfold expWeight; fun_prop

private theorem expWeight_ne_zero (y : NegativeHalfLine) : expWeight y ≠ 0 := by
  have h : 0 < 1 - Real.exp y.1 := sub_pos.mpr (Real.exp_lt_one_iff.mpr y.2)
  exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos h)).ne'

private theorem negative_measure_eq_of_weighted_moments {μ ν : Measure NegativeHalfLine}
    [IsFiniteMeasure (μ.withDensity expWeight)] [IsFiniteMeasure (ν.withDensity expWeight)]
    (hm : ∀ n : ℕ, (∫ y, (Real.exp y.1) ^ n ∂(μ.withDensity expWeight)) =
      (∫ y, (Real.exp y.1) ^ n ∂(ν.withDensity expWeight))) :
    μ = ν := by
  have hmap :
      (μ.withDensity expWeight).map expUnit = (ν.withDensity expWeight).map expUnit := by
    apply unitInterval_measure_eq_of_moments
    intro n
    have hmeas : Measurable (fun x : Set.Icc (0 : ℝ) 1 => (x.1 : ℝ) ^ n) := by fun_prop
    rw [integral_map expUnit_embedding.measurable.aemeasurable hmeas.aestronglyMeasurable,
        integral_map expUnit_embedding.measurable.aemeasurable hmeas.aestronglyMeasurable]
    exact hm n
  have hweighted := expUnit_embedding.map_injective hmap
  have hz (τ : Measure NegativeHalfLine) : ∀ᵐ y ∂τ, expWeight y ≠ 0 :=
    Filter.Eventually.of_forall expWeight_ne_zero
  have ht (τ : Measure NegativeHalfLine) : ∀ᵐ y ∂τ, expWeight y ≠ ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top)
  calc
    μ = (μ.withDensity expWeight).withDensity (fun y => (expWeight y)⁻¹) :=
      (withDensity_inv_same expWeight_measurable (hz μ) (ht μ)).symm
    _ = (ν.withDensity expWeight).withDensity (fun y => (expWeight y)⁻¹) := by rw [hweighted]
    _ = ν := withDensity_inv_same expWeight_measurable (hz ν) (ht ν)

private def jumpCutoff (y : NegativeHalfLine) : ℝ :=
  if (-1 : ℝ) < y.1 then y.1 else 0

private def jumpKernel (t : ℝ) (y : NegativeHalfLine) : ℝ :=
  Real.exp (t * y.1) - 1 - t * jumpCutoff y

private theorem jumpKernel_measurable (t : ℝ) : Measurable (jumpKernel t) := by
  have hcut : Measurable jumpCutoff := by
    unfold jumpCutoff
    exact Measurable.ite (measurableSet_lt measurable_const measurable_subtype_coe)
      measurable_subtype_coe measurable_const
  unfold jumpKernel
  fun_prop

private theorem exp_remainder_bound {z : ℝ} (hz : z ≤ 0) :
    ‖Real.exp z - 1 - z‖ ≤ z ^ 2 := by
  by_cases h : ‖z‖ ≤ 1
  · simpa only [Real.norm_eq_abs, sq_abs] using Real.norm_exp_sub_one_sub_id_le h
  · have hz1 : 1 ≤ -z := by
      rw [Real.norm_eq_abs, abs_of_nonpos hz] at h
      exact le_of_lt (lt_of_not_ge h)
    have lo : 0 ≤ Real.exp z - 1 - z := by linarith [Real.add_one_le_exp z]
    rw [Real.norm_eq_abs, abs_of_nonneg lo]
    have hi : Real.exp z ≤ 1 := Real.exp_le_one_iff.mpr hz
    have hm := mul_le_mul_of_nonneg_right hz1 (neg_nonneg.mpr hz)
    nlinarith only [hi, hm]

private theorem jumpKernel_domination {t : ℝ} (ht : 0 ≤ t) (y : NegativeHalfLine) :
    ‖jumpKernel t y‖ ≤ (1 + t ^ 2) * min 1 (y.1 ^ 2) := by
  have hy : (y.1 : ℝ) < 0 := y.2
  have hz : t * y.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hy.le
  unfold jumpKernel jumpCutoff
  split_ifs with h
  · have hsq : y.1 ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (show 0 ≤ y.1 + 1 by linarith) (show 0 ≤ 1 - y.1 by linarith)]
    rw [min_eq_right hsq]
    apply (exp_remainder_bound hz).trans
    nlinarith only [sq_nonneg (y.1 : ℝ)]
  · have hsq : 1 ≤ y.1 ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ -1 - y.1 by linarith) (show 0 ≤ 1 - y.1 by linarith)]
    rw [min_eq_left hsq, mul_zero, sub_zero, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hz))]
    linarith [Real.exp_nonneg (t * y.1), sq_nonneg t]

private theorem expWeight_le (y : NegativeHalfLine) :
    expWeight y ≤ ENNReal.ofReal (min 1 (y.1 ^ 2)) := by
  have he := (Real.exp_lt_one_iff.mpr y.2).le
  have h0 := sub_nonneg.mpr he
  apply ENNReal.ofReal_le_ofReal
  refine le_min ?_ ?_
  · simpa using pow_le_pow_left₀ h0 (show 1 - Real.exp y.1 ≤ 1 by linarith [Real.exp_nonneg y.1]) 2
  · simpa using pow_le_pow_left₀ h0
      (show 1 - Real.exp y.1 ≤ -y.1 by linarith [Real.add_one_le_exp y.1]) 2

private abbrev FiniteLevyWeight (μ : Measure NegativeHalfLine) : Prop :=
  ∫⁻ y, ENNReal.ofReal (min 1 (y.1 ^ 2)) ∂μ < ∞

private theorem jumpKernel_integrable {μ : Measure NegativeHalfLine}
    (hμ : FiniteLevyWeight μ) {t : ℝ} (ht : 0 ≤ t) : Integrable (jumpKernel t) μ := by
  have hm : Measurable (fun y : NegativeHalfLine => min 1 (y.1 ^ 2)) := by fun_prop
  have hg : Integrable (fun y : NegativeHalfLine => min 1 (y.1 ^ 2)) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable ?_).1 hμ.ne
    exact Filter.Eventually.of_forall (fun _ => le_min zero_le_one (sq_nonneg _))
  exact (hg.const_mul (1 + t ^ 2)).mono' (jumpKernel_measurable t).aestronglyMeasurable
    (Filter.Eventually.of_forall (jumpKernel_domination ht))

private theorem jumpKernel_secondDifference {μ : Measure NegativeHalfLine} (hμ : FiniteLevyWeight μ)
    (n : ℕ) :
    (∫ y, (Real.exp y.1) ^ n ∂(μ.withDensity expWeight)) =
      (∫ y, jumpKernel ((n + 2 : ℕ) : ℝ) y ∂μ) -
        (2 : ℝ) * (∫ y, jumpKernel ((n + 1 : ℕ) : ℝ) y ∂μ) +
        (∫ y, jumpKernel (n : ℝ) y ∂μ) := by
  have h2 := jumpKernel_integrable hμ (t := ((n + 2 : ℕ) : ℝ)) (by positivity)
  have h1 := jumpKernel_integrable hμ (t := ((n + 1 : ℕ) : ℝ)) (by positivity)
  have h0 := jumpKernel_integrable hμ (t := (n : ℝ)) (by positivity)
  have h1' := h1.const_mul 2
  rw [integral_withDensity_eq_integral_toReal_smul expWeight_measurable
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
      ← integral_const_mul 2 (jumpKernel ((n + 1 : ℕ) : ℝ)),
      ← integral_sub h2 h1', ← integral_add
        (f := fun y => jumpKernel ((n + 2 : ℕ) : ℝ) y - 2 * jumpKernel ((n + 1 : ℕ) : ℝ) y)
        (h2.sub h1') h0]
  apply integral_congr_ae
  filter_upwards with y
  rw [show (expWeight y).toReal = (1 - Real.exp y.1) ^ 2 from ENNReal.toReal_ofReal (sq_nonneg _)]
  simp only [smul_eq_mul, jumpKernel, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_mul, one_mul,
             Real.exp_add, Real.exp_nat_mul]
  rw [show (2 : ℝ) * y.1 = y.1 + y.1 by ring, Real.exp_add]
  ring

private theorem negative_measure_eq_of_affine_jump_difference {μ ν : Measure NegativeHalfLine}
    (hμ : FiniteLevyWeight μ) (hν : FiniteLevyWeight ν) (c : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t →
      (∫ y, jumpKernel t y ∂μ) - (∫ y, jumpKernel t y ∂ν) = c * t) :
    μ = ν := by
  have : IsFiniteMeasure (μ.withDensity expWeight) :=
    isFiniteMeasure_withDensity ((lt_of_le_of_lt (lintegral_mono expWeight_le) hμ).ne)
  have : IsFiniteMeasure (ν.withDensity expWeight) :=
    isFiniteMeasure_withDensity ((lt_of_le_of_lt (lintegral_mono expWeight_le) hν).ne)
  apply negative_measure_eq_of_weighted_moments
  intro n
  rw [jumpKernel_secondDifference hμ, jumpKernel_secondDifference hν]
  have h2 := h ((n + 2 : ℕ) : ℝ) (by positivity)
  have h1 := h ((n + 1 : ℕ) : ℝ) (by positivity)
  have h0 := h (n : ℝ) (by positivity)
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_add] at h2 h1 ⊢
  linear_combination h2 - 2 * h1 + h0

/-! ## Part 2: Elementary Erlang-2 improper integrals and Lévy-triplet identification -/

private lemma integrableOn_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-(a * u))) (Ioi t) := by
  have hbase : IntegrableOn (fun u : ℝ => Real.exp (-(a / 2) * u)) (Ioi t) :=
    integrableOn_exp_mul_Ioi (by linarith) t
  refine (hbase.const_mul (2 / a)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_trans ht (le_of_lt hu)
  have h1 : a / 2 * u ≤ Real.exp (a / 2 * u) := by linarith [Real.add_one_le_exp (a / 2 * u)]
  have h2 : u ≤ (2 / a) * Real.exp (a / 2 * u) := by
    have : (2 / a) * (a / 2 * u) = u := by field_simp
    nlinarith [div_pos zero_lt_two ha]
  have hexp : Real.exp (-(a * u)) = Real.exp (-(a / 2 * u)) * Real.exp (-(a / 2) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le), hexp]
  have hprod : Real.exp (a / 2 * u) * Real.exp (-(a / 2 * u)) = 1 := by
    rw [← Real.exp_add]; simp
  calc u * (Real.exp (-(a / 2 * u)) * Real.exp (-(a / 2) * u))
      ≤ ((2 / a) * Real.exp (a / 2 * u)) * (Real.exp (-(a / 2 * u)) * Real.exp (-(a / 2) * u)) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = (2 / a) * Real.exp (-(a / 2) * u) := by
        calc _ = (2 / a) * (Real.exp (a / 2 * u) * Real.exp (-(a / 2 * u))) * Real.exp (-(a / 2) * u) := by ring
          _ = (2 / a) * Real.exp (-(a / 2) * u) := by rw [hprod, mul_one]

private lemma integrableOn_sq_mul_exp_neg_Ioi (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ => u ^ 2 * Real.exp (-u)) (Ioi t) := by
  have hbase : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u)) (Ioi t) :=
    integrableOn_exp_mul_Ioi (by norm_num) t
  refine (hbase.const_mul 16).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_trans ht (le_of_lt hu)
  have h1 : u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
  have h2 : (u / 4) ^ 2 ≤ (Real.exp (u / 4)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (Real.exp (u / 4)) ^ 2 = Real.exp (u / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h4 : u ^ 2 ≤ 16 * Real.exp (u / 2) := by linarith [h2, h3]
  have hexp : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(1 / 2 : ℝ) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le), hexp]
  calc u ^ 2 * (Real.exp (-(u / 2)) * Real.exp (-(1 / 2 : ℝ) * u))
      ≤ (16 * Real.exp (u / 2)) * (Real.exp (-(u / 2)) * Real.exp (-(1 / 2 : ℝ) * u)) :=
        mul_le_mul_of_nonneg_right h4 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = 16 * Real.exp (-(1 / 2 : ℝ) * u) := by
        calc _ = 16 * (Real.exp (u / 2) * Real.exp (-(u / 2))) * Real.exp (-(1 / 2 : ℝ) * u) := by ring
          _ = 16 * Real.exp (-(1 / 2 : ℝ) * u) := by rw [hprod, mul_one]

private lemma tendsto_poly_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun u : ℝ => u ^ k * Real.exp (-(a * u))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (a * u) ^ k * Real.exp (-(a * u))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop ha)
  have h2 := h1.const_mul ((a ^ k)⁻¹)
  simp only [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards with u
  rw [mul_pow]
  have hak : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
  field_simp [hak]

private lemma integral_u_exp_neg_Ioi {a : ℝ} (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in Ioi t, u * Real.exp (-(a * u))) = (a⁻¹ * t + a⁻¹ ^ 2) * Real.exp (-(a * t)) := by
  let F : ℝ → ℝ := fun u => -(a⁻¹ * u + a⁻¹ ^ 2) * Real.exp (-(a * u))
  have hderiv : ∀ u ∈ Ici t, HasDerivAt F (u * Real.exp (-(a * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x => -(a⁻¹ * x + a⁻¹ ^ 2)) (-a⁻¹) u := by
      have h0 : HasDerivAt (fun x => a⁻¹ * x + a⁻¹ ^ 2) a⁻¹ u := by
        simpa using ((hasDerivAt_id u).const_mul a⁻¹).add_const (a⁻¹ ^ 2)
      exact h0.fun_neg
    have h2 : HasDerivAt (fun x => Real.exp (-(a * x))) (Real.exp (-(a * u)) * (-a)) u := by
      have h0 : HasDerivAt (fun x => -(a * x)) (-a) u := by
        simpa using ((hasDerivAt_id u).const_mul a).fun_neg
      exact h0.exp
    have hm := h1.fun_mul h2
    have heq : (-a⁻¹) * Real.exp (-(a * u)) + -(a⁻¹ * u + a⁻¹ ^ 2) * (Real.exp (-(a * u)) * -a) =
        u * Real.exp (-(a * u)) := by
      field_simp [ha.ne']; ring
    rwa [heq] at hm
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht1 := (tendsto_poly_exp_neg ha 1).const_mul (-a⁻¹)
    have ht0 := (tendsto_poly_exp_neg ha 0).const_mul (-(a⁻¹ ^ 2))
    have hsum := ht1.add ht0
    simp only [mul_zero, add_zero, pow_one, pow_zero, one_mul] at hsum
    refine hsum.congr (fun u => ?_)
    dsimp [F]; ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_Ioi ha t ht) htend
  dsimp [F] at hres
  linarith

private lemma integral_u_sq_exp_neg_Ioi (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in Ioi t, u ^ 2 * Real.exp (-u)) = (t ^ 2 + 2 * t + 2) * Real.exp (-t) := by
  let F : ℝ → ℝ := fun u => -(u ^ 2 + 2 * u + 2) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici t, HasDerivAt F (u ^ 2 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x => -(x ^ 2 + 2 * x + 2)) (-(2 * u + 2)) u := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa [pow_one] using hasDerivAt_pow 2 u
      have hl : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact ((hp.fun_add hl).add_const 2).fun_neg
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      have h0 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).fun_neg
      exact h0.exp
    have hm := h1.fun_mul h2
    have heq : -(2 * u + 2) * Real.exp (-u) + -(u ^ 2 + 2 * u + 2) * (Real.exp (-u) * -1) =
        u ^ 2 * Real.exp (-u) := by ring
    rwa [heq] at hm
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht2 := (tendsto_poly_exp_neg zero_lt_one 2).const_mul (-1 : ℝ)
    have ht1 := (tendsto_poly_exp_neg zero_lt_one 1).const_mul (-2 : ℝ)
    have ht0 := (tendsto_poly_exp_neg zero_lt_one 0).const_mul (-2 : ℝ)
    have hsum := (ht2.add ht1).add ht0
    simp only [mul_zero, add_zero, one_mul, pow_one, pow_zero] at hsum
    refine hsum.congr (fun u => ?_)
    dsimp [F]; ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_sq_mul_exp_neg_Ioi t ht) htend
  dsimp [F] at hres
  linarith

private def erlangDensity (y : ℝ) : ℝ :=
  if y < 0 then 10 * (-y) * Real.exp y else 0

private def erlangMeasure : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (erlangDensity y))

private lemma erlangDensity_nonneg (y : ℝ) : 0 ≤ erlangDensity y := by
  unfold erlangDensity
  split_ifs with h
  · have : 0 ≤ -y := by linarith
    positivity
  · exact le_rfl

private lemma erlangDensity_measurable : Measurable erlangDensity := by
  unfold erlangDensity
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const

private lemma erlangWeight_measurable : Measurable (fun y => ENNReal.ofReal (erlangDensity y)) :=
  ENNReal.measurable_ofReal.comp erlangDensity_measurable

private lemma volume_restrict_Iio_eq_map_neg :
    (volume : Measure ℝ).restrict (Iio (0 : ℝ)) =
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map (Homeomorph.neg ℝ) := by
  have hpre : (Homeomorph.neg ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp [Homeomorph.neg]
  rw [← hpre, ← Measure.restrict_map (Homeomorph.neg ℝ).measurable measurableSet_Iio]
  have hvol : (volume : Measure ℝ).map (Homeomorph.neg ℝ) = volume := Measure.map_neg_eq_self (volume : Measure ℝ)
  rw [hvol]

private lemma setIntegral_erlangMeasure_Iio (f : ℝ → ℝ) :
    (∫ y in Iio (0 : ℝ), f y ∂erlangMeasure) =
      ∫ u in Ioi (0 : ℝ), f (-u) * (10 * u * Real.exp (-u)) := by
  unfold erlangMeasure
  rw [restrict_withDensity measurableSet_Iio,
      integral_withDensity_eq_integral_toReal_smul erlangWeight_measurable
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hcongr : (∫ y in Iio (0 : ℝ), (ENNReal.ofReal (erlangDensity y)).toReal • f y) =
      ∫ y in Iio (0 : ℝ), f y * (10 * (-y) * Real.exp y) := by
    refine setIntegral_congr_fun measurableSet_Iio (fun y hy => ?_)
    rw [ENNReal.toReal_ofReal (erlangDensity_nonneg y), smul_eq_mul]
    have hlt : y < 0 := hy
    simp [erlangDensity, hlt, mul_comm]
  rw [hcongr, volume_restrict_Iio_eq_map_neg, (Homeomorph.neg ℝ).measurableEmbedding.integral_map]
  simp [Homeomorph.neg]

private lemma integrableOn_erlangMeasure_Iio_iff (f : ℝ → ℝ) :
    IntegrableOn f (Iio (0 : ℝ)) erlangMeasure ↔
      IntegrableOn (fun u : ℝ => f (-u) * (10 * u * Real.exp (-u))) (Ioi (0 : ℝ)) := by
  unfold IntegrableOn erlangMeasure
  rw [restrict_withDensity measurableSet_Iio,
      integrable_withDensity_iff erlangWeight_measurable
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have h1 : Integrable (fun y => f y * (ENNReal.ofReal (erlangDensity y)).toReal) (volume.restrict (Iio (0 : ℝ))) ↔
      Integrable (fun y => f y * (10 * (-y) * Real.exp y)) (volume.restrict (Iio (0 : ℝ))) := by
    refine integrable_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    rw [ENNReal.toReal_ofReal (erlangDensity_nonneg y)]
    have hlt : y < 0 := hy
    simp [erlangDensity, hlt]
  rw [h1]
  rw [volume_restrict_Iio_eq_map_neg, (Homeomorph.neg ℝ).measurableEmbedding.integrable_map_iff]
  simp [Function.comp_def, Homeomorph.neg]

private lemma erlang_laplace_jump (t : ℝ) (ht : 0 ≤ t) :
    (∫ y in Iio (0 : ℝ), (Real.exp (t * y) - 1) ∂erlangMeasure) =
      10 / (1 + t) ^ 2 - 10 := by
  rw [setIntegral_erlangMeasure_Iio]
  have hsub : (fun u : ℝ => (Real.exp (t * -u) - 1) * (10 * u * Real.exp (-u))) =
      (fun u : ℝ => 10 * (u * Real.exp (-((1 + t) * u))) - 10 * (u * Real.exp (-(1 * u)))) := by
    ext u
    have h1 : Real.exp (t * -u) * Real.exp (-u) = Real.exp (-((1 + t) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-u) = Real.exp (-(1 * u)) := by congr 1; ring
    calc (Real.exp (t * -u) - 1) * (10 * u * Real.exp (-u))
        = 10 * (u * (Real.exp (t * -u) * Real.exp (-u))) - 10 * (u * Real.exp (-u)) := by ring
      _ = 10 * (u * Real.exp (-((1 + t) * u))) - 10 * (u * Real.exp (-(1 * u))) := by rw [h1, h2]
  rw [hsub, integral_sub ((integrableOn_mul_exp_neg_Ioi (by linarith) 0 le_rfl).const_mul 10)
        ((integrableOn_mul_exp_neg_Ioi zero_lt_one 0 le_rfl).const_mul 10),
      integral_const_mul, integral_const_mul,
      integral_u_exp_neg_Ioi (by linarith) 0 le_rfl,
      integral_u_exp_neg_Ioi zero_lt_one 0 le_rfl]
  have hpos : (1 + t) ≠ 0 := by linarith
  simp only [mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one, inv_one, one_pow]
  field_simp [hpos]

private lemma erlang_cutoff_integrable :
    IntegrableOn (fun y : ℝ => y * (Ioo (-1 : ℝ) 1).indicator 1 y) (Iio (0 : ℝ)) erlangMeasure := by
  rw [integrableOn_erlangMeasure_Iio_iff]
  refine ((integrableOn_sq_mul_exp_neg_Ioi 0 le_rfl).const_mul 10).mono' ?_ ?_
  · have hmeas : Measurable (fun u : ℝ => (-u) * (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (-u) * (10 * u * Real.exp (-u))) := by
      have hind : Measurable (fun u : ℝ => (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (-u)) :=
        (measurable_const.indicator measurableSet_Ioo).comp measurable_neg
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hnorm : |(Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (-u)| ≤ 1 := by
      by_cases h : -u ∈ Ioo (-1 : ℝ) 1
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hu0,
        abs_of_nonneg (by positivity : 0 ≤ 10 * u * Real.exp (-u))]
    calc u * |(Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (-u)| * (10 * u * Real.exp (-u))
        ≤ u * 1 * (10 * u * Real.exp (-u)) := by gcongr
      _ = 10 * (u ^ 2 * Real.exp (-u)) := by ring

private lemma erlang_finiteLevyWeight :
    FiniteLevyWeight (erlangMeasure.comap (Subtype.val : NegativeHalfLine → ℝ)) := by
  have hemb : MeasurableEmbedding (Subtype.val : NegativeHalfLine → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Iio
  have hsupp : erlangMeasure (Iio (0 : ℝ))ᶜ = 0 := by
    unfold erlangMeasure
    rw [withDensity_apply _ measurableSet_Iio.compl]
    have h0 : ∀ y ∈ (Iio (0 : ℝ))ᶜ, ENNReal.ofReal (erlangDensity y) = 0 := by
      intro y hy
      have hge : ¬ y < 0 := hy
      simp [erlangDensity, hge]
    rw [setLIntegral_congr_fun measurableSet_Iio.compl h0]
    simp
  unfold FiniteLevyWeight
  rw [← lintegral_map (f := fun y : ℝ => ENNReal.ofReal (min 1 (y ^ 2)))
        (by fun_prop) hemb.measurable, hemb.map_comap]
  rw [Subtype.range_coe_subtype]
  change (∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (min 1 (y ^ 2)) ∂erlangMeasure) < ∞
  have hle : (∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (min 1 (y ^ 2)) ∂erlangMeasure) ≤
      ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (1 : ℝ) ∂erlangMeasure :=
    setLIntegral_mono' measurableSet_Iio (fun y _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  refine lt_of_le_of_lt hle ?_
  have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iio (0 : ℝ)) erlangMeasure := by
    rw [integrableOn_erlangMeasure_Iio_iff]
    have h1 := (integrableOn_mul_exp_neg_Ioi zero_lt_one 0 le_rfl).const_mul (10 : ℝ)
    refine h1.congr (Filter.Eventually.of_forall (fun u => ?_))
    simp [mul_assoc]
  exact ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => zero_le_one))).mpr hint).lt_top

private lemma identify_erlang_triplet
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hs : X.σ = 7 / 5)
    (hψ : ∀ u : ℝ, 0 ≤ u → X.ψ u = (107 / 5) * u - 10 + 10 / (1 + u) ^ 2 + (7 / 5) ^ 2 * u ^ 2 / 2) :
    X.ν.restrict (Iio (0 : ℝ)) = erlangMeasure.restrict (Iio (0 : ℝ)) ∧
      X.c - ∫ y in Iio (0 : ℝ), y * (Ioo (-1 : ℝ) 1).indicator 1 y ∂erlangMeasure = 107 / 5 := by
  have hemb : MeasurableEmbedding (Subtype.val : NegativeHalfLine → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Iio
  let μ : Measure NegativeHalfLine := X.ν.comap Subtype.val
  let ν : Measure NegativeHalfLine := erlangMeasure.comap Subtype.val
  have hμ_map : μ.map Subtype.val = X.ν.restrict (Iio (0 : ℝ)) := by
    rw [hemb.map_comap]; simp [Subtype.range_coe_subtype]; rfl
  have hν_map : ν.map Subtype.val = erlangMeasure.restrict (Iio (0 : ℝ)) := by
    rw [hemb.map_comap]; simp [Subtype.range_coe_subtype]; rfl
  have hμ_fin : FiniteLevyWeight μ := by
    unfold FiniteLevyWeight
    rw [← lintegral_map (f := fun y : ℝ => ENNReal.ofReal (min 1 (y ^ 2)))
          (by fun_prop) hemb.measurable, hμ_map]
    exact lt_of_le_of_lt (lintegral_mono_set (subset_univ _)) (by simpa using X.ν_integrable)
  have hν_fin : FiniteLevyWeight ν := erlang_finiteLevyWeight
  have hbridge (τ : Measure ℝ) (t : ℝ) :
      (∫ y, jumpKernel t y ∂(τ.comap (Subtype.val : NegativeHalfLine → ℝ))) =
        ∫ y in Iio (0 : ℝ), (Real.exp (t * y) - 1 - t * y * (Ioo (-1 : ℝ) 1).indicator 1 y) ∂τ := by
    let g : ℝ → ℝ := fun y => Real.exp (t * y) - 1 - t * y * (Ioo (-1 : ℝ) 1).indicator 1 y
    have hcomp : ∀ y : NegativeHalfLine, jumpKernel t y = g y.1 := by
      intro y
      have hy0 : y.1 < 0 := y.2
      unfold jumpKernel jumpCutoff g
      by_cases h1 : (-1 : ℝ) < y.1
      · have hmem : y.1 ∈ Ioo (-1 : ℝ) 1 := ⟨h1, by linarith⟩
        simp [h1, Set.indicator_of_mem hmem]
      · simp [h1]
    simp_rw [hcomp]
    rw [← hemb.integral_map, hemb.map_comap]
    simp [Subtype.range_coe_subtype]; rfl
  set Icut : ℝ := ∫ y in Iio (0 : ℝ), y * (Ioo (-1 : ℝ) 1).indicator 1 y ∂erlangMeasure
  have hν_val (t : ℝ) (ht : 0 ≤ t) :
      (∫ y, jumpKernel t y ∂ν) = 10 / (1 + t) ^ 2 - 10 - t * Icut := by
    rw [hbridge erlangMeasure t]
    have h1 : IntegrableOn (fun y : ℝ => Real.exp (t * y) - 1) (Iio (0 : ℝ)) erlangMeasure := by
      rw [integrableOn_erlangMeasure_Iio_iff]
      have hsub : (fun u : ℝ => (Real.exp (t * -u) - 1) * (10 * u * Real.exp (-u))) =
          (fun u : ℝ => 10 * (u * Real.exp (-((1 + t) * u))) - 10 * (u * Real.exp (-(1 * u)))) := by
        ext u
        have he1 : Real.exp (t * -u) * Real.exp (-u) = Real.exp (-((1 + t) * u)) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-u) = Real.exp (-(1 * u)) := by congr 1; ring
        calc (Real.exp (t * -u) - 1) * (10 * u * Real.exp (-u))
            = 10 * (u * (Real.exp (t * -u) * Real.exp (-u))) - 10 * (u * Real.exp (-u)) := by ring
          _ = 10 * (u * Real.exp (-((1 + t) * u))) - 10 * (u * Real.exp (-(1 * u))) := by rw [he1, he2]
      rw [hsub]
      exact ((integrableOn_mul_exp_neg_Ioi (by linarith) 0 le_rfl).const_mul 10).sub
            ((integrableOn_mul_exp_neg_Ioi zero_lt_one 0 le_rfl).const_mul 10)
    have h2 : IntegrableOn (fun y : ℝ => t * (y * (Ioo (-1 : ℝ) 1).indicator 1 y)) (Iio (0 : ℝ)) erlangMeasure :=
      erlang_cutoff_integrable.const_mul t
    have hrew : (fun y : ℝ => Real.exp (t * y) - 1 - t * y * (Ioo (-1 : ℝ) 1).indicator 1 y) =
        fun y => (Real.exp (t * y) - 1) - t * (y * (Ioo (-1 : ℝ) 1).indicator 1 y) := by
      ext y; ring
    rw [hrew, integral_sub h1 h2, integral_const_mul, erlang_laplace_jump t ht]
  have hdiff (t : ℝ) (ht : 0 ≤ t) :
      (∫ y, jumpKernel t y ∂μ) - (∫ y, jumpKernel t y ∂ν) = (107 / 5 - X.c + Icut) * t := by
    rw [hbridge X.ν t, hν_val t ht]
    have hψt := hψ t ht
    unfold SpectrallyNegativeLevy.ψ laplaceExponent at hψt
    rw [hs] at hψt
    linarith
  have hμν : μ = ν := negative_measure_eq_of_affine_jump_difference hμ_fin hν_fin (107 / 5 - X.c + Icut) hdiff
  refine ⟨?_, ?_⟩
  · rw [← hμ_map, ← hν_map, hμν]
  · have h1 := hdiff 1 zero_le_one
    rw [hμν, sub_self] at h1
    linarith

/-! ## Part 3: Coarse 4-root enclosure and `W(a) / W'(a) ≤ 33 / 10` for `s = 7 / 5` -/

private def quartic14 {F : Type*} [Field F] (u : F) : F :=
  ((107 / 5) * u - 10 - 1 / 10 + (49 / 50) * u ^ 2) * (1 + u) ^ 2 + 10

private lemma quartic14_factor {F : Type*} [Field F] [CharZero F] (r : Fin 4 → F)
    (hr : Function.Injective r) (hz : ∀ i, quartic14 (r i) = 0) :
    ∀ u : F, quartic14 u = (49 / 50 : F) * ∏ i, (u - r i) := by
  classical
  let k : F := 49 / 50
  have hk : k ≠ 0 := by norm_num [k]
  let p : Polynomial F :=
    Polynomial.C k * Polynomial.X ^ 4 + Polynomial.C (2 * k + 107 / 5) * Polynomial.X ^ 3 +
    Polynomial.C (k + 2 * (107 / 5) - (10 + 1 / 10)) * Polynomial.X ^ 2 +
    Polynomial.C (107 / 5 - 2 * (10 + 1 / 10)) * Polynomial.X - Polynomial.C (1 / 10)
  let g : Polynomial F := Polynomial.C k * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (r i))
  have he (u : F) : p.eval u = quartic14 u := by
    simp only [p, k, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
               Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, quartic14]
    ring
  have hg (u : F) : g.eval u = k * ∏ i, (u - r i) := by
    simp [g, Polynomial.eval_prod]
  have hp : p.degree = 4 := by
    simp only [p]
    compute_degree!
  have hp' : p.leadingCoeff = k := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hp]
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
               Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  have hm : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))
  have hd : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (r i))).degree = 4 := by
    rw [Polynomial.degree_prod]; simp
  have hdiv : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (r i))) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i _ => Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, he, hz i]))
    intro i _ j _ hij
    exact Polynomial.pairwise_coprime_X_sub_C hr hij
  rcases hdiv with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; rw [hq, Polynomial.degree_zero] at hp; exact absurd hp (by decide)
  have hqdeg : q.degree = 0 := by
    have := congrArg Polynomial.degree hq
    rw [hp, Polynomial.degree_mul, hd] at this
    exact WithBot.add_left_cancel (by decide : (4 : WithBot ℕ) ≠ ⊥) (by simpa using this.symm)
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hqdeg
  have hlc : q.coeff 0 = k := by
    have h1 := congrArg Polynomial.leadingCoeff hq
    rw [hp', Polynomial.leadingCoeff_mul, hm.leadingCoeff, one_mul, hqC, Polynomial.leadingCoeff_C] at h1
    exact h1.symm
  have hpg : p = g := by rw [hq, hqC, hlc, mul_comm]
  intro u
  rw [← he u, hpg, hg u]

private lemma roots14_coarse :
    ∃ r : Fin 4 → ℝ,
      r 0 ∈ Ioo (-223 / 10 : ℝ) (-2229 / 100) ∧
      r 1 ∈ Ioo (-151 / 100 : ℝ) (-149 / 100) ∧
      r 2 ∈ Ioo (-157 / 2000 : ℝ) (-31 / 400) ∧
      r 3 ∈ Ioo (39 / 1000 : ℝ) (79 / 2000) ∧
      (∀ i, quartic14 (r i) = 0) := by
  have hcont : Continuous (quartic14 (F := ℝ)) := by unfold quartic14; fun_prop
  have find_root : ∀ a b : ℝ, a < b →
      ((quartic14 a < 0 ∧ 0 < quartic14 b) ∨ (0 < quartic14 a ∧ quartic14 b < 0)) →
      ∃ x ∈ Ioo a b, quartic14 x = 0 := by
    intro a b hab hsign
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h0 : (0 : ℝ) ∈ Icc (quartic14 a) (quartic14 b) := ⟨ha.le, hb.le⟩
      obtain ⟨x, hx, hzx⟩ := intermediate_value_Icc hab.le hcont.continuousOn h0
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
                  lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩, hzx⟩
    · have h0 : (0 : ℝ) ∈ Icc (quartic14 b) (quartic14 a) := ⟨hb.le, ha.le⟩
      obtain ⟨x, hx, hzx⟩ := intermediate_value_Icc' hab.le hcont.continuousOn h0
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
                  lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩, hzx⟩
  obtain ⟨r0, hr0, hz0⟩ := find_root (-223 / 10) (-2229 / 100) (by norm_num) (Or.inr ⟨by unfold quartic14; norm_num, by unfold quartic14; norm_num⟩)
  obtain ⟨r1, hr1, hz1⟩ := find_root (-151 / 100) (-149 / 100) (by norm_num) (Or.inl ⟨by unfold quartic14; norm_num, by unfold quartic14; norm_num⟩)
  obtain ⟨r2, hr2, hz2⟩ := find_root (-157 / 2000) (-31 / 400) (by norm_num) (Or.inr ⟨by unfold quartic14; norm_num, by unfold quartic14; norm_num⟩)
  obtain ⟨r3, hr3, hz3⟩ := find_root (39 / 1000) (79 / 2000) (by norm_num) (Or.inl ⟨by unfold quartic14; norm_num, by unfold quartic14; norm_num⟩)
  refine ⟨![r0, r1, r2, r3], hr0, hr1, hr2, hr3, fun i => ?_⟩
  fin_cases i <;> assumption

private lemma exp_upper_of_lt_one {z : ℝ} (hz : z < 1) :
    Real.exp z ≤ (1 - z)⁻¹ := by
  have h1 : 0 < 1 - z := by linarith
  have h2 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  rw [Real.exp_neg] at h2
  have h3 := inv_anti₀ h1 h2
  simpa using h3

set_option maxHeartbeats 400000 in
private lemma scale_ratio_le_33_10
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (W : ℝ → ℝ) (hW : IsScaleFunction X (1 / 10) W)
    (hψ : ∀ u : ℝ, 0 ≤ u → X.ψ u = (107 / 5) * u - 10 + 10 / (1 + u) ^ 2 + (7 / 5) ^ 2 * u ^ 2 / 2)
    (a : ℝ) (ha : a ∈ Ioo (3 / 10 : ℝ) (1 / 2)) :
    0 < deriv W a ∧ divE (W a) (scaleDeriv W a) ≤ 33 / 10 := by
  obtain ⟨r, hr0, hr1, hr2, hr3, hz⟩ := roots14_coarse
  have hlt01 : r 0 < r 1 := by linarith [hr0.2, hr1.1]
  have hlt12 : r 1 < r 2 := by linarith [hr1.2, hr2.1]
  have hlt23 : r 2 < r 3 := by linarith [hr2.2, hr3.1]
  have hinj : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  let θ : Fin 4 → ℂ := fun i => (r i : ℂ)
  have hθinj : Function.Injective θ := fun i j h => hinj (Complex.ofReal_injective h)
  have hfactor : ∀ u : ℂ,
      (((107 / 5 : ℝ) : ℂ) * u - ((10 : ℝ) : ℂ) - ((1 / 10 : ℝ) : ℂ) +
        ((7 / 5 : ℝ) : ℂ) ^ 2 * u ^ 2 / 2) * (((1 : ℝ) : ℂ) + u) ^ 2 +
        ((10 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 =
      ((7 / 5 : ℝ) : ℂ) ^ 2 / 2 * ∏ j, (u - θ j) := by
    intro u
    have hq := quartic14_factor θ hθinj (fun i => by
      have hi := congrArg (fun x : ℝ => (x : ℂ)) (hz i)
      unfold quartic14 at hi ⊢
      push_cast at hi
      simpa [θ] using hi) u
    unfold quartic14 at hq
    have hlhs : (((107 / 5 : ℝ) : ℂ) * u - ((10 : ℝ) : ℂ) - ((1 / 10 : ℝ) : ℂ) +
        ((7 / 5 : ℝ) : ℂ) ^ 2 * u ^ 2 / 2) * (((1 : ℝ) : ℂ) + u) ^ 2 +
        ((10 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 =
        ((107 / 5 : ℂ) * u - 10 - 1 / 10 + (49 / 50 : ℂ) * u ^ 2) * (1 + u) ^ 2 + 10 := by
      push_cast; ring
    have hrhs : ((7 / 5 : ℝ) : ℂ) ^ 2 / 2 * ∏ j, (u - θ j) = (49 / 50 : ℂ) * ∏ j, (u - θ j) := by
      push_cast; ring
    rw [hlhs, hrhs, hq]
  have hWform := Loeffen2008.Full.erlang_scale_formula X hX hcomplete (1 / 10) (by norm_num) W hW
    (107 / 5) 10 1 (7 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by intro u hu; simpa using hψ u hu) θ hθinj hfactor
  let c : Fin 4 → ℝ := fun j =>
    (1 + r j) ^ 2 / ((49 / 50 : ℝ) * ∏ k ∈ Finset.univ.erase j, (r j - r k))
  let F : ℝ → ℝ := fun x => ∑ j : Fin 4, c j * Real.exp (r j * x)
  have hWF : ∀ x : ℝ, 0 ≤ x → W x = F x := by
    intro x hx
    rw [hWform x hx]
    simp only [F, c, θ]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hcast :
        (((1 : ℝ) : ℂ) + (r j : ℂ)) ^ 2 /
          (((7 / 5 : ℝ) : ℂ) ^ 2 / 2 * ∏ k ∈ Finset.univ.erase j, ((r j : ℂ) - (r k : ℂ))) *
          Complex.exp ((r j : ℂ) * (x : ℂ)) =
        ((c j * Real.exp (r j * x) : ℝ) : ℂ) := by
      simp only [c, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
                 Complex.ofReal_sub, Complex.ofReal_prod, Complex.ofReal_exp, Complex.ofReal_one]
      norm_num
    rw [hcast, Complex.ofReal_re]
  have hderivF : HasDerivAt F (∑ j : Fin 4, c j * r j * Real.exp (r j * a)) a := by
    have hterm : ∀ j : Fin 4, HasDerivAt (fun x => c j * Real.exp (r j * x)) (c j * r j * Real.exp (r j * a)) a := by
      intro j
      have h1 : HasDerivAt (fun x => r j * x) (r j) a := by simpa using (hasDerivAt_id a).const_mul (r j)
      have h2 := h1.exp.const_mul (c j)
      have heq : c j * (Real.exp (r j * a) * r j) = c j * r j * Real.exp (r j * a) := by ring
      rwa [heq] at h2
    simpa [F] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have hderivW : deriv W a = ∑ j : Fin 4, c j * r j * Real.exp (r j * a) := by
    have heq : W =ᶠ[𝓝 a] F := by
      filter_upwards [eventually_gt_nhds (show (0 : ℝ) < a by linarith [ha.1])] with x hx
      exact hWF x hx.le
    rw [heq.deriv_eq, hderivF.deriv]
  -- Split root-coefficient bounds cleanly (fast elaboration)
  have hc_all : c 0 < 0 ∧ 0 < c 1 ∧ c 1 ≤ 6 / 1000 ∧ c 2 ≤ -23 / 100 ∧ 269 / 1000 ≤ c 3 ∧ c 3 ≤ 278 / 1000 := by
    have hp0 : (∏ k ∈ Finset.univ.erase (0 : Fin 4), (r 0 - r k)) = (r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3) := by
      rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]; simp [mul_assoc]
    have hp1 : (∏ k ∈ Finset.univ.erase (1 : Fin 4), (r 1 - r k)) = (r 1 - r 0) * (r 1 - r 2) * (r 1 - r 3) := by
      rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]; simp [mul_assoc]
    have hp2 : (∏ k ∈ Finset.univ.erase (2 : Fin 4), (r 2 - r k)) = (r 2 - r 0) * (r 2 - r 1) * (r 2 - r 3) := by
      rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]; simp [mul_assoc]
    have hp3 : (∏ k ∈ Finset.univ.erase (3 : Fin 4), (r 3 - r k)) = (r 3 - r 0) * (r 3 - r 1) * (r 3 - r 2) := by
      rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]; simp [mul_assoc]
    have hc0_neg : c 0 < 0 := by
      dsimp [c]; rw [hp0]
      have hnum : 0 < (1 + r 0) ^ 2 := sq_pos_of_ne_zero (by linarith [hr0.2])
      have hden : (49 / 50 : ℝ) * ((r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3)) < 0 := by
        have : (r 0 - r 1) * (r 0 - r 2) > 0 := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        nlinarith
      exact div_neg_of_pos_of_neg hnum hden
    have hc1_pos : 0 < c 1 := by
      dsimp [c]; rw [hp1]
      have hnum : 0 < (1 + r 1) ^ 2 := sq_pos_of_ne_zero (by linarith [hr1.2])
      have hden : 0 < (49 / 50 : ℝ) * ((r 1 - r 0) * (r 1 - r 2) * (r 1 - r 3)) := by
        have : (r 1 - r 2) * (r 1 - r 3) > 0 := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        nlinarith
      exact div_pos hnum hden
    have hc1_le : c 1 ≤ 6 / 1000 := by
      dsimp [c]; rw [hp1]
      have hnum : (1 + r 1) ^ 2 ≤ (51 / 100 : ℝ) ^ 2 := by nlinarith [hr1.1, hr1.2]
      have h1 : 2078 / 100 ≤ r 1 - r 0 := by linarith [hr0.2, hr1.1]
      have h2 : 141 / 100 ≤ r 2 - r 1 := by linarith [hr1.2, hr2.1]
      have h3 : 1529 / 1000 ≤ r 3 - r 1 := by linarith [hr1.2, hr3.1]
      have hprod : (2078 / 100 : ℝ) * (141 / 100) * (1529 / 1000) ≤ (r 1 - r 0) * (r 1 - r 2) * (r 1 - r 3) := by
        rw [show (r 1 - r 0) * (r 1 - r 2) * (r 1 - r 3) = (r 1 - r 0) * (r 2 - r 1) * (r 3 - r 1) by ring]
        gcongr
      have hden_pos : 0 < (49 / 50 : ℝ) * ((r 1 - r 0) * (r 1 - r 2) * (r 1 - r 3)) := by linarith
      rw [div_le_iff₀ hden_pos]; linarith
    have hc2_le : c 2 ≤ -23 / 100 := by
      dsimp [c]; rw [hp2]
      have hnum : (9215 / 10000 : ℝ) ^ 2 ≤ (1 + r 2) ^ 2 := by nlinarith [hr2.1, hr2.2]
      have h1 : r 2 - r 0 ≤ 222225 / 10000 := by linarith only [hr0.1, hr2.2]
      have h2 : r 2 - r 1 ≤ 14325 / 10000 := by linarith only [hr1.1, hr2.2]
      have h3 : r 3 - r 2 ≤ 118 / 1000 := by linarith only [hr2.1, hr3.2]
      have h0a : 0 ≤ r 2 - r 0 := by linarith only [hr0.2, hr2.1]
      have h0b : 0 ≤ r 2 - r 1 := by linarith only [hr1.2, hr2.1]
      have h0c : 0 ≤ r 3 - r 2 := by linarith only [hr2.2, hr3.1]
      have hprod : (r 2 - r 0) * (r 2 - r 1) * (r 3 - r 2) ≤ (222225 / 10000 : ℝ) * (14325 / 10000) * (118 / 1000) := by
        gcongr
      have hden_neg : (49 / 50 : ℝ) * ((r 2 - r 0) * (r 2 - r 1) * (r 2 - r 3)) < 0 := by
        have : 0 < (r 2 - r 0) * (r 2 - r 1) := mul_pos (by linarith) (by linarith)
        nlinarith
      rw [div_le_iff_of_neg hden_neg]
      have hrhs : (-23 / 100 : ℝ) * (49 / 50 * ((r 2 - r 0) * (r 2 - r 1) * (r 2 - r 3))) =
          (23 / 100) * (49 / 50) * ((r 2 - r 0) * (r 2 - r 1) * (r 3 - r 2)) := by ring
      rw [hrhs]; linarith
    have hc3_ge : 269 / 1000 ≤ c 3 := by
      dsimp [c]; rw [hp3]
      have hnum : (1039 / 1000 : ℝ) ^ 2 ≤ (1 + r 3) ^ 2 := by nlinarith [hr3.1, hr3.2]
      have h1 : r 3 - r 0 ≤ 2234 / 100 := by linarith [hr0.1, hr3.2]
      have h2 : r 3 - r 1 ≤ 155 / 100 := by linarith [hr1.1, hr3.2]
      have h3 : r 3 - r 2 ≤ 118 / 1000 := by linarith [hr2.1, hr3.2]
      have h0a : 0 ≤ r 3 - r 0 := by linarith
      have h0b : 0 ≤ r 3 - r 1 := by linarith
      have h0c : 0 ≤ r 3 - r 2 := by linarith
      have hprod : (r 3 - r 0) * (r 3 - r 1) * (r 3 - r 2) ≤ (2234 / 100 : ℝ) * (155 / 100) * (118 / 1000) := by
        gcongr
      have hden_pos : 0 < (49 / 50 : ℝ) * ((r 3 - r 0) * (r 3 - r 1) * (r 3 - r 2)) := by
        have : 0 < (r 3 - r 0) * (r 3 - r 1) := mul_pos (by linarith) (by linarith)
        nlinarith
      rw [le_div_iff₀ hden_pos]; linarith
    have hc3_le : c 3 ≤ 278 / 1000 := by
      dsimp [c]; rw [hp3]
      have hnum : (1 + r 3) ^ 2 ≤ (10395 / 10000 : ℝ) ^ 2 := by nlinarith [hr3.1, hr3.2]
      have h1 : 22329 / 1000 ≤ r 3 - r 0 := by linarith [hr0.2, hr3.1]
      have h2 : 1529 / 1000 ≤ r 3 - r 1 := by linarith [hr1.2, hr3.1]
      have h3 : 1165 / 10000 ≤ r 3 - r 2 := by linarith [hr2.2, hr3.1]
      have hprod : (22329 / 1000 : ℝ) * (1529 / 1000) * (1165 / 10000) ≤ (r 3 - r 0) * (r 3 - r 1) * (r 3 - r 2) := by
        gcongr
      have hden_pos : 0 < (49 / 50 : ℝ) * ((r 3 - r 0) * (r 3 - r 1) * (r 3 - r 2)) := by linarith
      rw [div_le_iff₀ hden_pos]; linarith
    exact ⟨hc0_neg, hc1_pos, hc1_le, hc2_le, hc3_ge, hc3_le⟩
  obtain ⟨hc0_neg, hc1_pos, hc1_le, hc2_le, hc3_ge, hc3_le⟩ := hc_all
  have he1_le : Real.exp (r 1 * a) ≤ 7 / 10 := by
    have hz : r 1 * a ≤ -447 / 1000 := by nlinarith only [hr1.2, ha.1]
    calc Real.exp (r 1 * a) ≤ Real.exp (-447 / 1000) := Real.exp_le_exp.mpr hz
      _ ≤ (1 - (-447 / 1000 : ℝ))⁻¹ := exp_upper_of_lt_one (by norm_num)
      _ ≤ 7 / 10 := by norm_num
  have he2_ge : 96 / 100 ≤ Real.exp (r 2 * a) := by
    have hz : -4 / 100 ≤ r 2 * a := by nlinarith only [hr2.1, hr2.2, ha.1, ha.2]
    linarith only [hz, Real.add_one_le_exp (r 2 * a)]
  have he3_ge : 1 ≤ Real.exp (r 3 * a) := Real.one_le_exp (by nlinarith only [hr3.1, ha.1])
  have he3_le : Real.exp (r 3 * a) ≤ 103 / 100 := by
    have hz : r 3 * a ≤ 2 / 100 := by nlinarith only [hr3.1, hr3.2, ha.1, ha.2]
    calc Real.exp (r 3 * a) ≤ Real.exp (2 / 100) := Real.exp_le_exp.mpr hz
      _ ≤ (1 - (2 / 100 : ℝ))⁻¹ := exp_upper_of_lt_one (by norm_num)
      _ ≤ 103 / 100 := by norm_num
  have hWa_le : W a ≤ 698 / 10000 := by
    rw [hWF a (by linarith only [ha.1])]
    simp only [F, Fin.sum_univ_four]
    have ht0 : c 0 * Real.exp (r 0 * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0_neg.le (Real.exp_pos _).le
    have ht1 : c 1 * Real.exp (r 1 * a) ≤ (6 / 1000) * (7 / 10) := by
      nlinarith only [hc1_pos, hc1_le, he1_le, Real.exp_pos (r 1 * a)]
    have ht2 : c 2 * Real.exp (r 2 * a) ≤ (-23 / 100) * (96 / 100) := by
      nlinarith only [hc2_le, he2_ge]
    have ht3 : c 3 * Real.exp (r 3 * a) ≤ (278 / 1000) * (103 / 100) := by
      nlinarith only [hc3_ge, hc3_le, he3_le, Real.exp_pos (r 3 * a)]
    linarith only [ht0, ht1, ht2, ht3]
  have hWpa_ge : 212 / 10000 ≤ deriv W a := by
    rw [hderivW, Fin.sum_univ_four]
    have ht0 : 0 ≤ c 0 * r 0 * Real.exp (r 0 * a) := by
      have : 0 ≤ c 0 * r 0 := mul_nonneg_of_nonpos_of_nonpos hc0_neg.le (by linarith only [hr0.2])
      exact mul_nonneg this (Real.exp_pos _).le
    have ht1 : (6 / 1000) * (-151 / 100) * (7 / 10) ≤ c 1 * r 1 * Real.exp (r 1 * a) := by
      have hcr : (6 / 1000) * (-151 / 100 : ℝ) ≤ c 1 * r 1 := by nlinarith only [hc1_pos, hc1_le, hr1.1, hr1.2]
      have hcr_neg : c 1 * r 1 ≤ 0 := by nlinarith only [hc1_pos, hr1.2]
      nlinarith only [hcr, hcr_neg, he1_le, Real.exp_pos (r 1 * a)]
    have ht2 : (-23 / 100) * (-31 / 400) * (96 / 100) ≤ c 2 * r 2 * Real.exp (r 2 * a) := by
      have hcr : (-23 / 100) * (-31 / 400 : ℝ) ≤ c 2 * r 2 := by nlinarith only [hc2_le, hr2.2]
      nlinarith only [hcr, he2_ge]
    have ht3 : (269 / 1000) * (39 / 1000) * 1 ≤ c 3 * r 3 * Real.exp (r 3 * a) := by
      have hcr : (269 / 1000) * (39 / 1000 : ℝ) ≤ c 3 * r 3 := by nlinarith only [hc3_ge, hr3.1]
      nlinarith only [hcr, he3_ge]
    linarith only [ht0, ht1, ht2, ht3]
  have hpos : 0 < deriv W a := by linarith only [hWpa_ge]
  refine ⟨hpos, ?_⟩
  have hne : a ≠ 0 := by linarith only [ha.1]
  unfold divE scaleDeriv
  simp only [hne, ↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe]
  rw [div_le_iff₀ hpos]
  linarith only [hWa_le, hWpa_ge]

/-! ## Part 4: Generator integrability and positivity at `x = 8` -/

private lemma exp_neg_15_2_le : Real.exp (-(15 / 2 : ℝ)) ≤ (4 / 5 : ℝ) ^ 30 := by
  have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have h2 : (5 / 4 : ℝ) ^ 30 ≤ (Real.exp (1 / 4 : ℝ)) ^ 30 := pow_le_pow_left₀ (by norm_num) h1 30
  have h3 : (Real.exp (1 / 4 : ℝ)) ^ 30 = Real.exp (15 / 2 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3] at h2
  rw [Real.exp_neg]
  have h4 := inv_anti₀ (by positivity : (0 : ℝ) < (5 / 4 : ℝ) ^ 30) h2
  have h5 : ((5 / 4 : ℝ) ^ 30)⁻¹ = (4 / 5 : ℝ) ^ 30 := by norm_num
  linarith

private lemma generator_clause_at_8
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (W : ℝ → ℝ) (hW : IsScaleFunction X (1 / 10) W)
    (hs : X.σ = 7 / 5)
    (hψ : ∀ u : ℝ, 0 ≤ u → X.ψ u = (107 / 5) * u - 10 + 10 / (1 + u) ^ 2 + (7 / 5) ^ 2 * u ^ 2 / 2)
    (a : ℝ) (ha : a ∈ Ioo (3 / 10 : ℝ) (1 / 2)) :
    X.GeneratorIntegrable (barrierValue W a) 8 ∧
      0 < X.generator (barrierValue W a) 8 - (1 / 10) * barrierValue W a 8 := by
  obtain ⟨hν_eq, hdrift⟩ := identify_erlang_triplet X hs hψ
  obtain ⟨hWpa_pos, hC_le⟩ := scale_ratio_le_33_10 X hX hcomplete W hW hψ a ha
  set f : ℝ → ℝ := barrierValue W a
  set C : ℝ := divE (W a) (scaleDeriv W a)
  have hne : a ≠ 0 := by linarith [ha.1]
  have hdiv_eq (z : ℝ) : divE (W z) (scaleDeriv W a) = W z / deriv W a := by
    unfold divE scaleDeriv
    simp only [hne, ↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe]
  have hC_nonneg : 0 ≤ C := by
    rw [show C = W a / deriv W a from hdiv_eq a]
    exact div_nonneg (hW.2.1 a (by linarith [ha.1])) hWpa_pos.le
  have hf_gt : ∀ z : ℝ, a < z → f z = z - a + C := by
    intro z hz
    have hnot0 : ¬ z < 0 := by linarith [ha.1]
    have hnotle : ¬ z ≤ a := not_le.mpr hz
    simp [f, barrierValue, C, hnot0, hnotle]
  have hf_mono : Monotone f := by
    intro x y hxy
    unfold f barrierValue
    by_cases hx0 : x < 0
    · simp only [hx0, ↓reduceIte]
      by_cases hy0 : y < 0
      · simp [hy0]
      · by_cases hya : y ≤ a
        · simp only [hy0, hya, ↓reduceIte]; rw [hdiv_eq]; exact div_nonneg (hW.2.1 y (not_lt.mp hy0)) hWpa_pos.le
        · simp only [hy0, hya, ↓reduceIte]; linarith [not_le.mp hya, hC_nonneg]
    · have hy0 : ¬ y < 0 := by linarith
      simp only [hx0, hy0, ↓reduceIte]
      by_cases hxa : x ≤ a
      · by_cases hya : y ≤ a
        · simp only [hxa, hya, ↓reduceIte]; rw [hdiv_eq, hdiv_eq]
          exact div_le_div_of_nonneg_right (hW.2.2.2.1 (not_lt.mp hx0) (not_lt.mp hy0) hxy) hWpa_pos.le
        · simp only [hxa, hya, ↓reduceIte]; rw [hdiv_eq]
          have : W x / deriv W a ≤ W a / deriv W a :=
            div_le_div_of_nonneg_right (hW.2.2.2.1 (not_lt.mp hx0) (show (0 : ℝ) ≤ a by linarith only [ha.1]) hxa) hWpa_pos.le
          rw [← hdiv_eq a] at this
          linarith [not_le.mp hya, this]
      · have hya : ¬ y ≤ a := by linarith
        simp only [hxa, hya, ↓reduceIte]; linarith
  have hf_meas : Measurable f := hf_mono.measurable
  have hf_nonneg : ∀ z : ℝ, 0 ≤ f z := by
    intro z
    unfold f barrierValue
    split_ifs with h1 h2
    · exact le_rfl
    · rw [hdiv_eq]; exact div_nonneg (hW.2.1 z (not_lt.mp h1)) hWpa_pos.le
    · linarith [not_le.mp h2, hC_nonneg]
  have hf8_eq : f 8 = 8 - a + C := hf_gt 8 (by linarith [ha.2])
  have hf8_le : f 8 ≤ 11 := by linarith [hf8_eq, ha.1, hC_le]
  have hf8_nonneg : 0 ≤ f 8 := hf_nonneg 8
  have hf_eq_nhds : f =ᶠ[𝓝 (8 : ℝ)] (fun z => z - a + C) := by
    filter_upwards [eventually_gt_nhds (show a < 8 by linarith [ha.2])] with z hz
    exact hf_gt z hz
  have hderiv1 : deriv f 8 = 1 := by
    rw [hf_eq_nhds.deriv_eq]
    exact (by simpa using ((hasDerivAt_id (8 : ℝ)).sub_const a).add_const C : HasDerivAt (fun z => z - a + C) 1 8).deriv
  have hderiv2 : iteratedDeriv 2 f 8 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hdeq : deriv f =ᶠ[𝓝 (8 : ℝ)] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [eventually_gt_nhds (show a < 8 by linarith [ha.2])] with z hz
      have hloc : f =ᶠ[𝓝 z] (fun w => w - a + C) := by
        filter_upwards [eventually_gt_nhds hz] with w hw
        exact hf_gt w hw
      rw [hloc.deriv_eq]
      exact (by simpa using ((hasDerivAt_id z).sub_const a).add_const C : HasDerivAt (fun w => w - a + C) 1 z).deriv
    rw [hdeq.deriv_eq, deriv_const]
  -- Integrability of y ↦ f(8 + y) - f(8) on Iio 0 w.r.t. erlangMeasure
  have hdiff_int : IntegrableOn (fun y : ℝ => f (8 + y) - f 8) (Iio (0 : ℝ)) erlangMeasure := by
    rw [integrableOn_erlangMeasure_Iio_iff]
    refine ((integrableOn_mul_exp_neg_Ioi zero_lt_one 0 le_rfl).const_mul (10 * f 8)).mono' ?_ ?_
    · have hmeas : Measurable (fun u : ℝ => (f (8 + -u) - f 8) * (10 * u * Real.exp (-u))) := by
        have h1 : Measurable (fun u : ℝ => f (8 + -u)) := hf_meas.comp (measurable_const.add measurable_neg)
        fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      have hle : f (8 + -u) ≤ f 8 := hf_mono (by linarith)
      have hnn : 0 ≤ f (8 + -u) := hf_nonneg (8 + -u)
      have habs : |f (8 + -u) - f 8| ≤ f 8 := by
        rw [abs_of_nonpos (by linarith)]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 10 * u * Real.exp (-u))]
      calc |f (8 + -u) - f 8| * (10 * u * Real.exp (-u))
          ≤ f 8 * (10 * u * Real.exp (-u)) := by gcongr
        _ = 10 * f 8 * (u * Real.exp (-(1 * u))) := by ring
  have hgen_int_erl : IntegrableOn (SpectrallyNegativeLevy.generatorIntegrand f 8) (Iio (0 : ℝ)) erlangMeasure := by
    have hrew : SpectrallyNegativeLevy.generatorIntegrand f 8 =
        fun y => (f (8 + y) - f 8) - (y * (Ioo (-1 : ℝ) 1).indicator 1 y) := by
      ext y; unfold SpectrallyNegativeLevy.generatorIntegrand; rw [hderiv1]; ring
    rw [hrew]
    exact hdiff_int.sub erlang_cutoff_integrable
  have hgen_int : X.GeneratorIntegrable f 8 := by
    unfold SpectrallyNegativeLevy.GeneratorIntegrable IntegrableOn
    rw [hν_eq]
    exact hgen_int_erl
  refine ⟨hgen_int, ?_⟩
  -- Rewrite generator at 8 using hν_eq, hderiv1, hderiv2, hdrift
  have hgen_eq : X.generator f 8 =
      107 / 5 + ∫ u in Ioi (0 : ℝ), (f (8 - u) - f 8) * (10 * u * Real.exp (-u)) := by
    have hrew : SpectrallyNegativeLevy.generatorIntegrand f 8 =
        fun y => (f (8 + y) - f 8) - (y * (Ioo (-1 : ℝ) 1).indicator 1 y) := by
      ext y; unfold SpectrallyNegativeLevy.generatorIntegrand; rw [hderiv1]; ring
    unfold SpectrallyNegativeLevy.generator
    rw [hrew, hderiv1, hderiv2, mul_zero, zero_add, mul_one, hν_eq,
        integral_sub hdiff_int erlang_cutoff_integrable, setIntegral_erlangMeasure_Iio]
    have hsub_eq : (fun u : ℝ => (f (8 + -u) - f 8) * (10 * u * Real.exp (-u))) =
        fun u => (f (8 - u) - f 8) * (10 * u * Real.exp (-u)) := by
      ext u; rw [show 8 + -u = 8 - u by ring]
    rw [hsub_eq]
    linarith [hdrift]
  -- Pointwise lower bound on Ioi 0 splitting at t = 15 / 2
  let t : ℝ := 15 / 2
  let lb : ℝ → ℝ := fun u => (if u < t then -u else -f 8) * (10 * u * Real.exp (-u))
  have hlb_eq : ∀ u : ℝ, lb u =
      (-10 * (u ^ 2 * Real.exp (-u))) +
      Set.indicator (Ici t) (fun u => 10 * (u ^ 2 * Real.exp (-u)) - 10 * f 8 * (u * Real.exp (-(1 * u)))) u := by
    intro u
    unfold lb
    by_cases hlt : u < t
    · simp [hlt]; ring
    · have hmem : u ∈ Ici t := not_lt.mp hlt
      simp [hlt, Set.indicator_of_mem hmem]; ring
  have htail_int : IntegrableOn
      (fun u : ℝ => 10 * (u ^ 2 * Real.exp (-u)) - 10 * f 8 * (u * Real.exp (-(1 * u)))) (Ioi t) :=
    ((integrableOn_sq_mul_exp_neg_Ioi t (by norm_num)).const_mul 10).sub
    ((integrableOn_mul_exp_neg_Ioi zero_lt_one t (by norm_num)).const_mul (10 * f 8))
  have htail_int_Ici : IntegrableOn
      (fun u : ℝ => 10 * (u ^ 2 * Real.exp (-u)) - 10 * f 8 * (u * Real.exp (-(1 * u)))) (Ici t) := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hlb_int : IntegrableOn lb (Ioi (0 : ℝ)) := by
    rw [show lb = fun u => (-10 * (u ^ 2 * Real.exp (-u))) +
        Set.indicator (Ici t) (fun u => 10 * (u ^ 2 * Real.exp (-u)) - 10 * f 8 * (u * Real.exp (-(1 * u)))) u from funext hlb_eq]
    refine ((integrableOn_sq_mul_exp_neg_Ioi 0 le_rfl).const_mul (-10)).add ?_
    exact (htail_int_Ici.integrable_indicator measurableSet_Ici).integrableOn
  have hactual_int : IntegrableOn (fun u : ℝ => (f (8 - u) - f 8) * (10 * u * Real.exp (-u))) (Ioi (0 : ℝ)) := by
    have := (integrableOn_erlangMeasure_Iio_iff (fun y => f (8 + y) - f 8)).mp hdiff_int
    simpa [sub_eq_add_neg] using this
  have hpt : ∀ u ∈ Ioi (0 : ℝ), lb u ≤ (f (8 - u) - f 8) * (10 * u * Real.exp (-u)) := by
    intro u hu
    have hpos_w : 0 ≤ 10 * u * Real.exp (-u) := by have : 0 ≤ u := le_of_lt (mem_Ioi.mp hu); positivity
    unfold lb
    refine mul_le_mul_of_nonneg_right ?_ hpos_w
    split_ifs with hlt
    · have hgt : a < 8 - u := by dsimp [t] at hlt; linarith [ha.2]
      rw [hf_gt (8 - u) hgt, hf8_eq]; linarith
    · linarith [hf_nonneg (8 - u)]
  have hint_le : (∫ u in Ioi (0 : ℝ), lb u) ≤
      ∫ u in Ioi (0 : ℝ), (f (8 - u) - f 8) * (10 * u * Real.exp (-u)) :=
    setIntegral_mono_on hlb_int hactual_int measurableSet_Ioi hpt
  have hlb_val : (∫ u in Ioi (0 : ℝ), lb u) =
      -20 + 10 * (293 / 4 - 17 / 2 * f 8) * Real.exp (-(15 / 2 : ℝ)) := by
    rw [show lb = fun u => (-10 * (u ^ 2 * Real.exp (-u))) +
        Set.indicator (Ici t) (fun u => 10 * (u ^ 2 * Real.exp (-u)) - 10 * f 8 * (u * Real.exp (-(1 * u)))) u from funext hlb_eq,
        integral_add ((integrableOn_sq_mul_exp_neg_Ioi 0 le_rfl).const_mul (-10))
          ((htail_int_Ici.integrable_indicator measurableSet_Ici).integrableOn),
        integral_const_mul, integral_u_sq_exp_neg_Ioi 0 le_rfl,
        setIntegral_indicator measurableSet_Ici,
        show Ioi (0 : ℝ) ∩ Ici t = Ici t by ext u; simp [t]; intro h; linarith,
        integral_Ici_eq_integral_Ioi,
        integral_sub ((integrableOn_sq_mul_exp_neg_Ioi t (by norm_num)).const_mul 10)
          ((integrableOn_mul_exp_neg_Ioi zero_lt_one t (by norm_num)).const_mul (10 * f 8)),
        integral_const_mul, integral_const_mul,
        integral_u_sq_exp_neg_Ioi t (by norm_num),
        integral_u_exp_neg_Ioi zero_lt_one t (by norm_num)]
    dsimp [t]
    norm_num
    ring
  have hexp_le : Real.exp (-(15 / 2 : ℝ)) ≤ (4 / 5 : ℝ) ^ 30 := exp_neg_15_2_le

  have hfinal_lb : (7 / 5 : ℝ) - 11 / 10 + 10 * (293 / 4 - 17 / 2 * 11) * (4 / 5 : ℝ) ^ 30 ≤
      X.generator f 8 - (1 / 10) * f 8 := by
    rw [hgen_eq]
    have hterm : 10 * (293 / 4 - 17 / 2 * 11) * (4 / 5 : ℝ) ^ 30 ≤
        10 * (293 / 4 - 17 / 2 * f 8) * Real.exp (-(15 / 2 : ℝ)) := by
      by_cases hpos : 0 ≤ 293 / 4 - 17 / 2 * f 8
      · have h1 : 10 * (293 / 4 - 17 / 2 * 11) * (4 / 5 : ℝ) ^ 30 ≤ 0 := by norm_num
        have h2 : 0 ≤ 10 * (293 / 4 - 17 / 2 * f 8) * Real.exp (-(15 / 2 : ℝ)) :=
          mul_nonneg (by linarith) (Real.exp_pos _).le
        linarith
      · have h1 : 293 / 4 - 17 / 2 * 11 ≤ 293 / 4 - 17 / 2 * f 8 := by linarith [hf8_le]
        have h2 : 10 * (293 / 4 - 17 / 2 * 11) ≤ 10 * (293 / 4 - 17 / 2 * f 8) := by linarith
        have h3 : 10 * (293 / 4 - 17 / 2 * 11) * (4 / 5 : ℝ) ^ 30 ≤
            10 * (293 / 4 - 17 / 2 * 11) * Real.exp (-(15 / 2 : ℝ)) := by
          nlinarith [hexp_le]
        have h4 : 10 * (293 / 4 - 17 / 2 * 11) * Real.exp (-(15 / 2 : ℝ)) ≤
            10 * (293 / 4 - 17 / 2 * f 8) * Real.exp (-(15 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        linarith
    linarith [hint_le, hlb_val, hf8_le, hterm]
  have hnum : (0 : ℝ) < (7 / 5 : ℝ) - 11 / 10 + 10 * (293 / 4 - 17 / 2 * 11) * (4 / 5 : ℝ) ^ 30 := by
    norm_num
  linarith

theorem erlang_numerical_certificates_checked
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hdiscount : q = 1 / 10) (s : ℝ) (hs : X.σ = s)
    (hcases : s = 7 / 5 ∨ s = 2)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = (107 / 5) * u - 10 + 10 / (1 + u) ^ 2 + s ^ 2 * u ^ 2 / 2) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
    (s = 7 / 5 → a ∈ Ioo (3 / 10 : ℝ) (1 / 2) ∧
      ¬ MonotoneOn (scaleDeriv W) (Ici a) ∧
      ∃ x : ℝ, a < x ∧ X.GeneratorIntegrable (barrierValue W a) x ∧
        0 < X.generator (barrierValue W a) x - q * barrierValue W a x) ∧
    (s = 2 → a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a)) := by
  have hbase := Loeffen2008.Full.erlang_barrier_locations X hX hcomplete q hq W hW hdiscount s hs hcases hψ
  dsimp only at hbase ⊢
  refine ⟨hbase.1, ?_, hbase.2.2⟩
  intro hs75
  obtain ⟨ha, hnonmono⟩ := hbase.2.1 hs75
  refine ⟨ha, hnonmono, ?_⟩
  subst q
  subst hs75
  obtain ⟨hint, hpos⟩ := generator_clause_at_8 X hX hcomplete W hW hs hψ _ ha
  exact ⟨8, by linarith [ha.2], hint, hpos⟩

end ErlangGeneratorCert

theorem _root_.solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hdiscount : q = 1/10) (s : ℝ) (hs : X.σ = s)
    (hcases : s = 7/5 ∨ s = 2)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = (107/5)*u-10+10/(1+u)^2+s^2*u^2/2) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
    (s = 7/5 → a ∈ Ioo (3/10 : ℝ) (1/2) ∧
      ¬ MonotoneOn (scaleDeriv W) (Ici a) ∧
      ∃ x : ℝ, a < x ∧ X.GeneratorIntegrable (barrierValue W a) x ∧
        0 < X.generator (barrierValue W a) x - q * barrierValue W a x) ∧
    (s = 2 → a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a)) :=
  ErlangGeneratorCert.erlang_numerical_certificates_checked X hX hcomplete q hq W hW hdiscount s hs hcases hψ
