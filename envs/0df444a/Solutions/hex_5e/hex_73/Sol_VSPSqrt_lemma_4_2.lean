-- Prove2me | solution 1 for VSPSqrt.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:58:40.566198+00:00
-- url     : https://prove2.me/submissions/255bc3c8-4af5-4ad1-8056-f834653afa7b

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor
import Theorems.hex_08.hex_1a.Thm_VSPSqrt_lemma_6_5

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Lemma42Aux

open VSPSqrt

instance instProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instBorelMat (n : ℕ) : BorelSpace (Mat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

section LpTools

lemma eLpNorm_prod_le {α β E : Type} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) {q : ℝ} (hq : 0 < q) {h : α → ℝ}
    (hh : ∀ a, eLpNorm (fun b => f (a, b)) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (h a)) :
    eLpNorm f (ENNReal.ofReal q) (μ.prod ν) ≤ eLpNorm h (ENNReal.ofReal q) μ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hqt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt, eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt,
    ENNReal.toReal_ofReal hq.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [lintegral_prod _ (hf.enorm.pow_const q)]
  refine lintegral_mono fun a => ?_
  have h1 := hh a
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt, ENNReal.toReal_ofReal hq.le] at h1
  have h2 := ENNReal.rpow_le_rpow h1 hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h2
  refine h2.trans (ENNReal.rpow_le_rpow ?_ hq.le)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

lemma eLpNorm_normSq {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    (f : α → E) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => ‖f x‖ ^ 2) (ENNReal.ofReal (q / 2)) μ = eLpNorm f (ENNReal.ofReal q) μ ^ 2 := by
  have := eLpNorm_norm_rpow (μ := μ) (p := ENNReal.ofReal (q / 2)) f (two_pos : (0:ℝ) < 2)
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ two_ne_zero] at this
  simpa only [Real.rpow_two, ENNReal.rpow_two] using this

lemma eLpNorm_sum_sq_le {α ι : Type} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) μ) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x => ∑ i ∈ s, f i x ^ 2) (ENNReal.ofReal (q / 2)) μ ≤
      ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal q) μ ^ 2 := by
  have e : (fun x => ∑ i ∈ s, f i x ^ 2) = ∑ i ∈ s, (fun x => ‖f i x‖ ^ 2) := by
    funext x; simp [Finset.sum_apply, Real.norm_eq_abs, sq_abs]
  rw [e]
  refine (eLpNorm_sum_le (fun i _ => (hf i).norm.pow 2) ?_).trans (le_of_eq ?_)
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact Finset.sum_congr rfl fun i _ => eLpNorm_normSq (f i) (by linarith)

end LpTools

lemma rpow_le_exp {y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s) :
    y ^ s ≤ (4 * s) ^ s * Real.exp (y / 4) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Real.zero_rpow hs.ne']; positivity
  set t := y / (4 * s) with ht
  have ht0 : 0 < t := by positivity
  have hyt : y = 4 * s * t := by rw [ht]; field_simp
  rw [hyt, Real.mul_rpow (by positivity) ht0.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.rpow_def_of_pos ht0]
  apply Real.exp_le_exp.2
  have := Real.log_le_sub_one_of_pos ht0
  have : Real.log t * s ≤ t * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
  have e : 4 * s * t / 4 = t * s := by ring
  linarith

lemma lintegral_exp_sq_gaussianReal :
    ∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  have e : ∀ x : ℝ, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (Real.exp (x ^ 2 / 4))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4) * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    congr 2; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _)
    (ae_of_all _ fun x => by positivity), integral_const_mul, integral_gaussian]
  congr 1
  have h4 : Real.pi / (1 / 4) = 2 * (2 * Real.pi) := by ring
  rw [h4, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) (2 * Real.pi)]
  have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_comm, mul_assoc, mul_inv_cancel₀ this, mul_one]

section GaussTools

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma integrable_exp_sq_gaussianReal :
    Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.enorm_of_nonneg (Real.exp_pos _).le]
  rw [lintegral_exp_sq_gaussianReal]; exact ENNReal.ofReal_lt_top

lemma lintegral_exp_normSq_std :
    ∫⁻ x, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / 4)) ∂(stdGaussian F) =
      ENNReal.ofReal (Real.sqrt 2 ^ Module.finrank ℝ F) := by
  set b := stdOrthonormalBasis ℝ F
  rw [stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  have e : ∀ x : Fin (Module.finrank ℝ F) → ℝ,
      ENNReal.ofReal (Real.exp (‖∑ i, x i • b i‖ ^ 2 / 4)) =
      ENNReal.ofReal (∏ i, Real.exp (x i ^ 2 / 4)) := by
    intro x
    congr 1
    rw [← Real.exp_sum, ← Finset.sum_div]
    congr 2
    have := b.sum_repr_symm (WithLp.toLp 2 x)
    rw [show (∑ i, x i • b i) = ∑ i, (WithLp.toLp 2 x) i • b i from rfl, this,
      LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  refine (lintegral_congr e).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun _ => integrable_exp_sq_gaussianReal))
    (ae_of_all _ fun x => by positivity)]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (x ^ 2 / 4))]
  have h1 : ∫ x, Real.exp (x ^ 2 / 4) ∂(gaussianReal 0 1) = Real.sqrt 2 := by
    have := ofReal_integral_eq_lintegral_ofReal integrable_exp_sq_gaussianReal
      (ae_of_all _ fun x => by positivity)
    rw [lintegral_exp_sq_gaussianReal] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => by positivity)
      (by positivity)).1 this
  simp [h1]

lemma map_proj_std (V : Submodule ℝ F) :
    (stdGaussian F).map V.orthogonalProjectionOnto = stdGaussian V := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_stdGaussian]
  have : ∀ x : F, (inner ℝ (V.orthogonalProjectionOnto x) t : ℝ) = inner ℝ x (t : F) := fun x =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right t x
  simp_rw [this]
  rw [← charFun_apply, charFun_stdGaussian]
  simp

lemma lintegral_exp_projSq (V : Submodule ℝ F) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (‖V.starProjection x‖ ^ 2 / 4)) ∂(stdGaussian F) =
      ENNReal.ofReal (Real.sqrt 2 ^ Module.finrank ℝ V) := by
  have e : ∀ x, ‖V.starProjection x‖ = ‖V.orthogonalProjectionOnto x‖ := fun x => by
    rw [Submodule.starProjection_apply]; rfl
  simp_rw [e]
  rw [← lintegral_exp_normSq_std (F := V), ← map_proj_std V,
    lintegral_map (by fun_prop) (by fun_prop)]

lemma eLpNorm_projSq_aux (V : Submodule ℝ F) {s : ℝ} (hs : 0 < s)
    (hds : (Module.finrank ℝ V : ℝ) ≤ s) :
    eLpNorm (fun x => ‖V.starProjection x‖ ^ 2) (ENNReal.ofReal s) (stdGaussian F) ≤
      ENNReal.ofReal (6 * s) := by
  set d := Module.finrank ℝ V
  have hs0 : ENNReal.ofReal s ≠ 0 := by simpa using hs
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs.le]
  have hint : ∫⁻ x, ‖‖V.starProjection x‖ ^ 2‖ₑ ^ s ∂(stdGaussian F) ≤
      ENNReal.ofReal ((4 * s) ^ s * Real.sqrt 2 ^ d) := by
    calc ∫⁻ x, ‖‖V.starProjection x‖ ^ 2‖ₑ ^ s ∂(stdGaussian F)
        ≤ ∫⁻ x, ENNReal.ofReal ((4 * s) ^ s) *
            ENNReal.ofReal (Real.exp (‖V.starProjection x‖ ^ 2 / 4)) ∂(stdGaussian F) := by
          refine lintegral_mono fun x => ?_
          rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (rpow_le_exp (by positivity) hs)
      _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_projSq,
            ← ENNReal.ofReal_mul (by positivity)]
  have hsq0 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hsq1 := Real.sqrt_nonneg 2
  calc (∫⁻ x, ‖‖V.starProjection x‖ ^ 2‖ₑ ^ s ∂(stdGaussian F)) ^ (1 / s)
      ≤ (ENNReal.ofReal ((4 * s) ^ s * Real.sqrt 2 ^ d)) ^ (1 / s) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal (4 * s * (Real.sqrt 2 ^ d) ^ (1 / s)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hs.ne', Real.rpow_one]
    _ ≤ ENNReal.ofReal (6 * s) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (Real.sqrt 2 ^ d) ^ (1 / s) ≤ 3 / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h2 : (d : ℝ) * (1 / s) ≤ 1 := by rw [mul_one_div, div_le_one hs]; exact hds
          calc Real.sqrt 2 ^ ((d : ℝ) * (1 / s)) ≤ Real.sqrt 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by nlinarith) h2
            _ ≤ 3 / 2 := by rw [Real.rpow_one]; nlinarith
        nlinarith

lemma eLpNorm_projSq_le (V : Submodule ℝ F) {s : ℝ} (hs : 0 < s) :
    eLpNorm (fun x => ‖V.starProjection x‖ ^ 2) (ENNReal.ofReal s) (stdGaussian F) ≤
      ENNReal.ofReal (6 * (Module.finrank ℝ V + s)) := by
  by_cases hds : (Module.finrank ℝ V : ℝ) ≤ s
  · exact (eLpNorm_projSq_aux V hs hds).trans (ENNReal.ofReal_le_ofReal (by
      have : (0:ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
      linarith))
  · push Not at hds
    have hd : 0 < (Module.finrank ℝ V : ℝ) := lt_trans hs hds
    calc _ ≤ eLpNorm (fun x => ‖V.starProjection x‖ ^ 2) (ENNReal.ofReal (Module.finrank ℝ V))
          (stdGaussian F) :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hds.le)
            (Continuous.aestronglyMeasurable (by fun_prop))
      _ ≤ ENNReal.ofReal (6 * Module.finrank ℝ V) := eLpNorm_projSq_aux V hd le_rfl
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

lemma eLpNorm_linSq_le {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (L : F →ₗ[ℝ] F') {K : ℝ} (_hK : 0 ≤ K) (hL : ∀ x, ‖L x‖ ≤ K * ‖x‖) {m : ℕ}
    (hm : Module.finrank ℝ (LinearMap.range L) ≤ m) {s : ℝ} (hs : 0 < s) :
    eLpNorm (fun x => ‖L x‖ ^ 2) (ENNReal.ofReal s) (stdGaussian F) ≤
      ENNReal.ofReal (6 * K ^ 2 * (m + s)) := by
  set V := (LinearMap.ker L)ᗮ
  have hker : Vᗮ = LinearMap.ker L := Submodule.orthogonal_orthogonal _
  have hLx : ∀ x, L x = L (V.starProjection x) := by
    intro x
    have h := V.sub_starProjection_mem_orthogonal x
    rw [hker, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h
  have hdim : Module.finrank ℝ V ≤ m := by
    show Module.finrank ℝ (LinearMap.ker L)ᗮ ≤ m
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker L)
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    omega
  have hpt : ∀ x, ‖‖L x‖ ^ 2‖ ≤ ‖K ^ 2 • ‖V.starProjection x‖ ^ 2‖ := by
    intro x
    rw [hLx x, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      smul_eq_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2
  calc _ ≤ eLpNorm (fun x => K ^ 2 • ‖V.starProjection x‖ ^ 2) (ENNReal.ofReal s) (stdGaussian F) :=
        eLpNorm_mono hpt
    _ = ‖K ^ 2‖ₑ * eLpNorm (fun x => ‖V.starProjection x‖ ^ 2) (ENNReal.ofReal s)
          (stdGaussian F) := eLpNorm_const_smul (K ^ 2) (fun x => ‖V.starProjection x‖ ^ 2) _ _
    _ ≤ ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (6 * (Module.finrank ℝ V + s)) := by
        rw [Real.enorm_of_nonneg (by positivity)]
        gcongr
        exact eLpNorm_projSq_le V hs
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : (Module.finrank ℝ V : ℝ) ≤ m := by exact_mod_cast hdim
        have : (0:ℝ) ≤ K ^ 2 := by positivity
        nlinarith

lemma eLpNorm_lin_le {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (L : F →ₗ[ℝ] F') {K : ℝ} (hK : 0 ≤ K) (hL : ∀ x, ‖L x‖ ≤ K * ‖x‖) {m : ℕ}
    (hm : Module.finrank ℝ (LinearMap.range L) ≤ m) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun x => L x) (ENNReal.ofReal q) (stdGaussian F) ≤
      ENNReal.ofReal (K * Real.sqrt (6 * (m + q))) := by
  have hq0 : 0 < q := by linarith
  have h1 := eLpNorm_linSq_le L hK hL hm (s := q / 2) (by positivity)
  rw [eLpNorm_normSq (fun x => L x) hq0] at h1
  have h2 : ENNReal.ofReal (6 * K ^ 2 * (m + q / 2)) ≤
      ENNReal.ofReal (K * Real.sqrt (6 * (m + q))) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : (0:ℝ) ≤ K ^ 2 := by positivity
    nlinarith [mul_nonneg this hq0.le]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h1.trans h2)

end GaussTools


/-! ## Part B: GOE as the image of a standard Gaussian; matrix–vector products -/

section GOE

/-- The raw Gaussian space `(ℝ^n)^n` with the Euclidean norm. -/
abbrev FG (n : ℕ) := PiLp 2 (fun _ : Fin n => Vec n)

noncomputable def symL (n : ℕ) : FG n →ₗ[ℝ] Mat n where
  toFun x := symOfRaw n (fun i j => x i j)
  map_add' x y := by
    ext i j; simp only [symOfRaw, Matrix.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' c x := by
    ext i j; simp only [symOfRaw, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_eq_mul]; ring

lemma symL_apply (n : ℕ) (x : FG n) (i j : Fin n) :
    symL n x i j = if i = j then Real.sqrt 2 * x i i else if i < j then x i j else x j i := rfl

lemma symL_symm (n : ℕ) (x : FG n) (i j : Fin n) : symL n x i j = symL n x j i := by
  rw [symL_apply, symL_apply]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun e => h e.symm
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [h, h', hl, not_lt.2 hl.le]
    · simp [h, h', hl, not_lt.2 hl.le]

lemma continuous_symL (n : ℕ) : Continuous (symL n) := by
  change Continuous fun x : FG n => fun i j => symL n x i j
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [symL_apply]
  split_ifs <;> fun_prop

lemma normSq_FG (n : ℕ) (x : FG n) : ‖x‖ ^ 2 = ∑ i, ∑ j, x i j ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]

lemma symL_frob (n : ℕ) (x : FG n) : ∑ i, ∑ j, symL n x i j ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  have h1 : ∀ i j, symL n x i j ^ 2 ≤ 2 * x i j ^ 2 + 2 * x j i ^ 2 := by
    intro i j
    rw [symL_apply]
    by_cases h : i = j
    · subst h; simp only [if_true]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; nlinarith [sq_nonneg (x i i)]
    · simp only [h, if_false]
      split_ifs
      · nlinarith [sq_nonneg (x i j), sq_nonneg (x j i)]
      · nlinarith [sq_nonneg (x i j), sq_nonneg (x j i)]
  calc ∑ i, ∑ j, symL n x i j ^ 2 ≤ ∑ i, ∑ j, (2 * x i j ^ 2 + 2 * x j i ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = 4 * ‖x‖ ^ 2 := by
        rw [normSq_FG]
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => 2 * x j i ^ 2)]
        simp only [← Finset.mul_sum]; ring

lemma pi_gauss_eq (N r : ℕ) :
    Measure.pi (fun _ : Fin r => gaussVec N) =
      (stdGaussian (PiLp 2 (fun _ : Fin r => Vec N))).map WithLp.ofLp := by
  symm
  rw [← charFun_eq_pi_iff]
  intro t
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : PiLp 2 (fun _ : Fin r => Vec N) →
      PiLp 2 (fun _ : Fin r => Vec N)) = id := by
    funext x; simp
  rw [this, Measure.map_id, charFun_stdGaussian]
  simp only [gaussVec, charFun_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  congr 2
  exact_mod_cast PiLp.norm_sq_eq_of_L2 _ t

lemma pi_gaussianReal_eq (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) = (gaussVec n).map WithLp.ofLp := by
  rw [gaussVec, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin n → ℝ) → (Fin n → ℝ)) = id := by
    funext x; simp
  rw [this, Measure.map_id]

lemma goe_eq (n : ℕ) : goe n = (stdGaussian (FG n)).map (symL n) := by
  have hm : Measurable (symOfRaw n) := by
    change Measurable (fun g : Fin n → Fin n → ℝ => fun i j => symOfRaw n g i j)
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    by_cases hij : i = j
    · simp only [symOfRaw, hij, if_true]
      exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply j))
    · by_cases hlt : i < j
      · simp only [symOfRaw, hij, hlt, if_false, if_true]
        exact (measurable_pi_apply j).comp (measurable_pi_apply i)
      · simp only [symOfRaw, hij, hlt, if_false]
        exact (measurable_pi_apply i).comp (measurable_pi_apply j)
  have : IsProbabilityMeasure ((gaussVec n).map (WithLp.ofLp (p := 2))) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have h1 : Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      (Measure.pi fun _ : Fin n => gaussVec n).map (fun x i => WithLp.ofLp (x i)) := by
    simp_rw [pi_gaussianReal_eq]
    rw [Measure.pi_map_pi (fun _ => by fun_prop)]
  rw [goe, h1, pi_gauss_eq, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (hm.comp (by fun_prop)) (by fun_prop)]
  rfl

instance instProbGoe (n : ℕ) : IsProbabilityMeasure (goe n) := by
  rw [goe_eq]; exact Measure.isProbabilityMeasure_map (continuous_symL n).measurable.aemeasurable

/-- The action of a matrix on `Vec n`. -/
noncomputable def mv {n : ℕ} (G : Mat n) (v : Vec n) : Vec n :=
  WithLp.toLp 2 (G.mulVec (WithLp.ofLp v))

lemma mv_apply {n : ℕ} (G : Mat n) (v : Vec n) (i : Fin n) :
    mv G v i = ∑ j, G i j * v j := rfl

lemma mv_add_left {n : ℕ} (G H : Mat n) (v : Vec n) : mv (G + H) v = mv G v + mv H v := by
  ext i; simp [mv_apply, add_mul, Finset.sum_add_distrib]

lemma mv_smul_left {n : ℕ} (c : ℝ) (G : Mat n) (v : Vec n) : mv (c • G) v = c • mv G v := by
  ext i; simp [mv_apply, Finset.mul_sum, mul_assoc]

lemma continuous_mv_left {n : ℕ} (v : Vec n) : Continuous fun G : Mat n => mv G v := by
  unfold mv; fun_prop

lemma norm_mv_sq_le {n : ℕ} (G : Mat n) (v : Vec n) :
    ‖mv G v‖ ^ 2 ≤ (∑ i, ∑ j, G i j ^ 2) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mv_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Bessel: `∑_c ‖G b_c‖² ≤ ‖G‖_F²` for an orthonormal family. -/
lemma sum_norm_mv_sq_le {n m : ℕ} (G : Mat n) (b : Fin m → Vec n) (hb : Orthonormal ℝ b) :
    ∑ c, ‖mv G (b c)‖ ^ 2 ≤ ∑ i, ∑ j, G i j ^ 2 := by
  set row : Fin n → Vec n := fun i => WithLp.toLp 2 (fun j => G i j) with hrow
  have key : ∀ c i, mv G (b c) i = inner ℝ (b c) (row i) := by
    intro c i
    rw [mv_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hrow]
  calc ∑ c, ‖mv G (b c)‖ ^ 2 = ∑ i, ∑ c, ‖inner ℝ (b c) (row i)‖ ^ 2 := by
        simp_rw [EuclideanSpace.real_norm_sq_eq, key, Real.norm_eq_abs, sq_abs]
        exact Finset.sum_comm
    _ ≤ ∑ i, ‖row i‖ ^ 2 := Finset.sum_le_sum fun i _ => Orthonormal.sum_inner_products_le (row i) hb
    _ = ∑ i, ∑ j, G i j ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.real_norm_sq_eq]

lemma inner_mv_symm {n : ℕ} (G : Mat n) (hG : ∀ i j, G i j = G j i) (u v : Vec n) :
    inner ℝ (mv G u) v = inner ℝ u (mv G v) := by
  simp only [PiLp.inner_apply, mv_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hG]; ring

end GOE

/-! ## Part C: the flat `E` -/

section Flat

variable {n : ℕ} (E : Submodule ℝ (Vec n))

/-- An orthonormal basis of `E`, as vectors of `ℝ^n`. -/
noncomputable def bE (a : Fin (Module.finrank ℝ E)) : Vec n := (stdOrthonormalBasis ℝ E a : Vec n)

lemma orthonormal_bE : Orthonormal ℝ (bE E) :=
  (stdOrthonormalBasis ℝ E).orthonormal.comp_linearIsometry E.subtypeₗᵢ

lemma bE_mem (a : Fin (Module.finrank ℝ E)) : bE E a ∈ E := (stdOrthonormalBasis ℝ E a).2

/-- Parseval in `E`. -/
lemma norm_proj_sq (w : Vec n) :
    ‖E.starProjection w‖ ^ 2 = ∑ a, inner ℝ (bE E a) w ^ 2 := by
  rw [Submodule.starProjection_apply]
  have hc : ‖((E.orthogonalProjectionOnto w : E) : Vec n)‖ = ‖E.orthogonalProjectionOnto w‖ := rfl
  rw [hc, ← (stdOrthonormalBasis ℝ E).sum_sq_inner_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

lemma sum_inner_sq_le (w : Vec n) : ∑ a, inner ℝ (bE E a) w ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [← norm_proj_sq]
  have := E.norm_starProjection_apply_le w
  gcongr

/-- `Φ(G) = ‖G_{EE}‖_HS`, computed in the basis `bE`. -/
noncomputable def Phi (G : Mat n) : ℝ :=
  Real.sqrt (∑ a, ∑ c, inner ℝ (bE E a) (mv G (bE E c)) ^ 2)

lemma Phi_nonneg (G : Mat n) : 0 ≤ Phi E G := Real.sqrt_nonneg _

lemma continuous_Phi : Continuous (Phi E) := by
  unfold Phi
  have := fun c => continuous_mv_left (n := n) (bE E c)
  fun_prop

lemma eLpNorm_goe {E' : Type} [NormedAddCommGroup E'] [SecondCountableTopology E'] (g : Mat n → E') (hg : Continuous g)
    (q : ℝ≥0∞) :
    eLpNorm g q (goe n) = eLpNorm (fun x => g (symL n x)) q (stdGaussian (FG n)) := by
  rw [goe_eq, eLpNorm_map_measure hg.aestronglyMeasurable
    (continuous_symL n).measurable.aemeasurable]
  rfl

lemma le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- Outer bound for `‖G_{EE}‖_HS`. -/
lemma outer_Phi {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun G => Phi E G) (ENNReal.ofReal p) (goe n) ≤
      ENNReal.ofReal (5 * ((Module.finrank ℝ E : ℝ) + p)) := by
  set r := Module.finrank ℝ E with hr
  let L : FG n →ₗ[ℝ] EuclideanSpace ℝ (Fin r × Fin r) :=
    { toFun := fun x => WithLp.toLp 2 (fun ac => inner ℝ (bE E ac.1) (mv (symL n x) (bE E ac.2)))
      map_add' := by
        intro x y; ext ac; simp [map_add, mv_add_left, inner_add_right]
      map_smul' := by
        intro c x; ext ac; simp [map_smul, mv_smul_left, inner_smul_right] }
  have hLsq : ∀ x, ‖L x‖ ^ 2 = ∑ a, ∑ c, inner ℝ (bE E a) (mv (symL n x) (bE E c)) ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hnorm : ∀ x, ‖L x‖ = Phi E (symL n x) := by
    intro x
    rw [Phi, ← hLsq, Real.sqrt_sq (norm_nonneg _)]
  have hK : ∀ x, ‖L x‖ ≤ 2 * ‖x‖ := by
    intro x
    refine le_of_sq_le_sq' (by positivity) ?_
    rw [hLsq, Finset.sum_comm]
    calc ∑ c, ∑ a, inner ℝ (bE E a) (mv (symL n x) (bE E c)) ^ 2
        ≤ ∑ c, ‖mv (symL n x) (bE E c)‖ ^ 2 :=
          Finset.sum_le_sum fun c _ => sum_inner_sq_le E _
      _ ≤ ∑ i, ∑ j, symL n x i j ^ 2 := sum_norm_mv_sq_le _ _ (orthonormal_bE E)
      _ ≤ 4 * ‖x‖ ^ 2 := symL_frob n x
      _ = (2 * ‖x‖) ^ 2 := by ring
  have hm : Module.finrank ℝ (LinearMap.range L) ≤ r * r := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have h := eLpNorm_lin_le L (by norm_num : (0:ℝ) ≤ 2) hK hm (le_trans le_rfl hp)
  rw [eLpNorm_goe _ (continuous_Phi E)]
  have hfun : (fun x => Phi E (symL n x)) = fun x => ‖L x‖ := by
    funext x; rw [hnorm]
  rw [hfun, eLpNorm_norm]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have : Real.sqrt (6 * (((r * r : ℕ) : ℝ) + p)) ≤ 5 / 2 * ((r : ℝ) + p) := by
    rw [Real.sqrt_le_left]
    · push_cast; nlinarith
    · positivity
  linarith

/-- Outer bound for `|G_{EE} y|`. -/
lemma outer_Gy (y : Vec n) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun G => ‖E.starProjection (mv G y)‖) (ENNReal.ofReal p) (goe n) ≤
      ENNReal.ofReal (2 * ‖y‖ * Real.sqrt (6 * ((Module.finrank ℝ E : ℝ) + p))) := by
  let L : FG n →ₗ[ℝ] Vec n :=
    { toFun := fun x => E.starProjection (mv (symL n x) y)
      map_add' := by intro x z; simp [map_add, mv_add_left]
      map_smul' := by intro c x; simp [map_smul, mv_smul_left] }
  have hK : ∀ x, ‖L x‖ ≤ 2 * ‖y‖ * ‖x‖ := by
    intro x
    refine (E.norm_starProjection_apply_le _).trans ?_
    refine le_of_sq_le_sq' (by positivity) ?_
    calc ‖mv (symL n x) y‖ ^ 2 ≤ (∑ i, ∑ j, symL n x i j ^ 2) * ‖y‖ ^ 2 := norm_mv_sq_le _ _
      _ ≤ (4 * ‖x‖ ^ 2) * ‖y‖ ^ 2 := by gcongr; exact symL_frob n x
      _ = (2 * ‖y‖ * ‖x‖) ^ 2 := by ring
  have hrange : LinearMap.range L ≤ E := by
    rintro _ ⟨x, rfl⟩
    exact E.starProjection_apply_mem _
  have hm : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ E :=
    Submodule.finrank_mono hrange
  have h := eLpNorm_lin_le L (by positivity) hK hm hp
  rw [eLpNorm_goe _ (by have := continuous_mv_left (n := n) y; fun_prop)]
  have hfun : (fun x => ‖E.starProjection (mv (symL n x) y)‖) = fun x => ‖L x‖ := rfl
  rw [hfun, eLpNorm_norm]
  exact h

/-- The `G'` term, for a fixed complex vector `w`. -/
lemma T3_inner (w : Fin n → ℂ) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun G' : Mat n => ∑ i, ∑ j, w i * (G' i j : ℂ) * w j) (ENNReal.ofReal q) (goe n) ≤
      ENNReal.ofReal (9 * Real.sqrt q * ∑ i, ‖w i‖ ^ 2) := by
  set W := ∑ i, ‖w i‖ ^ 2 with hWdef
  have hW0 : 0 ≤ W := by positivity
  let L : FG n →ₗ[ℝ] ℂ :=
    { toFun := fun x => ∑ i, ∑ j, w i * ((symL n x i j : ℝ) : ℂ) * w j
      map_add' := by
        intro x z
        simp only [map_add, Matrix.add_apply, Complex.ofReal_add, mul_add, add_mul,
          Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [map_smul, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          RingHom.id_apply, Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring }
  have hK : ∀ x, ‖L x‖ ≤ 2 * W * ‖x‖ := by
    intro x
    set S := symL n x
    have h1 : ‖L x‖ ≤ ∑ pr : Fin n × Fin n, (‖w pr.1‖ * ‖w pr.2‖) * |S pr.1 pr.2| := by
      rw [Fintype.sum_prod_type]
      change ‖∑ i, ∑ j, w i * ((S i j : ℝ) : ℂ) * w j‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun pr : Fin n × Fin n => ‖w pr.1‖ * ‖w pr.2‖) (fun pr => |S pr.1 pr.2|)
    have h3 : ∑ pr : Fin n × Fin n, (‖w pr.1‖ * ‖w pr.2‖) ^ 2 = W ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [mul_pow]; rw [hWdef, sq, Finset.sum_mul_sum]
    have h4 : ∑ pr : Fin n × Fin n, |S pr.1 pr.2| ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [sq_abs]; exact symL_frob n x
    have h5 : Real.sqrt (∑ pr : Fin n × Fin n, |S pr.1 pr.2| ^ 2) ≤ 2 * ‖x‖ := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    calc ‖L x‖ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ W * (2 * ‖x‖) := by
          rw [h3, Real.sqrt_sq hW0]; exact mul_le_mul_of_nonneg_left h5 hW0
      _ = 2 * W * ‖x‖ := by ring
  have hm : Module.finrank ℝ (LinearMap.range L) ≤ 2 := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Complex.finrank_real_complex]
  have h := eLpNorm_lin_le L (by positivity) hK hm hq
  rw [eLpNorm_goe _ (by fun_prop)]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : Real.sqrt (6 * (((2 : ℕ) : ℝ) + q)) ≤ 9 / 2 * Real.sqrt q := by
    have : 6 * (((2 : ℕ) : ℝ) + q) ≤ (9 / 2) ^ 2 * q := by push_cast; nlinarith
    calc Real.sqrt (6 * (((2 : ℕ) : ℝ) + q)) ≤ Real.sqrt ((9 / 2) ^ 2 * q) :=
          Real.sqrt_le_sqrt this
      _ = 9 / 2 * Real.sqrt q := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * W)
  simp only [Nat.cast_ofNat] at this ⊢
  linarith [show 2 * W * (9 / 2 * Real.sqrt q) = 9 * Real.sqrt q * W by ring]

end Flat



section Herm

instance instGaussGauss (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

variable {n : ℕ}

lemma coord_memLp (a : Fin n) : MemLp (fun z : Vec n => z a) 2 (gaussVec n) :=
  IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj a : StrongDual ℝ (Vec n)) 2 (by simp)

lemma coord_integrable (a : Fin n) : Integrable (fun z : Vec n => z a) (gaussVec n) :=
  (coord_memLp a).integrable (by norm_num)

lemma coord_mul_integrable (a b : Fin n) : Integrable (fun z : Vec n => z a * z b) (gaussVec n) :=
  (coord_memLp a).integrable_mul (coord_memLp b)

lemma coord_mean (a : Fin n) : ∫ z : Vec n, z a ∂(gaussVec n) = 0 := by
  have : ∫ z, z a ∂(gaussVec n) = ∫ z, (EuclideanSpace.proj a : StrongDual ℝ (Vec n)) z
      ∂(gaussVec n) := rfl
  rw [this]
  unfold gaussVec
  exact integral_strongDual_stdGaussian (E := Vec n) _

lemma coord_cov (a b : Fin n) :
    ∫ z : Vec n, z a * z b ∂(gaussVec n) = if a = b then 1 else 0 := by
  have h := covarianceBilin_apply (μ := gaussVec n) IsGaussian.memLp_two_id
    (EuclideanSpace.single a (1:ℝ)) (EuclideanSpace.single b (1:ℝ))
  unfold gaussVec at h ⊢
  simp only [id] at h
  rw [covarianceBilin_stdGaussian, integral_id_stdGaussian] at h
  simp only [sub_zero, EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [← h]
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

lemma herm2 (x : Vec n) (idx : Fin 2 → Fin n) :
    hermiteTensor n 2 x idx =
      ((x (idx 0) * x (idx 1) - if idx 0 = idx 1 then 1 else 0 : ℝ) : ℂ) := by
  unfold hermiteTensor
  simp only [Fin.prod_univ_two]
  set a := idx 0
  set b := idx 1
  have key : ∀ z : Vec n, ((x a : ℂ) + I * (z a : ℂ)) * ((x b : ℂ) + I * (z b : ℂ)) =
      ((x a * x b - z a * z b : ℝ) : ℂ) + I * ((x a * z b + x b * z a : ℝ) : ℂ) := by
    intro z; push_cast; ring_nf; rw [I_sq]; ring
  simp_rw [key]
  have i1 : Integrable (fun z : Vec n => x a * x b - z a * z b) (gaussVec n) :=
    (integrable_const _).sub (coord_mul_integrable a b)
  have i2 : Integrable (fun z : Vec n => x a * z b + x b * z a) (gaussVec n) :=
    ((coord_integrable b).const_mul _).add ((coord_integrable a).const_mul _)
  have hr1 : ∫ z : Vec n, (x a * x b - z a * z b) ∂(gaussVec n) =
      x a * x b - (if a = b then 1 else 0) := by
    rw [integral_sub (integrable_const _) (coord_mul_integrable a b), integral_const, coord_cov]
    simp
  have hr2 : ∫ z : Vec n, (x a * z b + x b * z a) ∂(gaussVec n) = 0 := by
    rw [integral_add ((coord_integrable b).const_mul _) ((coord_integrable a).const_mul _),
      integral_const_mul, integral_const_mul, coord_mean, coord_mean]
    simp
  rw [integral_add, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hr1, hr2]
  · simp
  · exact i1.ofReal
  · exact i2.ofReal.const_mul I

/-- Law of the normalized sum (copied from the proof of Lemma 6.5). -/
lemma map_sum_eq (N r : ℕ) (hr : 1 ≤ r) :
    (Measure.pi (fun _ : Fin r => gaussVec N)).map
      (fun X : Fin r → Vec N => (Real.sqrt r)⁻¹ • ∑ i, X i) = gaussVec N := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ X : Fin r → Vec N,
      cexp (((inner ℝ ((Real.sqrt r)⁻¹ • ∑ i, X i) t : ℝ) : ℂ) * I) =
        ∏ i, cexp (((inner ℝ (X i) ((Real.sqrt r)⁻¹ • t) : ℝ) : ℂ) * I) := by
    intro X
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 3
    rw [real_inner_smul_left, sum_inner, Finset.mul_sum]
    simp_rw [real_inner_smul_right]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod
    (f := fun _ x => cexp (((inner ℝ x ((Real.sqrt r)⁻¹ • t) : ℝ) : ℂ) * I))]
  simp only [← charFun_apply, gaussVec, charFun_stdGaussian, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  push_cast
  rw [mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr'.le]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  push_cast
  field_simp

end Herm

/-! ## Part D: the projection matrix and the quadratic chaos -/

section Quad

variable {n : ℕ} (E : Submodule ℝ (Vec n))

lemma sum_fin2 {M : Type} [AddCommMonoid M] (f : (Fin 2 → Fin n) → M) :
    ∑ idx, f idx = ∑ a, ∑ b, f ![a, b] := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _ (fun idx => by
    congr 1; ext i; fin_cases i <;> rfl))

lemma vec_eq_sum (z : Vec n) : z = ∑ j, z j • EuclideanSpace.single j (1:ℝ) := by
  ext i; simp [Pi.single_apply]

lemma projMat_mulVec (z : Vec n) (i : Fin n) :
    ∑ j, projMat E i j * z j = E.starProjection z i := by
  conv_rhs => rw [vec_eq_sum z, map_sum]
  simp [projMat, mul_comm]

lemma projMat_eq_inner (i j : Fin n) :
    projMat E i j = inner ℝ (EuclideanSpace.single i (1:ℝ))
      (E.starProjection (EuclideanSpace.single j 1)) := by
  simp [projMat, EuclideanSpace.inner_single_left]

lemma projMat_symm (i j : Fin n) : projMat E i j = projMat E j i := by
  rw [projMat_eq_inner, projMat_eq_inner, ← Submodule.inner_starProjection_left_eq_right,
    real_inner_comm]

lemma projMat_transpose : (projMat E).transpose = projMat E := by
  ext i j; exact projMat_symm E j i

lemma projMat_mulVec' (z : Vec n) :
    (projMat E).mulVec (WithLp.ofLp z) = WithLp.ofLp (E.starProjection z) := by
  ext i; exact projMat_mulVec E z i

lemma starProjection_idem (z : Vec n) :
    E.starProjection (E.starProjection z) = E.starProjection z :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

lemma projMat_mul_self : projMat E * projMat E = projMat E := by
  ext i j
  rw [Matrix.mul_apply]
  have := projMat_mulVec E (E.starProjection (EuclideanSpace.single j 1)) i
  rw [starProjection_idem] at this
  exact this

lemma quad_eq (G : Mat n) (x : Vec n) :
    ∑ a, ∑ b, (projMat E * G * projMat E) a b * x a * x b =
      ∑ i, ∑ j, E.starProjection x i * G i j * E.starProjection x j := by
  have h1 : ∀ (M : Mat n) (u : Fin n → ℝ), ∑ a, ∑ b, M a b * u a * u b = u ⬝ᵥ M.mulVec u := by
    intro M u
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ (M : Mat n) (u : Fin n → ℝ), ∑ a, ∑ b, u a * M a b * u b = u ⬝ᵥ M.mulVec u := by
    intro M u
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← projMat_transpose E, Matrix.vecMul_transpose, projMat_transpose, projMat_mulVec']

lemma trace_eq (G : Mat n) :
    ∑ a, (projMat E * G * projMat E) a a = (G * projMat E).trace := by
  change (projMat E * G * projMat E).trace = _
  rw [Matrix.trace_mul_cycle, projMat_mul_self, Matrix.trace_mul_comm]

lemma sum_proj_mv_sq (G : Mat n) :
    ∑ a, ‖E.starProjection (mv G (bE E a))‖ ^ 2 = Phi E G ^ 2 := by
  unfold Phi
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [norm_proj_sq]
  exact Finset.sum_comm

lemma inner_eq_sum (u v : Vec n) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The decoupled bilinear form `X₀ᵀ A X₁`, `A = P G P`. -/
lemma bilin_eq (G : Mat n) (hG : ∀ i j, G i j = G j i) (X : Fin 2 → Vec n) :
    ∑ idx : Fin 2 → Fin n, (projMat E * G * projMat E) (idx 0) (idx 1) * ∏ i, X i (idx i) =
      inner ℝ (E.starProjection (mv G (E.starProjection (X 0)))) (X 1) := by
  set A := projMat E * G * projMat E with hAdef
  have hGt : G.transpose = G := by ext i j; exact hG j i
  have hA : A.transpose = A := by
    rw [hAdef, Matrix.transpose_mul, Matrix.transpose_mul, projMat_transpose, hGt,
      Matrix.mul_assoc]
  rw [sum_fin2]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : ∑ a, ∑ b, A a b * (X 0 a * X 1 b) = WithLp.ofLp (X 0) ⬝ᵥ A.mulVec (WithLp.ofLp (X 1)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : A.mulVec (WithLp.ofLp (X 0)) =
      WithLp.ofLp (E.starProjection (mv G (E.starProjection (X 0)))) := by
    rw [hAdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, projMat_mulVec' E (X 0)]
    exact projMat_mulVec' E (mv G (E.starProjection (X 0)))
  rw [h1, Matrix.dotProduct_mulVec, ← hA, Matrix.vecMul_transpose, h2, inner_eq_sum]
  rfl

lemma inner_proj_mv (G : Mat n) (hG : ∀ i j, G i j = G j i) (a : Fin (Module.finrank ℝ E))
    (u : Vec n) :
    inner ℝ (bE E a) (mv G (E.starProjection u)) =
      inner ℝ (E.starProjection (mv G (bE E a))) u := by
  rw [← inner_mv_symm G hG, Submodule.inner_starProjection_left_eq_right]

lemma continuous_V (G : Mat n) :
    Continuous fun u : Vec n => E.starProjection (mv G (E.starProjection u)) := by
  have : Continuous (mv G) := by unfold mv; fun_prop
  exact E.starProjection.continuous.comp (this.comp E.starProjection.continuous)

/-- Linear Gaussian moments. -/
lemma eLpNorm_inner_le (v : Vec n) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun u : Vec n => inner ℝ v u) (ENNReal.ofReal q) (gaussVec n) ≤
      ENNReal.ofReal (‖v‖ * Real.sqrt (6 * (1 + q))) := by
  have h := eLpNorm_lin_le (F := Vec n) (innerSL ℝ v).toLinearMap (norm_nonneg v)
    (fun x => by simpa using norm_inner_le_norm (𝕜 := ℝ) v x) (m := 1)
    (by
      calc Module.finrank ℝ (LinearMap.range (innerSL ℝ v).toLinearMap)
          ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℝ) hq
  unfold gaussVec
  simpa using h

/-- The decoupled chaos bound. -/
lemma DB (G : Mat n) (hG : ∀ i j, G i j = G j i) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun X : Fin 2 → Vec n => ∑ idx : Fin 2 → Fin n,
        (projMat E * G * projMat E) (idx 0) (idx 1) * ∏ i, X i (idx i))
      (ENNReal.ofReal q) (Measure.pi fun _ => gaussVec n) ≤
      ENNReal.ofReal (18 * q * Phi E G) := by
  set V : Vec n → Vec n := fun u => E.starProjection (mv G (E.starProjection u)) with hVdef
  have hV : Continuous V := continuous_V E G
  simp_rw [bilin_eq E G hG]
  have hcomp : (fun X : Fin 2 → Vec n => inner ℝ (V (X 0)) (X 1)) =
      (fun p : Vec n × Vec n => inner ℝ (V p.1) p.2) ∘
        MeasurableEquiv.piFinTwo (fun _ => Vec n) := rfl
  have hcont : Continuous (fun p : Vec n × Vec n => inner ℝ (V p.1) p.2) := by fun_prop
  rw [hcomp, eLpNorm_comp_measurePreserving hcont.aestronglyMeasurable
    (measurePreserving_piFinTwo (fun _ => gaussVec n))]
  set c := Real.sqrt (6 * (1 + q)) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hq0 : 0 < q := by linarith
  refine (eLpNorm_prod_le hcont.aestronglyMeasurable hq0 (h := fun u => c * ‖V u‖)
    (fun u => ?_)).trans ?_
  · rw [mul_comm]; exact eLpNorm_inner_le (V u) hq
  -- the outer variable
  set q' := max q 2 with hq'
  have hq'2 : 2 ≤ q' := le_max_right _ _
  have hqq' : q ≤ q' := le_max_left _ _
  have hq'0 : 0 < q' := by linarith
  have hsmul : (fun u => c * ‖V u‖) = c • fun u => ‖V u‖ := rfl
  rw [hsmul, eLpNorm_const_smul, eLpNorm_norm]
  have hVq : eLpNorm V (ENNReal.ofReal q) (gaussVec n) ≤ eLpNorm V (ENNReal.ofReal q') (gaussVec n) :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqq') hV.aestronglyMeasurable
  have hsq : eLpNorm V (ENNReal.ofReal q') (gaussVec n) ^ 2 ≤
      ENNReal.ofReal (Real.sqrt (6 * (1 + q')) * Phi E G) ^ 2 := by
    rw [← eLpNorm_normSq V hq'0]
    have hfun : (fun u => ‖V u‖ ^ 2) =
        fun u => ∑ a, (inner ℝ (E.starProjection (mv G (bE E a))) u) ^ 2 := by
      funext u
      rw [hVdef]; dsimp only
      rw [norm_proj_sq]
      simp_rw [inner_proj_mv E G hG]
    rw [hfun]
    refine (eLpNorm_sum_sq_le Finset.univ _ (fun a => by fun_prop) hq'2).trans ?_
    calc ∑ a, eLpNorm (fun u => inner ℝ (E.starProjection (mv G (bE E a))) u)
          (ENNReal.ofReal q') (gaussVec n) ^ 2
        ≤ ∑ a, ENNReal.ofReal (‖E.starProjection (mv G (bE E a))‖ *
            Real.sqrt (6 * (1 + q'))) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left' (eLpNorm_inner_le _ (by linarith)) 2
      _ = ENNReal.ofReal (Real.sqrt (6 * (1 + q')) * Phi E G) ^ 2 := by
          rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (Phi_nonneg E G))]
          simp_rw [← ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          congr 1
          simp_rw [mul_pow]
          rw [← Finset.sum_mul, sum_proj_mv_sq, mul_comm]
  have hV' : eLpNorm V (ENNReal.ofReal q') (gaussVec n) ≤
      ENNReal.ofReal (Real.sqrt (6 * (1 + q')) * Phi E G) :=
    (ENNReal.pow_le_pow_left_iff (by norm_num)).1 hsq
  have hcc : c * Real.sqrt (6 * (1 + q')) ≤ 18 * q := by
    have h1 : c ≤ Real.sqrt (6 * (1 + q')) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (6 * (1 + q')) * Real.sqrt (6 * (1 + q')) = 6 * (1 + q') :=
      Real.mul_self_sqrt (by linarith)
    have h3 : q' ≤ 2 * q := max_le (by linarith) (by linarith)
    nlinarith [Real.sqrt_nonneg (6 * (1 + q'))]
  calc ‖c‖ₑ * eLpNorm V (ENNReal.ofReal q) (gaussVec n)
      ≤ ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt (6 * (1 + q')) * Phi E G) := by
        rw [Real.enorm_eq_ofReal hc0]; exact mul_le_mul_right (hVq.trans hV') _
    _ = ENNReal.ofReal (c * Real.sqrt (6 * (1 + q')) * Phi E G) := by
        rw [← ENNReal.ofReal_mul hc0, mul_assoc]
    _ ≤ ENNReal.ofReal (18 * q * Phi E G) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcc (Phi_nonneg E G))

lemma sum_mul_delta (M : Mat n) :
    ∑ a, ∑ b, M a b * (if a = b then (1:ℝ) else 0) = ∑ a, M a a := by
  simp

/-- The centered quadratic chaos `Z_Eᵀ G Z_E - tr G_{EE}`. -/
lemma T1_bound (G : Mat n) (hG : ∀ i j, G i j = G j i) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun Z : Vec n => (((∑ i, ∑ j, E.starProjection Z i * G i j * E.starProjection Z j)
        - (G * projMat E).trace : ℝ) : ℂ)) (ENNReal.ofReal q) (gaussVec n) ≤
      ENNReal.ofReal (36 * q * Phi E G) := by
  set A := projMat E * G * projMat E with hAdef
  set A' : (Fin 2 → Fin n) → ℝ := fun idx => A (idx 0) (idx 1) with hA'def
  have hfun : (fun Z : Vec n => (((∑ i, ∑ j, E.starProjection Z i * G i j * E.starProjection Z j)
        - (G * projMat E).trace : ℝ) : ℂ)) =
      fun Z => ∑ idx, (A' idx : ℂ) * hermiteTensor n 2 Z idx := by
    funext Z
    rw [← quad_eq, ← trace_eq, sum_fin2]
    simp only [hA'def, herm2, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · exact (sum_mul_delta A).symm
  rw [hfun, ← map_sum_eq n 2 (by norm_num),
    eLpNorm_map_measure (by
      refine Continuous.aestronglyMeasurable ?_
      refine continuous_finsetSum _ fun idx _ => Continuous.mul continuous_const ?_
      simp_rw [herm2]; fun_prop) (by fun_prop)]
  have h65 := (lemma_6_5 n 2 (by norm_num)).2.1 A' q hq
  refine h65.trans ?_
  have hDB := DB E G hG hq
  calc ENNReal.ofReal (((2 : ℕ) : ℝ) ^ (((2 : ℕ) : ℝ) / 2)) *
        eLpNorm (fun X : Fin 2 → Vec n => ∑ idx, A' idx * ∏ i, X i (idx i))
          (ENNReal.ofReal q) (Measure.pi fun _ : Fin 2 => gaussVec n)
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (18 * q * Phi E G) := by
        refine mul_le_mul' (le_of_eq ?_) hDB
        congr 1; norm_num
    _ = ENNReal.ofReal (36 * q * Phi E G) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

end Quad

/-! ## Part E: the decomposition of `ε` and the inner bound -/

section Inner

variable {n : ℕ} (E : Submodule ℝ (Vec n))

lemma flatFluct_decomp (y Z : Vec n) (G G' : Mat n) (hG : ∀ i j, G i j = G j i) :
    flatFluct E y Z G G' =
      (-(1/2) : ℂ) * (((∑ i, ∑ j, E.starProjection Z i * G i j * E.starProjection Z j)
        - (G * projMat E).trace : ℝ) : ℂ)
      + I * ((∑ i, ∑ j, y i * G i j * E.starProjection Z j : ℝ) : ℂ)
      + (I / 2) * ∑ i, ∑ j, cplx y (E.starProjection Z) i * (G' i j : ℂ) *
          cplx y (E.starProjection Z) j := by
  unfold flatFluct flatQ center bilin cMat
  set z := E.starProjection Z with hz
  have hsw : ∑ i, ∑ j, (z i : ℂ) * (G i j : ℂ) * (y j : ℂ) =
      ∑ i, ∑ j, (y i : ℂ) * (G i j : ℂ) * (z j : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hG j i]; ring
  have key : ∀ i j, cplx y z i * ((G i j : ℂ) + I * (G' i j : ℂ)) * cplx y z j =
      (y i : ℂ) * G i j * y j - (z i : ℂ) * G i j * z j + I * ((y i : ℂ) * G i j * z j)
        + I * ((z i : ℂ) * G i j * y j) + I * (cplx y z i * (G' i j : ℂ) * cplx y z j) := by
    intro i j; simp only [cplx]
    linear_combination ((z i : ℂ) * G i j * z j) * I_sq
  simp_rw [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsw]
  push_cast
  ring

lemma T2_eq (y Z : Vec n) (G : Mat n) (hG : ∀ i j, G i j = G j i) :
    ∑ i, ∑ j, y i * G i j * E.starProjection Z j =
      inner ℝ (E.starProjection (mv G y)) Z := by
  rw [Submodule.inner_starProjection_left_eq_right, inner_eq_sum]
  simp only [mv_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hG j i]; ring

lemma T2_bound (y : Vec n) (G : Mat n) (hG : ∀ i j, G i j = G j i) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun Z : Vec n => ((∑ i, ∑ j, y i * G i j * E.starProjection Z j : ℝ) : ℂ))
      (ENNReal.ofReal q) (gaussVec n) ≤
      ENNReal.ofReal (‖E.starProjection (mv G y)‖ * Real.sqrt (6 * (1 + q))) := by
  simp_rw [T2_eq E y _ G hG]
  rw [eLpNorm_congr_norm_ae (g := fun Z => inner ℝ (E.starProjection (mv G y)) Z)
    (ae_of_all _ fun Z => by simp)]
  exact eLpNorm_inner_le _ hq

lemma norm_cplx_sq (y z : Vec n) : ∑ i, ‖cplx y z i‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, cplx, mul_comm I, Complex.normSq_add_mul_I, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

lemma T3_bound (y : Vec n) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun p : Vec n × Mat n => ∑ i, ∑ j, cplx y (E.starProjection p.1) i *
        (p.2 i j : ℂ) * cplx y (E.starProjection p.1) j) (ENNReal.ofReal q)
      ((gaussVec n).prod (goe n)) ≤
      ENNReal.ofReal (9 * Real.sqrt q * (‖y‖ ^ 2 + 6 * ((Module.finrank ℝ E : ℝ) + q))) := by
  have hq0 : 0 < q := by linarith
  have hcont : Continuous (fun p : Vec n × Mat n => ∑ i, ∑ j, cplx y (E.starProjection p.1) i *
        (p.2 i j : ℂ) * cplx y (E.starProjection p.1) j) := by
    unfold cplx; fun_prop
  refine (eLpNorm_prod_le hcont.aestronglyMeasurable hq0
    (h := fun Z => 9 * Real.sqrt q * (‖y‖ ^ 2 + ‖E.starProjection Z‖ ^ 2)) (fun Z => ?_)).trans ?_
  · have h3 := T3_inner (cplx y (E.starProjection Z)) hq
    rw [norm_cplx_sq] at h3
    exact h3
  set c := 9 * Real.sqrt q with hc
  have hc0 : 0 ≤ c := by positivity
  have hsmul : (fun Z : Vec n => c * (‖y‖ ^ 2 + ‖E.starProjection Z‖ ^ 2)) =
      c • ((fun _ => ‖y‖ ^ 2) + fun Z => ‖E.starProjection Z‖ ^ 2) := rfl
  rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal hc0]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hadd := eLpNorm_add_le (μ := gaussVec n) (p := ENNReal.ofReal q)
    (f := fun _ : Vec n => ‖y‖ ^ 2) (g := fun Z => ‖E.starProjection Z‖ ^ 2)
    aestronglyMeasurable_const (by fun_prop) h1
  have hconst : eLpNorm (fun _ : Vec n => ‖y‖ ^ 2) (ENNReal.ofReal q) (gaussVec n) =
      ENNReal.ofReal (‖y‖ ^ 2) := by
    rw [eLpNorm_const _ (by simp; linarith) (IsProbabilityMeasure.ne_zero _)]
    simp [Real.enorm_eq_ofReal (sq_nonneg _)]
  have hproj : eLpNorm (fun Z : Vec n => ‖E.starProjection Z‖ ^ 2) (ENNReal.ofReal q)
      (gaussVec n) ≤ ENNReal.ofReal (6 * ((Module.finrank ℝ E : ℝ) + q)) := by
    unfold gaussVec; exact eLpNorm_projSq_le E hq0
  calc ENNReal.ofReal c * eLpNorm ((fun _ => ‖y‖ ^ 2) + fun Z => ‖E.starProjection Z‖ ^ 2)
        (ENNReal.ofReal q) (gaussVec n)
      ≤ ENNReal.ofReal c * (ENNReal.ofReal (‖y‖ ^ 2) +
          ENNReal.ofReal (6 * ((Module.finrank ℝ E : ℝ) + q))) := by
        gcongr
        exact hadd.trans (by rw [hconst]; gcongr)
    _ = ENNReal.ofReal (c * (‖y‖ ^ 2 + 6 * ((Module.finrank ℝ E : ℝ) + q))) := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_mul hc0]

lemma eLpNorm_fst_mul (c : ℂ) (g : Vec n → ℂ) (hg : Continuous g) (p : ℝ≥0∞) :
    eLpNorm (fun q : Vec n × Mat n => c * g q.1) p ((gaussVec n).prod (goe n)) =
      ‖c‖ₑ * eLpNorm g p (gaussVec n) := by
  have : (fun q : Vec n × Mat n => c * g q.1) = c • (g ∘ Prod.fst) := rfl
  rw [this, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
    measurePreserving_fst]

lemma inner_bound (y : Vec n) (G : Mat n) (hG : ∀ i j, G i j = G j i) {l : ℝ} (hl : 1 ≤ l) :
    eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2) (ENNReal.ofReal l)
        ((gaussVec n).prod (goe n)) ≤
      ENNReal.ofReal (18 * l * Phi E G + ‖E.starProjection (mv G y)‖ * Real.sqrt (6 * (1 + l)) +
        9 / 2 * Real.sqrt l * (‖y‖ ^ 2 + 6 * ((Module.finrank ℝ E : ℝ) + l))) := by
  set g1 : Vec n → ℂ := fun Z => (((∑ i, ∑ j, E.starProjection Z i * G i j * E.starProjection Z j)
        - (G * projMat E).trace : ℝ) : ℂ) with hg1
  set g2 : Vec n → ℂ := fun Z => ((∑ i, ∑ j, y i * G i j * E.starProjection Z j : ℝ) : ℂ)
    with hg2
  set g3 : Vec n × Mat n → ℂ := fun p => ∑ i, ∑ j, cplx y (E.starProjection p.1) i *
        (p.2 i j : ℂ) * cplx y (E.starProjection p.1) j with hg3
  have hfun : (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2) =
      (fun q => (-(1/2) : ℂ) * g1 q.1) + (fun q => I * g2 q.1) + (fun q => (I / 2) * g3 q) := by
    funext q; exact flatFluct_decomp E y q.1 G q.2 hG
  have c1 : Continuous g1 := by rw [hg1]; fun_prop
  have c2 : Continuous g2 := by rw [hg2]; fun_prop
  have c3 : Continuous g3 := by rw [hg3]; unfold cplx; fun_prop
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal l := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hl
  rw [hfun]
  refine (eLpNorm_add_le (by fun_prop) (by fun_prop) h1).trans ?_
  refine (add_le_add (eLpNorm_add_le (by fun_prop) (by fun_prop) h1) le_rfl).trans ?_
  rw [eLpNorm_fst_mul _ _ c1, eLpNorm_fst_mul _ _ c2]
  have e3 : eLpNorm (fun q : Vec n × Mat n => I / 2 * g3 q) (ENNReal.ofReal l)
      ((gaussVec n).prod (goe n)) = ‖I / 2‖ₑ * eLpNorm g3 (ENNReal.ofReal l)
      ((gaussVec n).prod (goe n)) := by
    have : (fun q : Vec n × Mat n => I / 2 * g3 q) = (I / 2) • g3 := rfl
    rw [this, eLpNorm_const_smul]
  rw [e3]
  have b1 := T1_bound E G hG hl
  have b2 := T2_bound E y G hG hl
  have b3 := T3_bound E y hl
  have n1 : ‖(-(1/2) : ℂ)‖ₑ = ENNReal.ofReal (1/2) := by
    rw [← ofReal_norm]; congr 1; simp
  have n2 : ‖I‖ₑ = ENNReal.ofReal 1 := by rw [← ofReal_norm]; simp
  have n3 : ‖I / 2‖ₑ = ENNReal.ofReal (1/2) := by
    rw [← ofReal_norm]; congr 1; simp
  rw [n1, n2, n3]
  have hP := Phi_nonneg E G
  calc ENNReal.ofReal (1 / 2) * eLpNorm g1 (ENNReal.ofReal l) (gaussVec n) +
        ENNReal.ofReal 1 * eLpNorm g2 (ENNReal.ofReal l) (gaussVec n) +
        ENNReal.ofReal (1 / 2) * eLpNorm g3 (ENNReal.ofReal l) ((gaussVec n).prod (goe n))
      ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (36 * l * Phi E G) +
        ENNReal.ofReal 1 * ENNReal.ofReal (‖E.starProjection (mv G y)‖ *
          Real.sqrt (6 * (1 + l))) +
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (9 * Real.sqrt l *
          (‖y‖ ^ 2 + 6 * ((Module.finrank ℝ E : ℝ) + l))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end Inner

end VSPSqrt.Lemma42Aux

open VSPSqrt MeasureTheory ProbabilityTheory Complex VSPSqrt.Lemma42Aux in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n), y ∈ E →
      ∀ l p : ℝ, 1 ≤ l → l ≤ p →
        eLpNorm (fun G : Mat n =>
            eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2) (ENNReal.ofReal l)
              ((gaussVec n).prod (goe n)))
          (ENNReal.ofReal p) (goe n) ≤
          ENNReal.ofReal (C * l * (‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + p)) := by
  refine ⟨200, by norm_num, fun n E y _hy l p hl hlp => ?_⟩
  have hp : 1 ≤ p := hl.trans hlp
  set r : ℝ := (Module.finrank ℝ E : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  -- `G` is symmetric almost surely
  have hsymm : ∀ᵐ G ∂(goe n), ∀ i j, G i j = G j i := by
    rw [goe_eq, ae_map_iff (continuous_symL n).measurable.aemeasurable]
    · exact ae_of_all _ fun x i j => symL_symm n x i j
    · have : {G : Mat n | ∀ i j, G i j = G j i} = ⋂ i, ⋂ j, {G : Mat n | G i j = G j i} := by
        ext G; simp
      rw [this]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      have hm : ∀ a b : Fin n, Measurable fun G : Mat n => G a b := fun a b =>
        (measurable_pi_apply b).comp (measurable_pi_apply a)
      exact measurableSet_eq_fun (hm i j) (hm j i)
  set c : ℝ := Real.sqrt (6 * (1 + l)) with hc
  set K : ℝ := 9 / 2 * Real.sqrt l * (‖y‖ ^ 2 + 6 * (r + l)) with hK
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by positivity
  set B : Mat n → ℝ := (fun G => (18 * l) • Phi E G) +
      (fun G => c • ‖E.starProjection (mv G y)‖) + (fun _ => K) with hB
  have hmono : eLpNorm (fun G : Mat n =>
      eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2) (ENNReal.ofReal l)
        ((gaussVec n).prod (goe n))) (ENNReal.ofReal p) (goe n) ≤
      eLpNorm B (ENNReal.ofReal p) (goe n) := by
    refine eLpNorm_mono_enorm_ae (hsymm.mono fun G hG => ?_)
    rw [enorm_eq_self]
    refine (inner_bound E y G hG hl).trans ?_
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_abs_self _))
    simp only [hB, Pi.add_apply, smul_eq_mul]
    ring
  refine hmono.trans ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have cPhi := continuous_Phi E
  have cGy : Continuous fun G : Mat n => ‖E.starProjection (mv G y)‖ :=
    (E.starProjection.continuous.comp (continuous_mv_left y)).norm
  have hl0 : 0 ≤ l := by linarith
  have tri : eLpNorm B (ENNReal.ofReal p) (goe n) ≤
      ENNReal.ofReal (18 * l) * eLpNorm (fun G => Phi E G) (ENNReal.ofReal p) (goe n) +
      ENNReal.ofReal c * eLpNorm (fun G => ‖E.starProjection (mv G y)‖) (ENNReal.ofReal p)
        (goe n) + ENNReal.ofReal K := by
    rw [hB]
    have m1 : AEStronglyMeasurable (fun G : Mat n => (18 * l) • Phi E G) (goe n) :=
      (cPhi.const_smul (18 * l)).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun G : Mat n => c • ‖E.starProjection (mv G y)‖) (goe n) :=
      (cGy.const_smul c).aestronglyMeasurable
    refine (eLpNorm_add_le (m1.add m2) aestronglyMeasurable_const h1).trans ?_
    refine add_le_add ((eLpNorm_add_le m1 m2 h1).trans ?_) ?_
    · have e1 : (fun G : Mat n => (18 * l) • Phi E G) = (18 * l) • fun G => Phi E G := rfl
      have e2 : (fun G : Mat n => c • ‖E.starProjection (mv G y)‖) =
          c • fun G => ‖E.starProjection (mv G y)‖ := rfl
      rw [e1, e2, eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal hc0,
        Real.enorm_eq_ofReal (by positivity)]
    · rw [eLpNorm_const _ (by simp; linarith) (IsProbabilityMeasure.ne_zero _)]
      simp [Real.enorm_eq_ofReal hK0]
  refine tri.trans ?_
  have o1 := outer_Phi E hp
  have o2 := outer_Gy E y hp
  rw [← hr] at o1 o2
  set t : ℝ := Real.sqrt (6 * (r + p)) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  calc ENNReal.ofReal (18 * l) * eLpNorm (fun G => Phi E G) (ENNReal.ofReal p) (goe n) +
        ENNReal.ofReal c * eLpNorm (fun G => ‖E.starProjection (mv G y)‖) (ENNReal.ofReal p)
          (goe n) + ENNReal.ofReal K
      ≤ ENNReal.ofReal (18 * l) * ENNReal.ofReal (5 * (r + p)) +
        ENNReal.ofReal c * ENNReal.ofReal (2 * ‖y‖ * t) + ENNReal.ofReal K := by
        gcongr
    _ = ENNReal.ofReal (18 * l * (5 * (r + p)) + c * (2 * ‖y‖ * t) + K) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hK0]
    _ ≤ ENNReal.ofReal (200 * l * (‖y‖ ^ 2 + r + p)) := by
        apply ENNReal.ofReal_le_ofReal
        set sl := Real.sqrt l with hsl
        have hsl2 : sl ^ 2 = l := Real.sq_sqrt hl0
        have hsl1 : 1 ≤ sl := by rw [hsl]; exact Real.one_le_sqrt.mpr hl
        have hsll : sl ≤ l := by nlinarith
        have hc4 : c ≤ 4 * sl := by
          rw [hc, hsl, show (4 : ℝ) = Real.sqrt 16 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
        have ht2 : t ^ 2 = 6 * (r + p) := Real.sq_sqrt (by positivity)
        have hyt : 2 * ‖y‖ * t ≤ ‖y‖ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (‖y‖ - t)]
        have hny : 0 ≤ ‖y‖ := norm_nonneg y
        have hA : c * (2 * ‖y‖ * t) ≤ 4 * sl * (‖y‖ ^ 2 + 6 * (r + p)) := by
          rw [← ht2]
          exact mul_le_mul hc4 hyt (by positivity) (by positivity)
        have hKb : K ≤ 27 * l * (‖y‖ ^ 2 + r + p) := by
          rw [hK]
          have : ‖y‖ ^ 2 + 6 * (r + l) ≤ 6 * (‖y‖ ^ 2 + r + p) := by nlinarith
          calc 9 / 2 * sl * (‖y‖ ^ 2 + 6 * (r + l)) ≤ 9 / 2 * l * (6 * (‖y‖ ^ 2 + r + p)) := by
                gcongr
            _ = 27 * l * (‖y‖ ^ 2 + r + p) := by ring
        have hAb : 4 * sl * (‖y‖ ^ 2 + 6 * (r + p)) ≤ 24 * l * (‖y‖ ^ 2 + r + p) := by
          have : ‖y‖ ^ 2 + 6 * (r + p) ≤ 6 * (‖y‖ ^ 2 + r + p) := by nlinarith
          calc 4 * sl * (‖y‖ ^ 2 + 6 * (r + p)) ≤ 4 * l * (6 * (‖y‖ ^ 2 + r + p)) := by gcongr
            _ = 24 * l * (‖y‖ ^ 2 + r + p) := by ring
        have hy2 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
        nlinarith
