-- Prove2me | solution 1 for NSChernoff.eq_12_13
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T17:52:25.737941+00:00
-- url     : https://prove2.me/submissions/ec44429f-f06a-463b-bcaf-e61521bddfd5

import Mathlib
import Definitions.hex_56.hex_dc.Def_NSChernoff_Quantum
import Theorems.hex_6f.hex_51.Thm_NSChernoff_eq_7

open MeasureTheory NSChernoff
open scoped ENNReal InnerProductSpace ComplexOrder

private lemma inner_eq_sum {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    ⟪u, v⟫_ℂ = ∑ a, star (u a) * v a := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma ketBra_trace {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    (ketBra v).trace = (‖v‖ ^ 2 : ℂ) := by
  have h1 : (ketBra v).trace = ⟪v, v⟫_ℂ := by
    rw [Matrix.trace, inner_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.diag_apply, ketBra, mul_comm]
  rw [h1, inner_self_eq_norm_sq_to_K]
  simp

private lemma mul_ketBra_trace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    (A * ketBra v).trace = ⟪v, WithLp.toLp 2 (A.mulVec v)⟫_ℂ := by
  rw [Matrix.trace, inner_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma spectralDecomp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} {x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {ev : ι → ℝ}
    (hx : IsSpectralDecomp ρ x ev) (k : ι) :
    ρ.mulVec (x k) = (ev k : ℂ) • (x k : ι → ℂ) := by
  ext a
  rw [hx, Matrix.mulVec, dotProduct]
  simp only [Matrix.sum_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, smul_eq_mul,
    Finset.sum_mul, Pi.smul_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ i : ι,
      ∑ b, (ev i : ℂ) * (x i a * star (x i b)) * x k b =
        (ev i : ℂ) * x i a * ⟪x i, x k⟫_ℂ := by
    intro i
    rw [inner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hterm, orthonormal_iff_ite.mp x.orthonormal]
  simp

private lemma spectralDecomp_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} {x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {ev : ι → ℝ}
    (hρ : ρ.PosSemidef) (hx : IsSpectralDecomp ρ x ev) (k : ι) :
    0 ≤ ev k := by
  have hquad := hρ.dotProduct_mulVec_nonneg (x k).ofLp
  rw [spectralDecomp_mulVec hx k] at hquad
  have hval : star (x k : ι → ℂ) ⬝ᵥ ((ev k : ℂ) • (x k : ι → ℂ)) = (ev k : ℂ) := by
    have hnorm : ∑ a, star (x k a) * x k a = 1 := by
      rw [← inner_eq_sum, orthonormal_iff_ite.mp x.orthonormal k k, if_pos rfl]
    calc
      star (x k : ι → ℂ) ⬝ᵥ ((ev k : ℂ) • (x k : ι → ℂ))
          = ∑ a, star (x k a) * ((ev k : ℂ) * x k a) := by rfl
      _ = (ev k : ℂ) * ∑ a, star (x k a) * x k a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = (ev k : ℂ) := by rw [hnorm, mul_one]
  rw [hval] at hquad
  exact Complex.zero_le_real.mp hquad

private lemma spectralDecomp_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} {x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {ev : ι → ℝ}
    (hρ : IsDensityMatrix ρ) (hx : IsSpectralDecomp ρ x ev) :
    ∑ i, ev i = 1 := by
  have htr : ρ.trace = ((∑ i, ev i : ℝ) : ℂ) := by
    rw [hx, Matrix.trace_sum]
    simp [Matrix.trace_smul, ketBra_trace, x.orthonormal.1]
  have h1 : ((∑ i, ev i : ℝ) : ℂ) = 1 := htr.symm.trans hρ.2
  exact_mod_cast h1

private lemma sum_overlap_right {ι : Type*} [Fintype ι]
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i : ι) :
    ∑ j, overlap x y i j = 1 := by
  have h := y.sum_sq_norm_inner_right (x i)
  have hnorm : ‖x i‖ = 1 := x.orthonormal.1 i
  rw [hnorm, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [overlap, norm_inner_symm]

private lemma sum_overlap_left {ι : Type*} [Fintype ι]
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (j : ι) :
    ∑ i, overlap x y i j = 1 := by
  have h := x.sum_sq_norm_inner_right (y j)
  have hnorm : ‖y j‖ = 1 := y.orthonormal.1 j
  rw [hnorm, one_pow] at h
  exact h

private lemma hermitian_inner_mulVec {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    ⟪WithLp.toLp 2 (A.mulVec u), v⟫_ℂ = ⟪u, WithLp.toLp 2 (A.mulVec v)⟫_ℂ := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hba : star (A a b) = A b a := by
    have := congr_fun (congr_fun hA b) a
    simpa [Matrix.conjTranspose_apply] using this
  rw [hba]
  ring

private lemma isTestProjection_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : Matrix ι ι ℂ} (hr : IsTestProjection r) :
    IsTestProjection (1 - r) := by
  refine ⟨Matrix.isHermitian_one.sub hr.1, ?_⟩
  calc
    (1 - r) * (1 - r) = 1 - r - r + r * r := by noncomm_ring
    _ = 1 - r := by rw [hr.2]; abel

private lemma proj_mul_ketBra_trace_re {ι : Type*} [Fintype ι]
    {r : Matrix ι ι ℂ} (hr : IsTestProjection r) (v : EuclideanSpace ℂ ι) :
    ((r * ketBra v).trace).re = ‖WithLp.toLp 2 (r.mulVec v)‖ ^ 2 := by
  have h1 : (r * ketBra v).trace = (‖WithLp.toLp 2 (r.mulVec v)‖ ^ 2 : ℂ) := by
    rw [mul_ketBra_trace]
    have hrr : WithLp.toLp 2 (r.mulVec v) = WithLp.toLp 2 (r.mulVec (r.mulVec v)) := by
      congr 1
      rw [Matrix.mulVec_mulVec, hr.2]
    conv_lhs => rw [hrr]
    rw [← hermitian_inner_mulVec hr.1, inner_self_eq_norm_sq_to_K]
    simp
  rw [h1, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma proj_mul_spectral_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r ρ : Matrix ι ι ℂ} (hr : IsTestProjection r)
    {x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {ev : ι → ℝ}
    (hx : IsSpectralDecomp ρ x ev) :
    ((r * ρ).trace).re = ∑ i, ev i * ‖WithLp.toLp 2 (r.mulVec (x i))‖ ^ 2 := by
  rw [hx, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, proj_mul_ketBra_trace_re hr (x i)]

private lemma pointwise_min_sq_bound (a b : ℂ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 / 2 : ℝ) * min u v * ‖a + b‖ ^ 2 ≤ u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : 0 ≤ ‖a + b‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hmin_nonneg : 0 ≤ min u v := le_min hu hv
  have hstep1 : (1 / 2 : ℝ) * min u v * ‖a + b‖ ^ 2 ≤ min u v * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith
  have hstep2 : min u v * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2 := by
    have hmu : min u v * ‖a‖ ^ 2 ≤ u * ‖a‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left u v) (sq_nonneg _)
    have hmv : min u v * ‖b‖ ^ 2 ≤ v * ‖b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right u v) (sq_nonneg _)
    linarith
  linarith

private lemma dirac_sum_eq_count_withDensity {X : Type*} [Fintype X] (p : X → ℝ) :
    letI : MeasurableSpace X := ⊤
    (∑ x, ENNReal.ofReal (p x) • Measure.dirac x) =
      Measure.count.withDensity (fun x => ENNReal.ofReal (p x)) := by
  let _ : MeasurableSpace X := ⊤
  ext s hs
  rw [withDensity_apply _ hs, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [← lintegral_indicator hs, lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ0 ρ1 : Matrix ι ι ℂ)
    (h0 : IsDensityMatrix ρ0) (h1 : IsDensityMatrix ρ1)
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (ev0 ev1 : ι → ℝ)
    (hx : IsSpectralDecomp ρ0 x ev0) (hy : IsSpectralDecomp ρ1 y ev1)
    (r : Matrix ι ι ℂ) (hr : IsTestProjection r) :
    (∑ i, ∑ j, (1 / 4 : ℝ) * min (ev0 i) (ev1 j) * overlap x y i j ≤ qErr ρ0 ρ1 r) ∧
    (∑ i, ∑ j, (1 / 4 : ℝ) * min (ev0 i) (ev1 j) * overlap x y i j =
      (1 / 4 : ℝ) * ∑ ij : ι × ι, min (nsP ev0 x y ij) (nsQ ev1 x y ij)) ∧
    ((∀ ij, 0 ≤ nsP ev0 x y ij) ∧ ∑ ij : ι × ι, nsP ev0 x y ij = 1) ∧
    ((∀ ij, 0 ≤ nsQ ev1 x y ij) ∧ ∑ ij : ι × ι, nsQ ev1 x y ij = 1) ∧
    ENNReal.ofReal ((1 / 2 : ℝ) * ∑ ij : ι × ι, min (nsP ev0 x y ij) (nsQ ev1 x y ij)) =
      discreteBayesErr (nsP ev0 x y) (nsQ ev1 x y) := by
  have hev0 : ∀ i, 0 ≤ ev0 i := spectralDecomp_nonneg h0.1 hx
  have hev1 : ∀ j, 0 ≤ ev1 j := spectralDecomp_nonneg h1.1 hy
  have hsum0 : ∑ i, ev0 i = 1 := spectralDecomp_sum_eq_one h0 hx
  have hsum1 : ∑ j, ev1 j = 1 := spectralDecomp_sum_eq_one h1 hy
  have hover_nonneg : ∀ i j, 0 ≤ overlap x y i j := fun i j => sq_nonneg _
  have hP_nonneg : ∀ ij, 0 ≤ nsP ev0 x y ij := fun ij =>
    mul_nonneg (hev0 ij.1) (hover_nonneg ij.1 ij.2)
  have hQ_nonneg : ∀ ij, 0 ≤ nsQ ev1 x y ij := fun ij =>
    mul_nonneg (hev1 ij.2) (hover_nonneg ij.1 ij.2)
  have hP_sum : ∑ ij : ι × ι, nsP ev0 x y ij = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [nsP, ← Finset.mul_sum, sum_overlap_right, mul_one, hsum0]
  have hQ_sum : ∑ ij : ι × ι, nsQ ev1 x y ij = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [nsQ, ← Finset.mul_sum, sum_overlap_left, mul_one, hsum1]
  refine ⟨?_, ?_, ⟨hP_nonneg, hP_sum⟩, ⟨hQ_nonneg, hQ_sum⟩, ?_⟩
  · -- Part 1: Eq. (10), quantum error lower bound
    have hqErr :
        qErr ρ0 ρ1 r =
          2⁻¹ * (∑ i, ev0 i * ‖WithLp.toLp 2 (r.mulVec (x i))‖ ^ 2 +
            ∑ j, ev1 j * ‖WithLp.toLp 2 ((1 - r).mulVec (y j))‖ ^ 2) := by
      rw [qErr, Matrix.trace_add, Complex.add_re,
        proj_mul_spectral_trace_re hr hx,
        proj_mul_spectral_trace_re (isTestProjection_one_sub hr) hy]
    have hterm0 : ∀ i, ‖WithLp.toLp 2 (r.mulVec (x i))‖ ^ 2 =
        ∑ j, ‖⟪x i, WithLp.toLp 2 (r.mulVec (y j))⟫_ℂ‖ ^ 2 := by
      intro i
      rw [← y.sum_sq_norm_inner_right (WithLp.toLp 2 (r.mulVec (x i)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hermitian_inner_mulVec hr.1 (y j) (x i), norm_inner_symm]
    have hterm1 : ∀ j, ‖WithLp.toLp 2 ((1 - r).mulVec (y j))‖ ^ 2 =
        ∑ i, ‖⟪x i, WithLp.toLp 2 ((1 - r).mulVec (y j))⟫_ℂ‖ ^ 2 := by
      intro j
      exact (x.sum_sq_norm_inner_right (WithLp.toLp 2 ((1 - r).mulVec (y j)))).symm
    have hexpand :
        ∑ i, ev0 i * ‖WithLp.toLp 2 (r.mulVec (x i))‖ ^ 2 +
          ∑ j, ev1 j * ‖WithLp.toLp 2 ((1 - r).mulVec (y j))‖ ^ 2 =
        ∑ i, ∑ j, (ev0 i * ‖⟪x i, WithLp.toLp 2 (r.mulVec (y j))⟫_ℂ‖ ^ 2 +
          ev1 j * ‖⟪x i, WithLp.toLp 2 ((1 - r).mulVec (y j))⟫_ℂ‖ ^ 2) := by
      simp_rw [hterm0, hterm1, Finset.mul_sum]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
    rw [hqErr, hexpand, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hadd :
        ⟪x i, WithLp.toLp 2 (r.mulVec (y j))⟫_ℂ +
          ⟪x i, WithLp.toLp 2 ((1 - r).mulVec (y j))⟫_ℂ = ⟪x i, y j⟫_ℂ := by
      rw [← inner_add_right]
      congr 1
      ext a
      simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hpt := pointwise_min_sq_bound
      ⟪x i, WithLp.toLp 2 (r.mulVec (y j))⟫_ℂ
      ⟪x i, WithLp.toLp 2 ((1 - r).mulVec (y j))⟫_ℂ
      (hev0 i) (hev1 j)
    rw [hadd] at hpt
    dsimp only [overlap]
    linarith
  · -- Part 2: Eq. (12)
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [nsP, nsQ]
    rw [← min_mul_of_nonneg _ _ (hover_nonneg i j)]
    ring
  · -- Part 5: Eq. (13) via NSChernoff.eq_7
    let _ : MeasurableSpace (ι × ι) := ⊤
    let p0 : ι × ι → ℝ≥0∞ := fun ij => ENNReal.ofReal (nsP ev0 x y ij)
    let p1 : ι × ι → ℝ≥0∞ := fun ij => ENNReal.ofReal (nsQ ev1 x y ij)
    let P : Measure (ι × ι) := ∑ ij, p0 ij • Measure.dirac ij
    let Q : Measure (ι × ι) := ∑ ij, p1 ij • Measure.dirac ij
    have hP_prob : IsProbabilityMeasure P := by
      constructor
      simp only [P, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one, p0]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ => hP_nonneg ij), hP_sum, ENNReal.ofReal_one]
    have hQ_prob : IsProbabilityMeasure Q := by
      constructor
      simp only [Q, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one, p1]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ => hQ_nonneg ij), hQ_sum, ENNReal.ofReal_one]
    have hP_wd : P = Measure.count.withDensity p0 := dirac_sum_eq_count_withDensity (nsP ev0 x y)
    have hQ_wd : Q = Measure.count.withDensity p1 := dirac_sum_eq_count_withDensity (nsQ ev1 x y)
    have hp0 : Measurable p0 := fun _ _ => trivial
    have hp1 : Measurable p1 := fun _ _ => trivial
    have heq7 := NSChernoff.eq_7 P Q Measure.count p0 p1 hp0 hp1 hP_wd hQ_wd
    change ENNReal.ofReal ((1 / 2 : ℝ) * ∑ ij : ι × ι, min (nsP ev0 x y ij) (nsQ ev1 x y ij)) =
      bayesErr P Q
    rw [heq7.1, heq7.2, lintegral_count, tsum_fintype]
    have hmin_nonneg : ∀ ij : ι × ι, 0 ≤ min (nsP ev0 x y ij) (nsQ ev1 x y ij) := fun ij =>
      le_min (hP_nonneg ij) (hQ_nonneg ij)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_sum_of_nonneg (fun ij _ => hmin_nonneg ij)]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [hhalf]
    congr 1
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [p0, p1]
    exact Monotone.map_min (fun _ _ h => ENNReal.ofReal_le_ofReal h)
