-- Prove2me | solution 1 for NSChernoff.ns_trace_identity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T17:54:02.978057+00:00
-- url     : https://prove2.me/submissions/4aed05b8-de70-472e-a65a-f210acf05113

import Mathlib
import Definitions.hex_56.hex_dc.Def_NSChernoff_Quantum

open NSChernoff
open scoped InnerProductSpace ComplexOrder Matrix

private lemma inner_eq_sum {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    ⟪u, v⟫_ℂ = ∑ a, star (u a) * v a := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma ketBra_mul_ketBra {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    ketBra u * ketBra v = ⟪u, v⟫_ℂ • Matrix.of (fun a b => u a * star (v b)) := by
  ext a b
  simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    inner_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

private lemma ketBra_mul_ketBra_trace {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    (ketBra u * ketBra v).trace = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [ketBra_mul_ketBra, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  have hsum : (∑ a, Matrix.of (fun a b => u a * star (v b)) a a) = ⟪v, u⟫_ℂ := by
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  have hdiag : (∑ a, Matrix.diag (Matrix.of (fun a b => u a * star (v b))) a) = ⟪v, u⟫_ℂ := by
    simpa [Matrix.diag_apply] using hsum
  rw [hdiag, ← inner_conj_symm v u, mul_comm, RCLike.conj_mul]
  simp

private lemma sum_ketBra_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    ∑ i, ketBra (x i) = (1 : Matrix ι ι ℂ) := by
  ext a b
  let e : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single b (1 : ℂ))
  have hrep := congr_fun (congr_arg WithLp.ofLp (x.sum_repr' e)) a
  have hinner : ∀ i : ι, ⟪x i, e⟫_ℂ = star (x i b) := by
    intro i
    rw [inner_eq_sum]
    simp [e, Pi.single_apply]
  simp only [hinner] at hrep
  simpa [e, Matrix.sum_apply, ketBra, Matrix.one_apply, Pi.single_apply, mul_comm] using hrep

private lemma ketBra_star {ι : Type*} (v : EuclideanSpace ℂ ι) :
    star (ketBra v) = ketBra v := by
  ext a b
  simp [ketBra, mul_comm]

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

private lemma spectralDecomp_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} {x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {ev : ι → ℝ}
    (hx : IsSpectralDecomp ρ x ev) (k : ι) :
    ev k ∈ spectrum ℝ ρ := by
  rw [spectrum.mem_iff]
  intro hu
  rcases hu with ⟨u, hu⟩
  have hmul : (algebraMap ℝ (Matrix ι ι ℂ) (ev k) - ρ).mulVec (x k) = 0 := by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, spectralDecomp_mulVec hx k]
    ext a
    simp [Complex.real_smul]
  have hx0 : (x k : ι → ℂ) = 0 := by
    calc
      (x k : ι → ℂ) = (1 : Matrix ι ι ℂ).mulVec (x k) := (Matrix.one_mulVec _).symm
      _ = ((↑u⁻¹ : Matrix ι ι ℂ) * (↑u : Matrix ι ι ℂ)).mulVec (x k) := by simp
      _ = (↑u⁻¹ : Matrix ι ι ℂ).mulVec ((algebraMap ℝ (Matrix ι ι ℂ) (ev k) - ρ).mulVec (x k)) := by
            rw [Matrix.mulVec_mulVec, hu]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hnorm : ‖x k‖ = 1 := x.orthonormal.1 k
  have hxk0 : x k = 0 := by
    ext a
    exact congr_fun hx0 a
  rw [hxk0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private noncomputable def spectralCfcHom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (ev : ι → ℝ)
    (hx : IsSpectralDecomp ρ x ev) :
    C(spectrum ℝ ρ, ℝ) →⋆ₐ[ℝ] Matrix ι ι ℂ where
  toFun g := ∑ i, ((g ⟨ev i, spectralDecomp_mem_spectrum hx i⟩ : ℝ) : ℂ) • ketBra (x i)
  map_one' := by
    simp only [ContinuousMap.one_apply, Complex.ofReal_one, one_smul, sum_ketBra_eq_one]
  map_mul' g₁ g₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ketBra_mul_ketBra,
        orthonormal_iff_ite.mp x.orthonormal i i, if_pos rfl, one_smul]
      simp only [ContinuousMap.mul_apply, Complex.ofReal_mul]
      rfl
    · intro j _ hji
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ketBra_mul_ketBra,
        orthonormal_iff_ite.mp x.orthonormal i j, if_neg (Ne.symm hji), zero_smul, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  map_zero' := by simp
  map_add' g₁ g₂ := by
    simp only [ContinuousMap.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, ← Finset.smul_sum, sum_ketBra_eq_one]
    ext a b
    simp [Complex.real_smul]
  map_star' g := by
    simp only [star_sum, star_trivial, star_smul, Complex.star_def,
      Complex.conj_ofReal, ketBra_star]

private lemma spectralCfcHom_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (ev : ι → ℝ)
    (hx : IsSpectralDecomp ρ x ev) :
    Continuous (spectralCfcHom x ev hx) := by
  change Continuous fun g : C(spectrum ℝ ρ, ℝ) =>
    ∑ i, ((g ⟨ev i, spectralDecomp_mem_spectrum hx i⟩ : ℝ) : ℂ) • ketBra (x i)
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  have heval : Continuous fun g : C(spectrum ℝ ρ, ℝ) =>
      g ⟨ev i, spectralDecomp_mem_spectrum hx i⟩ :=
    continuous_eval_const (⟨ev i, spectralDecomp_mem_spectrum hx i⟩ : spectrum ℝ ρ)
  exact (Complex.continuous_ofReal.comp heval).smul continuous_const

private lemma matPow_eq_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    {x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {ev : ι → ℝ}
    (hx : IsSpectralDecomp ρ x ev) (t : ℝ) (ht : 0 ≤ t) :
    matPow ρ t = ∑ i, ((ev i ^ t : ℝ) : ℂ) • ketBra (x i) := by
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian
  have hcont : ContinuousOn (fun r : ℝ => r ^ t) (spectrum ℝ ρ) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [Real.rpow_zero]
      exact continuousOn_const
    · exact (Real.continuous_rpow_const ht_pos.le).continuousOn
  have heq : spectralCfcHom x ev hx = cfcHom hsa := by
    refine ContinuousMap.UniqueHom.eq_of_continuous_of_map_id (spectrum ℝ ρ)
      (spectralCfcHom x ev hx) (cfcHom hsa)
      (spectralCfcHom_continuous x ev hx) (cfcHom_continuous hsa) ?_
    rw [cfcHom_id hsa]
    change ∑ i, (ev i : ℂ) • ketBra (x i) = ρ
    exact hx.symm
  rw [matPow, cfc_apply (fun r : ℝ => r ^ t) ρ (hf := hcont) (ha := hsa), ← heq]
  rfl

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ0 ρ1 : Matrix ι ι ℂ)
    (h0 : IsDensityMatrix ρ0) (h1 : IsDensityMatrix ρ1)
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (ev0 ev1 : ι → ℝ)
    (hx : IsSpectralDecomp ρ0 x ev0) (hy : IsSpectralDecomp ρ1 y ev1)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∑ ij : ι × ι, nsP ev0 x y ij ^ (1 - s) * nsQ ev1 x y ij ^ s =
      ∑ i, ∑ j, ev0 i ^ (1 - s) * ev1 j ^ s * overlap x y i j) ∧
    (∑ i, ∑ j, ev0 i ^ (1 - s) * ev1 j ^ s * overlap x y i j = chernoffTrace ρ0 ρ1 s) := by
  have hev0 : ∀ i, 0 ≤ ev0 i := spectralDecomp_nonneg h0.1 hx
  have hev1 : ∀ j, 0 ≤ ev1 j := spectralDecomp_nonneg h1.1 hy
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  constructor
  · -- Part 1: algebra of real powers for all s ∈ [0, 1]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [nsP, nsQ]
    have hc : 0 ≤ overlap x y i j := sq_nonneg _
    rcases eq_or_lt_of_le hc with hc0 | hcpos
    · rw [← hc0, mul_zero, mul_zero, mul_zero]
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp
      · rw [Real.zero_rpow (ne_of_gt hs_pos), mul_zero]
    · rw [Real.mul_rpow (hev0 i) hc, Real.mul_rpow (hev1 j) hc]
      calc
        ev0 i ^ (1 - s) * overlap x y i j ^ (1 - s) * (ev1 j ^ s * overlap x y i j ^ s)
            = ev0 i ^ (1 - s) * ev1 j ^ s *
                (overlap x y i j ^ (1 - s) * overlap x y i j ^ s) := by ring
        _ = ev0 i ^ (1 - s) * ev1 j ^ s * overlap x y i j ^ ((1 - s) + s) := by
            rw [← Real.rpow_add hcpos]
        _ = ev0 i ^ (1 - s) * ev1 j ^ s * overlap x y i j := by
            rw [sub_add_cancel, Real.rpow_one]
  · -- Part 2: functional calculus and trace
    rw [chernoffTrace, matPow_eq_spectral h0.1 hx (1 - s) hs1, matPow_eq_spectral h1.1 hy s hs0]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ketBra_mul_ketBra_trace]
    norm_cast
