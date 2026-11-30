-- Prove2me | solution 1 for BLTCounting.AccuracySpace.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:31:45.773437+00:00
-- url     : https://prove2.me/submissions/6fd2b0b5-9a53-4e32-a0a5-60f43bc9c606

import Mathlib
import Definitions.hex_00.hex_6e.Def_BLTCounting_AccuracySpace_MatrixNorms
import Theorems.hex_67.hex_dd.Thm_BLTCounting_AccuracySpace_lemma_2_5
import Theorems.hex_d8.hex_60.Thm_BLTCounting_AccuracySpace_lemma_4_1

open Matrix BLTCounting.AccuracySpace
open scoped Matrix.Norms.L2Operator
open Real
open scoped ComplexOrder
namespace Cor43Aux

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma rank_eq_finrank_ker (B : Matrix n n ℂ) :
    B.rank + Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin B)) = Fintype.card n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin B)
  rw [finrank_euclideanSpace] at h1
  have h2 : B.rank = Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin B)) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.rank_eq_finrank_range_toLin B _ _
  omega

lemma re_inner_le (M : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (inner ℂ v (Matrix.toEuclideanLin M v)).re ≤ specNorm M * ‖v‖ ^ 2 := by
  calc (inner ℂ v (Matrix.toEuclideanLin M v)).re ≤ ‖inner ℂ v (Matrix.toEuclideanLin M v)‖ :=
        Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin M v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (specNorm M * ‖v‖) := by
        gcongr
        exact (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm v
    _ = specNorm M * ‖v‖ ^ 2 := by ring

theorem eigCount_le (A B : Matrix n n ℂ) (hA : A.IsHermitian) (d : ℕ) (hB : B.rank ≤ d)
    (τ : ℝ) (h : specNorm (A - B) ≤ τ) : eigCountAbove hA τ ≤ d := by
  classical
  by_contra hlt
  push Not at hlt
  set I : Finset n := Finset.univ.filter (fun i : n => τ < hA.eigenvalues i) with hI
  have hIc : eigCountAbove hA τ = I.card := rfl
  set b := hA.eigenvectorBasis
  let E : Submodule ℂ (EuclideanSpace ℂ n) := Submodule.span ℂ (Set.range (fun i : I => b i))
  have hE : Module.finrank ℂ E = I.card := by
    have hli : LinearIndependent ℂ (fun i : I => b i) :=
      b.orthonormal.linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card hli]; simp
  have hN := rank_eq_finrank_ker B
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq E (LinearMap.ker (Matrix.toEuclideanLin B))
  have hsle : Module.finrank ℂ ↥(E ⊔ LinearMap.ker (Matrix.toEuclideanLin B)) ≤ Fintype.card n := by
    have := Submodule.finrank_le (E ⊔ LinearMap.ker (Matrix.toEuclideanLin B))
    rwa [finrank_euclideanSpace] at this
  have hpos : 0 < Module.finrank ℂ ↥(E ⊓ LinearMap.ker (Matrix.toEuclideanLin B)) := by
    rw [hIc] at hlt; omega
  have hne : E ⊓ LinearMap.ker (Matrix.toEuclideanLin B) ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hpos; exact lt_irrefl _ hpos
  obtain ⟨v, hvmem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hvE : v ∈ E := (Submodule.mem_inf.mp hvmem).1
  have hvN : v ∈ LinearMap.ker (Matrix.toEuclideanLin B) := (Submodule.mem_inf.mp hvmem).2
  -- coordinates vanish outside I
  have hcoord : ∀ j, j ∉ I → b.repr v j = 0 := by
    intro j hj
    refine Submodule.span_induction (p := fun x _ => b.repr x j = 0) ?_ ?_ ?_ ?_ hvE
    · rintro x ⟨i, rfl⟩
      rw [OrthonormalBasis.repr_self, PiLp.single_apply]
      have : j ≠ (i : n) := fun h => hj (h ▸ i.2)
      simp [this]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  -- the action of A on coordinates
  have hTv : ∀ j, b.repr (Matrix.toEuclideanLin A v) j = (hA.eigenvalues j : ℂ) * b.repr v j := by
    intro j
    have hsum : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
    have hTb : ∀ i, Matrix.toEuclideanLin A (b i) = (hA.eigenvalues i : ℂ) • b i := by
      intro i
      have := hA.mulVec_eigenvectorBasis i
      rw [Matrix.toLpLin_apply, this]
      ext k
      simp only [PiLp.toLp_apply, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
      rfl
    conv_lhs => rw [hsum]
    simp only [map_sum, map_smul, hTb, OrthonormalBasis.repr_self, smul_smul]
    simp [Pi.single_apply, mul_comm]
  have hinner : inner ℂ v (Matrix.toEuclideanLin A v) =
      ∑ j, ((hA.eigenvalues j * ‖b.repr v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.repr.inner_map_map]
    simp only [PiLp.inner_apply, hTv, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [mul_assoc, Complex.mul_conj']
  have hnorm : ‖v‖ ^ 2 = ∑ j, ‖b.repr v j‖ ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  -- lower bound
  have hlow : τ * ‖v‖ ^ 2 < (inner ℂ v (Matrix.toEuclideanLin A v)).re := by
    rw [hinner, hnorm, Complex.re_sum, Finset.mul_sum]
    simp only [Complex.ofReal_re]
    have hex : ∃ j, b.repr v j ≠ 0 := by
      by_contra hc; push Not at hc
      apply hv0
      have : b.repr v = 0 := by ext j; simp [hc j]
      simpa using congrArg b.repr.symm this
    obtain ⟨j0, hj0⟩ := hex
    have hj0I : j0 ∈ I := by
      by_contra hn; exact hj0 (hcoord j0 hn)
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j ∈ I
      · have : τ < hA.eigenvalues j := (Finset.mem_filter.mp hj).2
        gcongr
      · simp [hcoord j hj]
    · refine ⟨j0, Finset.mem_univ _, ?_⟩
      have : τ < hA.eigenvalues j0 := (Finset.mem_filter.mp hj0I).2
      have : 0 < ‖b.repr v j0‖ ^ 2 := by positivity
      gcongr
  -- upper bound
  have hBv : Matrix.toEuclideanLin B v = 0 := hvN
  have hAv : Matrix.toEuclideanLin A v = Matrix.toEuclideanLin (A - B) v := by
    rw [map_sub, LinearMap.sub_apply, hBv, sub_zero]
  have hup := re_inner_le (A - B) v
  rw [← hAv] at hup
  have : specNorm (A - B) * ‖v‖ ^ 2 ≤ τ * ‖v‖ ^ 2 := by gcongr
  linarith

end Cor43Aux

namespace Cor43AuxB

lemma specNorm_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    specNorm A = ‖A‖ := rfl

lemma norm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  simp [Matrix.toLpLin_apply]

lemma specNorm_compress {S K : Type*} [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (Q : Matrix S K ℂ) (hQ : Qᴴ * Q = 1) (M : Matrix S S ℂ) :
    specNorm (Qᴴ * M * Q) ≤ specNorm M := by
  simp only [specNorm_eq]
  have hQQ : ‖Q‖ * ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hQ]; exact norm_one_le
  have h1 := Matrix.l2_opNorm_mul (Qᴴ * M) Q
  have h2 := Matrix.l2_opNorm_mul Qᴴ M
  rw [Matrix.l2_opNorm_conjTranspose] at h2
  calc ‖Qᴴ * M * Q‖ ≤ ‖Qᴴ * M‖ * ‖Q‖ := h1
    _ ≤ ‖Q‖ * ‖M‖ * ‖Q‖ := by gcongr
    _ = ‖M‖ * (‖Q‖ * ‖Q‖) := by ring
    _ ≤ ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := mul_one _

lemma weightedHankel_apply (S : Finset ℕ) (a : ℕ → ℂ) (r s : S) :
    weightedHankel S a r s =
      ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * a ((r : ℕ) + (s : ℕ)) *
        ((((s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
  simp [weightedHankel, weightDiag, hankelOn, Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma weightedHankel_sub (S : Finset ℕ) (a b : ℕ → ℂ) :
    weightedHankel S a - weightedHankel S b = weightedHankel S (a - b) := by
  ext r s; simp only [Matrix.sub_apply, weightedHankel_apply, Pi.sub_apply]; ring

lemma weightedHankel_congr (S : Finset ℕ) (a b : ℕ → ℂ)
    (h : ∀ r ∈ S, ∀ s ∈ S, a (r + s) = b (r + s)) :
    weightedHankel S a = weightedHankel S b := by
  ext r s; simp only [weightedHankel_apply, h r r.2 s s.2]

lemma weightedHankel_sqrtSeq_hermitian (S : Finset ℕ) :
    (weightedHankel S sqrtSeq).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, weightedHankel_apply, sqrtSeq, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  rw [add_comm (s : ℕ)]; ring

lemma rank_weightedHankel_le (S : Finset ℕ) (a : ℕ → ℂ) :
    (weightedHankel S a).rank ≤ (hankelOn S a).rank := by
  unfold weightedHankel
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma rank_hankelOn_le (S : Finset ℕ) (m : ℕ) (hS : ∀ r ∈ S, r < m) (a : ℕ → ℂ) :
    (hankelOn S a).rank ≤ (hankel m a).rank := by
  have : hankelOn S a = (hankel m a).submatrix (fun r : S => (⟨r, hS r r.2⟩ : Fin m))
      (fun r : S => (⟨r, hS r r.2⟩ : Fin m)) := by
    ext r s; simp [hankelOn, hankel]
  rw [this]; exact Matrix.rank_submatrix_le _ _ _

end Cor43AuxB

namespace L42Aux

noncomputable def fr (k : ℕ) : ℝ := (k.centralBinom : ℝ) / 4 ^ k

lemma fr_succ (k : ℕ) : fr (k + 1) = fr k * ((2 * k + 1) / (2 * k + 2)) := by
  have h := Nat.succ_mul_centralBinom_succ k
  have h' : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) * (k.centralBinom : ℝ) := by
    exact_mod_cast h
  unfold fr
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hc : ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) * (k.centralBinom : ℝ) / (k + 1) := by
    field_simp; linarith
  rw [hc, pow_succ]
  field_simp
  ring

lemma moment (k : ℕ) : ∫ t in (0 : ℝ)..π / 2, cos t ^ (2 * k) = π / 2 * fr k := by
  induction k with
  | zero => simp [fr]
  | succ k ih =>
    have h := integral_cos_pow (a := 0) (b := π / 2) (n := 2 * k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, h, ih, fr_succ]
    simp
    field_simp

lemma sqrtSeq_eq (k : ℕ) : sqrtSeq k = ((fr k : ℝ) : ℂ) := rfl

/-- The quadratic form of the weighted Hankel matrix as an integral. -/
lemma quad_eq (S : Finset ℕ) (z : S → ℂ) :
    star z ⬝ᵥ (weightedHankel S sqrtSeq *ᵥ z) =
      (((2 / π) * ∫ t in (0 : ℝ)..π / 2,
        ‖∑ r : S, ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * z r *
          ((cos t : ℂ) ^ (2 * (r : ℕ)))‖ ^ 2 : ℝ) : ℂ) := by
  have hpt : ∀ t : ℝ, ((‖∑ r : S, ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * z r * ((cos t : ℂ) ^ (2 * (r : ℕ)))‖ ^ 2 : ℝ) : ℂ) =
      ∑ r : S, ∑ s : S, (star (z r) * ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((((s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * z s) * (((cos t ^ (2 * ((r : ℕ) + s))) : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul, map_pow, Complex.conj_ofReal]
    push_cast
    rw [show 2 * ((r : ℕ) + (s : ℕ)) = 2 * (r : ℕ) + 2 * (s : ℕ) by ring, pow_add]
    rw [Complex.star_def]; ring
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finset_sum (fun r _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  have hin : ∀ r : S, ∫ t in (0 : ℝ)..π / 2, ∑ s : S, (star (z r) * ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      ((((s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * z s) * (((cos t ^ (2 * ((r : ℕ) + s))) : ℝ) : ℂ) =
      ∑ s : S, ∫ t in (0 : ℝ)..π / 2, (star (z r) * ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      ((((s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * z s) * (((cos t ^ (2 * ((r : ℕ) + s))) : ℝ) : ℂ) := by
    intro r
    exact intervalIntegral.integral_finset_sum (fun s _ => by
      apply Continuous.intervalIntegrable; fun_prop)
  simp_rw [hin]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, moment]
  rw [Finset.mul_sum]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [weightedHankel, weightDiag, hankelOn, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply, sqrtSeq_eq, Pi.star_apply]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma integral_pos_of_ne (S : Finset ℕ) (hS : ∀ r ∈ S, 0 < r) (z : S → ℂ) (hz : z ≠ 0) :
    0 < ∫ t in (0 : ℝ)..π / 2,
        ‖∑ r : S, ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * z r *
          ((cos t : ℂ) ^ (2 * (r : ℕ)))‖ ^ 2 := by
  classical
  set a : S → ℂ := fun r => ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * z r with ha
  obtain ⟨r0, hr0⟩ : ∃ r0, z r0 ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have ha0 : a r0 ≠ 0 := by
    have hpos : (0 : ℝ) < ((r0 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hS r0 r0.2) _
    simp only [ha]
    exact mul_ne_zero (by exact_mod_cast hpos.ne') hr0
  set p : Polynomial ℂ := ∑ r : S, Polynomial.monomial (2 * (r : ℕ)) (a r) with hp
  have hcoeff : p.coeff (2 * (r0 : ℕ)) = a r0 := by
    rw [hp, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single r0]
    · simp [Polynomial.coeff_monomial]
    · intro r _ hr
      rw [Polynomial.coeff_monomial, if_neg]
      intro h; apply hr; apply Subtype.ext; omega
    · simp
  have hp0 : p ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hcoeff; exact ha0 hcoeff.symm
  have heval : ∀ t : ℝ, p.eval (cos t : ℂ) =
      ∑ r : S, ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * z r * ((cos t : ℂ) ^ (2 * (r : ℕ))) := by
    intro t
    rw [hp, Polynomial.eval_finset_sum]
    simp [Polynomial.eval_monomial, ha]
  have hfin : {x : ℝ | p.eval (x : ℂ) = 0}.Finite := by
    apply Set.Finite.subset ((p.roots.toFinset.finite_toSet).preimage
      (Complex.ofReal_injective.injOn))
    intro x hx
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hp0).mpr hx
  obtain ⟨x0, hx0, hx0n⟩ := (Set.Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finite hfin
  have hx0n' : p.eval (x0 : ℂ) ≠ 0 := hx0n
  refine intervalIntegral.integral_pos (by positivity) (by fun_prop) (fun _ _ => by positivity)
    ⟨arccos x0, ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr hx0.1⟩, ?_⟩
  rw [← heval, cos_arccos (by linarith [hx0.1]) hx0.2]
  have : ‖p.eval (x0 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hx0n'
  positivity

end L42Aux

open Cor43Aux Cor43AuxB L42Aux

theorem solution (n d : ℕ) (c : ℕ → ℂ) (η : ℝ) (hη : 0 < η) (hc : IsBLT d c)
    (herr : coeffErr n sqrtSeq c ≤ η) (S : Finset ℕ) (hSne : S.Nonempty)
    (hS : S ⊆ Finset.Ico 1 ((n + 1) / 2)) :
    ∃ hP : (weightedHankel S sqrtSeq).PosDef,
      specNorm (weightedHankel S sqrtSeq - weightedHankel S c) =
          specNorm (weightedHankel S (sqrtSeq - c)) ∧
        specNorm (weightedHankel S (sqrtSeq - c)) ≤ 2 * η ∧
        eigCountAbove hP.isHermitian (2 * η) ≤ d := by
  have hSm : ∀ r ∈ S, 1 ≤ r ∧ r < (n + 1) / 2 := fun r hr => Finset.mem_Ico.mp (hS hr)
  obtain ⟨r0, hr0⟩ := hSne
  have hm1 : 1 ≤ (n + 1) / 2 := by have := hSm r0 hr0; omega
  -- positive definiteness
  have hP : (weightedHankel S sqrtSeq).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (weightedHankel_sqrtSeq_hermitian S)
      fun z hz => ?_
    rw [quad_eq]
    refine Complex.zero_lt_real.mpr (mul_pos (by positivity) ?_)
    exact integral_pos_of_ne S (fun r hr => (hSm r hr).1) z hz
  -- rank
  have hrank : (weightedHankel S c).rank ≤ d :=
    (rank_weightedHankel_le S c).trans ((rank_hankelOn_le S ((n + 1) / 2)
        (fun r hr => (hSm r hr).2) c).trans (lemma_2_5 hc _ hm1))
  -- norm
  set e : ℕ → ℂ := fun k => if k < n then sqrtSeq k - c k else 0 with he
  have hcongr : weightedHankel S (sqrtSeq - c) = weightedHankel S e := by
    apply weightedHankel_congr
    intro r hr s hs
    have h1 := hSm r hr; have h2 := hSm s hs
    have : r + s < n := by omega
    simp [he, this]
  have hsq : coeffErr n sqrtSeq c ^ 2 = ∑ k ∈ Finset.range n, ‖sqrtSeq k - c k‖ ^ 2 := by
    unfold coeffErr
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
  have herr0 : 0 ≤ coeffErr n sqrtSeq c := Real.sqrt_nonneg _
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖e k‖ ^ 2 ≤ η ^ 2 := by
    intro N
    calc ∑ k ∈ Finset.range N, ‖e k‖ ^ 2 ≤ ∑ k ∈ Finset.range (max N n), ‖e k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.mpr (le_max_left _ _)) (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range n, ‖e k‖ ^ 2 := by
          symm
          apply Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _))
          intro k _ hk
          have : ¬ k < n := by simpa using hk
          simp [he, this]
      _ = ∑ k ∈ Finset.range n, ‖sqrtSeq k - c k‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro k hk
          have : k < n := by simpa using hk
          simp [he, this]
      _ = coeffErr n sqrtSeq c ^ 2 := hsq.symm
      _ ≤ η ^ 2 := by gcongr
  have hHe : specNorm (weightedHankel S e) ≤ 2 * η := by
    have hS' : S ⊆ Finset.Ico 1 (max 4 ((n + 1) / 2)) := by
      intro r hr
      have := hSm r hr
      simp only [Finset.mem_Ico]; omega
    obtain ⟨h1, h2⟩ := lemma_4_1 (max 4 ((n + 1) / 2)) (le_max_left _ _) S hS' e
    have h3 := hsum (2 * max 4 ((n + 1) / 2) - 1)
    have h0 : 0 ≤ specNorm (weightedHankel S e) := norm_nonneg _
    nlinarith
  have hdiff : specNorm (weightedHankel S sqrtSeq - weightedHankel S c) ≤ 2 * η := by
    rw [weightedHankel_sub, hcongr]; exact hHe
  refine ⟨hP, by rw [weightedHankel_sub], by rw [hcongr]; exact hHe, ?_⟩
  exact eigCount_le _ _ hP.isHermitian d hrank (2 * η) hdiff
