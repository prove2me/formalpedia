-- Prove2me | solution 1 for BLTCounting.AccuracySpace.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:17:03.993052+00:00
-- url     : https://prove2.me/submissions/0ce7128e-3273-4607-af31-b43d5e44ca3a

import Mathlib
import Definitions.hex_00.hex_6e.Def_BLTCounting_AccuracySpace_MatrixNorms
import Theorems.hex_67.hex_dd.Thm_BLTCounting_AccuracySpace_lemma_2_5
import Theorems.hex_d8.hex_60.Thm_BLTCounting_AccuracySpace_lemma_4_1

open Matrix BLTCounting.AccuracySpace
open scoped Matrix.Norms.L2Operator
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

open Cor43Aux Cor43AuxB

theorem solution (n d : ℕ) (c : ℕ → ℂ) (η : ℝ) (hη : 0 < η) (hc : IsBLT d c)
    (herr : coeffErr n sqrtSeq c ≤ η) (S : Finset ℕ) (hSne : S.Nonempty)
    (hS : S ⊆ Finset.Ico 1 ((n + 1) / 2)) (K : ℕ) (Q : Matrix S (Fin K) ℂ)
    (hQ : Qᴴ * Q = 1) :
    (Qᴴ * weightedHankel S c * Q).rank ≤ d ∧
      specNorm (Qᴴ * weightedHankel S sqrtSeq * Q - Qᴴ * weightedHankel S c * Q) ≤ 2 * η ∧
      ∃ hF : (Qᴴ * weightedHankel S sqrtSeq * Q).IsHermitian,
        eigCountAbove hF (2 * η) ≤ d := by
  have hSm : ∀ r ∈ S, 1 ≤ r ∧ r < (n + 1) / 2 := fun r hr => Finset.mem_Ico.mp (hS hr)
  obtain ⟨r0, hr0⟩ := hSne
  have hm1 : 1 ≤ (n + 1) / 2 := by have := hSm r0 hr0; omega
  -- rank
  have hrank : (Qᴴ * weightedHankel S c * Q).rank ≤ d :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((rank_weightedHankel_le S c).trans ((rank_hankelOn_le S ((n + 1) / 2)
        (fun r hr => (hSm r hr).2) c).trans (lemma_2_5 hc _ hm1))))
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
  have hdiff : Qᴴ * weightedHankel S sqrtSeq * Q - Qᴴ * weightedHankel S c * Q =
      Qᴴ * weightedHankel S e * Q := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, weightedHankel_sub, hcongr]
  have hspec : specNorm (Qᴴ * weightedHankel S sqrtSeq * Q - Qᴴ * weightedHankel S c * Q) ≤
      2 * η := by
    rw [hdiff]; exact (specNorm_compress Q hQ _).trans hHe
  have hF : (Qᴴ * weightedHankel S sqrtSeq * Q).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul Q (weightedHankel_sqrtSeq_hermitian S)
  exact ⟨hrank, hspec, hF, eigCount_le _ _ hF d hrank (2 * η) hspec⟩
