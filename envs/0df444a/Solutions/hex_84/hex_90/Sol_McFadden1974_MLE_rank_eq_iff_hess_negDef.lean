-- Prove2me | solution 1 for McFadden1974.MLE.rank_eq_iff_hess_negDef
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:29:50.814913+00:00
-- url     : https://prove2.me/submissions/96c52ae2-353f-4549-8026-2e73567449c5

import Mathlib
import Definitions.hex_bd.hex_67.Def_McFadden1974_MLE_Model
import Definitions.hex_da.hex_d8.Def_McFadden1974_MLE_Axioms

/-!
# McFadden (1974): full rank is equivalent to a negative definite Hessian

Write `w_{jn} = z_{jn} - z̄_n(θ)` for the rows of the design matrix `A`.  The proof rests on
three facts:

* `⟪H(θ) γ, γ⟫ = -∑_n R_n ∑_j P_{jn}(θ) ⟪w_{jn}, γ⟫ ^ 2`, with `R_n > 0` and `P_{jn}(θ) > 0`;
* the entry of `A γ` at the row `(n, j)` is `⟪w_{jn}, γ⟫`;
* by rank-nullity, `rank A = K` if and only if `A v = 0` forces `v = 0`.
-/

open McFadden1974.MLE

open scoped RealInnerProductSpace

namespace McFadden1974MLESol31

/-- The selection probabilities (16) are strictly positive. -/
private theorem P_pos {K : ℕ} (d : Data K) (n : Fin d.N) (i : Fin (d.J n))
    (θ : EuclideanSpace ℝ (Fin K)) : 0 < d.P n i θ := by
  unfold Data.P
  have hne : Nonempty (Fin (d.J n)) := ⟨i⟩
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)

/-- Every trial is repeated at least once, so `R_n > 0`. -/
private theorem R_pos {K : ℕ} (d : Data K) (n : Fin d.N) : (0 : ℝ) < (d.R n : ℝ) := by
  have h : 0 < d.R n := d.observed n
  exact_mod_cast h

/-- The quadratic form of the Hessian (20):
`⟪H(θ) γ, γ⟫ = -∑_n R_n ∑_j P_{jn}(θ) ⟪z_{jn} - z̄_n(θ), γ⟫ ^ 2`. -/
private theorem hess_inner {K : ℕ} (d : Data K) (θ γ : EuclideanSpace ℝ (Fin K)) :
    ⟪d.hess θ γ, γ⟫ =
      -∑ n, (d.R n : ℝ) * ∑ j, d.P n j θ * ⟪d.z n j - d.zbar n θ, γ⟫ ^ 2 := by
  unfold Data.hess
  simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_neg_left, sum_inner, real_inner_smul_left, pow_two]

/-- The entry of `A γ` at the row `(n, j)` of the design matrix is `⟪z_{jn} - z̄_n(θ), γ⟫`. -/
private theorem designMatrix_mulVec {K : ℕ} (d : Data K) (θ γ : EuclideanSpace ℝ (Fin K))
    (p : Σ n : Fin d.N, Fin (d.J n)) :
    (d.designMatrix θ).mulVec (WithLp.ofLp γ) p = ⟪d.z p.1 p.2 - d.zbar p.1 θ, γ⟫ := by
  unfold Data.designMatrix
  simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- Rank-nullity: a real matrix with `K` columns has rank `K` exactly when its kernel is
trivial. -/
private theorem rank_eq_iff_mulVec {m : Type*} [Fintype m] {K : ℕ} (M : Matrix m (Fin K) ℝ) :
    M.rank = K ↔ ∀ v : Fin K → ℝ, M.mulVec v = 0 → v = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h
  have hk : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 ↔
      LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero
  unfold Matrix.rank
  constructor
  · intro hr v hv
    have h0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
    have hmem : v ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hv
    rw [hk.mp h0] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  · intro hinj
    have hbot : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      rw [Matrix.mulVecLin_apply] at hv
      exact hinj v hv
    have h0 := hk.mpr hbot
    omega

end McFadden1974MLESol31

theorem solution
    {K : ℕ} (d : Data K) (θ : EuclideanSpace ℝ (Fin K)) :
    (d.designMatrix θ).rank = K ↔
      ∀ γ : EuclideanSpace ℝ (Fin K), γ ≠ 0 → ⟪d.hess θ γ, γ⟫ < 0 := by
  rw [McFadden1974MLESol31.rank_eq_iff_mulVec]
  constructor
  · -- trivial kernel implies negative definite
    intro hker γ hγ
    rw [McFadden1974MLESol31.hess_inner, neg_lt_zero]
    -- `A γ ≠ 0`, so some entry `⟪w, γ⟫` of `A γ` is nonzero
    have hne : (d.designMatrix θ).mulVec (WithLp.ofLp γ) ≠ 0 := by
      intro h0
      apply hγ
      have h1 : WithLp.ofLp γ = 0 := hker _ h0
      exact (WithLp.ofLp_eq_zero 2).mp h1
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    rw [McFadden1974MLESol31.designMatrix_mulVec, Pi.zero_apply] at hp
    -- the inner sum belonging to the trial `p.1` is positive
    have hinner : 0 < ∑ j, d.P p.1 j θ * ⟪d.z p.1 j - d.zbar p.1 θ, γ⟫ ^ 2 :=
      Finset.sum_pos'
        (fun j _ => mul_nonneg (McFadden1974MLESol31.P_pos d p.1 j θ).le (sq_nonneg _))
        ⟨p.2, Finset.mem_univ _,
          mul_pos (McFadden1974MLESol31.P_pos d p.1 p.2 θ) (sq_pos_of_ne_zero hp)⟩
    -- hence so is the outer sum
    exact Finset.sum_pos'
      (fun n _ => mul_nonneg (McFadden1974MLESol31.R_pos d n).le
        (Finset.sum_nonneg fun j _ =>
          mul_nonneg (McFadden1974MLESol31.P_pos d n j θ).le (sq_nonneg _)))
      ⟨p.1, Finset.mem_univ _, mul_pos (McFadden1974MLESol31.R_pos d p.1) hinner⟩
  · -- negative definite implies trivial kernel
    intro hneg v hv
    by_contra hv0
    have hγ : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin K)) ≠ 0 := by
      intro h
      apply hv0
      exact (WithLp.toLp_eq_zero 2).mp h
    have h1 := hneg _ hγ
    rw [McFadden1974MLESol31.hess_inner] at h1
    -- every inner product `⟪w, v⟫` is an entry of `A v = 0`
    have h2 : ∀ (n : Fin d.N) (j : Fin (d.J n)),
        ⟪d.z n j - d.zbar n θ, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin K))⟫ = 0 := by
      intro n j
      have h3 := McFadden1974MLESol31.designMatrix_mulVec d θ (WithLp.toLp 2 v) ⟨n, j⟩
      rw [WithLp.ofLp_toLp, hv, Pi.zero_apply] at h3
      exact h3.symm
    -- so the quadratic form vanishes at `v`, contradicting `h1`
    simp only [h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, neg_zero, lt_self_iff_false] at h1
