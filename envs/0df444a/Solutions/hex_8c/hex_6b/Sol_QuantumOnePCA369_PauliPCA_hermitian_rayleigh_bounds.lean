-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.hermitian_rayleigh_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:09:32.897624+00:00
-- url     : https://prove2.me/submissions/e665dd32-72cf-4fef-8cba-45da8339384f

import Mathlib
open Matrix
open scoped Matrix.Norms.L2Operator
namespace QuantumOnePCA369.PauliPCA.RBaux
open Module InnerProductSpace
section Abstract
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E} {m : ℕ}
lemma re_inner_apply_eq_sum (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m) (x : E) :
    RCLike.re (inner 𝕜 (T x) x) =
      ∑ k, hT.eigenvalues hn k * ‖inner 𝕜 (hT.eigenvectorBasis hn k) (x)‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  have h : inner 𝕜 (T x) (x) = ∑ k, (hT.eigenvalues hn k : 𝕜) * ((‖inner 𝕜 (b k) (x)‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← b.sum_inner_mul_inner (T x) x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT (x) (b k), hT.apply_eigenvectorBasis hn k, inner_smul_right, mul_assoc]
    congr 1
    rw [← inner_conj_symm, RCLike.conj_mul]
    norm_cast
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
end Abstract
section MatrixForm
variable {n : Type} [Fintype n] [DecidableEq n]
lemma quad_eq (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    RCLike.re (inner ℂ (Matrix.toEuclideanLin M x) x) =
      (star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)).re := by
  rw [← inner_conj_symm, RCLike.conj_re, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl
omit [DecidableEq n] in
lemma norm_sq_eq (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl
lemma rayleigh_le_norm (B : Matrix n n ℂ) (x : n → ℂ) :
    ‖star x ⬝ᵥ (B *ᵥ x)‖ ≤ ‖B‖ * (star x ⬝ᵥ x).re := by
  set X : EuclideanSpace ℂ n := WithLp.toLp 2 x
  set Y : EuclideanSpace ℂ n := WithLp.toLp 2 (B *ᵥ x)
  have hin : star x ⬝ᵥ (B *ᵥ x) = inner ℂ X Y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hY : ‖Y‖ ≤ ‖B‖ * ‖X‖ := l2_opNorm_mulVec B X
  have hX : ‖X‖ ^ 2 = (star x ⬝ᵥ x).re := norm_sq_eq X
  rw [hin, ← hX]
  calc ‖inner ℂ X Y‖ ≤ ‖X‖ * ‖Y‖ := norm_inner_le_norm X Y
    _ ≤ ‖X‖ * (‖B‖ * ‖X‖) := mul_le_mul_of_nonneg_left hY (norm_nonneg _)
    _ = ‖B‖ * ‖X‖ ^ 2 := by ring
theorem rayleigh_bounds (A : Matrix n n ℂ) (hA : A.IsHermitian) (h0 : 0 < Fintype.card n)
    (x : n → ℂ) :
    hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt h0 Nat.one_pos⟩ * (star x ⬝ᵥ x).re ≤
        (star x ⬝ᵥ (A *ᵥ x)).re ∧
      (star x ⬝ᵥ (A *ᵥ x)).re ≤ hA.eigenvalues₀ ⟨0, h0⟩ * (star x ⬝ᵥ x).re ∧
      ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖A‖ * (star x ⬝ᵥ x).re := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  set X : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hq := re_inner_apply_eq_sum hT finrank_euclideanSpace X
  have hpars := (hT.eigenvectorBasis finrank_euclideanSpace).sum_sq_norm_inner_right X
  rw [quad_eq] at hq
  have hX : ‖X‖ ^ 2 = (star x ⬝ᵥ x).re := norm_sq_eq X
  change (star x ⬝ᵥ (A *ᵥ x)).re = _ at hq
  refine ⟨?_, ?_, rayleigh_le_norm A x⟩
  · rw [hq, ← hX, ← hpars, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact hT.eigenvalues_antitone finrank_euclideanSpace (Fin.le_def.2 (by
      show (k : ℕ) ≤ Fintype.card n - 1
      have := k.isLt; omega))
  · rw [hq, ← hX, ← hpars, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact hT.eigenvalues_antitone finrank_euclideanSpace (Fin.le_def.2 (Nat.zero_le _))
end MatrixForm
end QuantumOnePCA369.PauliPCA.RBaux
open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (h0 : 0 < Fintype.card n) (x : n → ℂ), hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt h0 Nat.one_pos⟩ * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re ∧ (star x ⬝ᵥ (A *ᵥ x)).re ≤ hA.eigenvalues₀ ⟨0, h0⟩ * (star x ⬝ᵥ x).re ∧ ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖A‖ * (star x ⬝ᵥ x).re := by
  intro n _ _ A hA h0 x
  exact QuantumOnePCA369.PauliPCA.RBaux.rayleigh_bounds A hA h0 x
