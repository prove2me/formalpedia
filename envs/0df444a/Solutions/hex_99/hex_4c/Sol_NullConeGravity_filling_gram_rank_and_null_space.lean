-- Prove2me | solution 1 for NullConeGravity.filling_gram_rank_and_null_space
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:43:15.194807+00:00
-- url     : https://prove2.me/submissions/f42cace5-2f13-4a1a-a7d3-8c408bf1fc30

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank

open Matrix

theorem solution {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (v : ι → H) :
    let G := Matrix.gram ℂ v
    (∀ c : ι → ℂ, (star c ⬝ᵥ (G *ᵥ c)).re = ‖∑ i, c i • v i‖ ^ 2) ∧
      G.rank ≤ Module.finrank ℂ H ∧
      (∀ c : ι → ℂ, G *ᵥ c = 0 ↔ (∑ i, c i • v i) = 0) ∧
      (Module.finrank ℂ H < Fintype.card ι → ∃ c : ι → ℂ, c ≠ 0 ∧ G *ᵥ c = 0) := by
  classical
  intro G
  have quadratic (c : ι → ℂ) :
      (star c ⬝ᵥ (G *ᵥ c)).re = ‖∑ i, c i • v i‖ ^ 2 := by
    rw [show G = Matrix.gram ℂ v from rfl, Matrix.star_dotProduct_gram_mulVec]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  let b := stdOrthonormalBasis ℂ H
  let A : Matrix (Fin (Module.finrank ℂ H)) ι ℂ :=
    Matrix.of fun k j => inner ℂ (b k) (v j)
  have gramFactor : G = A.conjTranspose * A := by
    ext i j
    change (Matrix.gram ℂ v) i j = _
    rw [Matrix.gram_apply, Matrix.mul_apply, ← b.sum_inner_mul_inner (v i) (v j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    change inner ℂ (v i) (b k) * inner ℂ (b k) (v j) =
      star (inner ℂ (b k) (v i)) * inner ℂ (b k) (v j)
    exact congrArg (fun z : ℂ => z * inner ℂ (b k) (v j))
      (inner_conj_symm (𝕜 := ℂ) (v i) (b k)).symm
  have rankBound : G.rank ≤ Module.finrank ℂ H := by
    rw [gramFactor]
    exact (Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_le_card_width A.conjTranspose |>.trans_eq (Fintype.card_fin _))
  have null (c : ι → ℂ) : G *ᵥ c = 0 ↔ (∑ i, c i • v i) = 0 := by
    constructor
    · intro hc
      have hz : ‖∑ i, c i • v i‖ ^ 2 = 0 := by
        rw [← quadratic c, hc, dotProduct_zero, Complex.zero_re]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro hc
      ext i
      have hentry : inner ℂ (v i) (∑ j, c j • v j) = (G *ᵥ c) i := by
        simp only [show G = Matrix.gram ℂ v from rfl, inner_sum, Matrix.mulVec, dotProduct,
          Matrix.gram_apply, inner_smul_right, mul_comm]
      rw [← hentry, hc, inner_zero_right, Pi.zero_apply]
  refine ⟨quadratic, rankBound, null, ?_⟩
  intro hlarge
  have hdep : ¬ LinearIndependent ℂ v :=
    fun hind => (not_le_of_gt hlarge) hind.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc, i, hi⟩ := hdep
  exact ⟨c, fun h => hi (by simp [h]), (null c).mpr hc⟩
