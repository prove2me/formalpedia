-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P53.productDR_density
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:36:44.817073+00:00
-- url     : https://prove2.me/submissions/9437ef62-a5b0-47bc-a2a3-ae7cf1f34eb0

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section
open MeasureTheory
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P39
open QAlgorithms.Papers.Independent.Intake100.P53
open scoped ComplexConjugate Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

private lemma pureDensity_psd {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : (pureDensity v).PosSemidef := by
  let A : Matrix Unit ι ℂ := fun _ j => conj (v j)
  have h : A.conjTranspose * A = pureDensity v := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change star (conj (v i)) * conj (v j) = v i * conj (v j)
    rw [show star (conj (v i)) = v i by simp]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self A

private lemma factorVector_norm_sq (p : ℝ) (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (i : Bool) :
    ‖factorVector p i‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : 0 ≤ 1 - p := by linarith
  have hp : 0 ≤ p := by linarith
  cases i <;>
    simp [factorVector, WithLp.ofLp_toLp, Complex.sq_norm, Complex.normSq_ofReal]
  all_goals nlinarith [Real.sq_sqrt hp, Real.sq_sqrt h1]

private lemma pureDensity_factor_trace (p : ℝ) (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (i : Bool) :
    (pureDensity (factorVector p i)).trace = 1 := by
  rw [show (pureDensity (factorVector p i)).trace =
      ((‖factorVector p i‖ ^ 2 : ℝ) : ℂ) by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pureDensity, Matrix.trace, Complex.sq_norm]
    rw [Complex.mul_conj, Complex.mul_conj]]
  rw [factorVector_norm_sq p hp0 hp1 i]
  norm_num

private lemma productDyad_psd (M : BinaryProductModel) (i j : Bool) :
    (productDyad M i j).PosSemidef := by
  unfold productDyad
  have h : Matrix.kronecker (pureDensity (factorVector M.p i))
      (pureDensity (factorVector M.q j)) =
      Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2)
        (pureDensity (factorVector M.p i)) (pureDensity (factorVector M.q j)) := rfl
  rw [h]
  exact Matrix.PosSemidef.kronecker (pureDensity_psd _) (pureDensity_psd _)

private lemma productDyad_trace (M : BinaryProductModel) (i j : Bool) :
    (productDyad M i j).trace = 1 := by
  unfold productDyad
  have h : Matrix.kronecker (pureDensity (factorVector M.p i))
      (pureDensity (factorVector M.q j)) =
      Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2)
        (pureDensity (factorVector M.p i)) (pureDensity (factorVector M.q j)) := rfl
  rw [h, Matrix.trace_kronecker,
    pureDensity_factor_trace M.p (by linarith [M.p_lower]) M.p_upper i,
    pureDensity_factor_trace M.q (by linarith [M.q_lower]) M.q_upper j]
  norm_num

theorem solution (M : BinaryProductModel) :
    ∀ i, QAlgorithms.IsDensityMatrix (productDR M i) := by
  intro i
  constructor
  · unfold productDR
    apply Matrix.PosSemidef.add
    · exact Matrix.PosSemidef.smul (productDyad_psd M i i)
        (Complex.zero_le_real.mpr (by linarith [M.e_upper]))
    · exact Matrix.PosSemidef.smul (productDyad_psd M i (!i))
        (Complex.zero_le_real.mpr M.e_lower)
  · unfold productDR
    simp only [Matrix.trace_add, Matrix.trace_smul, productDyad_trace, smul_eq_mul]
    norm_num

end
