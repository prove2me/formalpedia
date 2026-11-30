-- Prove2me | solution 1 for SignFreeOracle.Separation.proposition_3_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:01:28.71831+00:00
-- url     : https://prove2.me/submissions/f3801e31-4caa-4c46-900d-ad0b39b4f318

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_94.hex_2d.Def_SignFreeOracle_Separation_MA
import Theorems.hex_c9.hex_1d.Thm_SignFreeOracle_Separation_lemma_2_4
import Theorems.hex_c7.hex_a8.Thm_SignFreeOracle_Separation_lemma_3_11
import Theorems.hex_e5.hex_38.Thm_SignFreeOracle_Separation_Diag_yes_maxDegree

set_option autoImplicit false

namespace SignFreeOracle.Separation.SPECB

open SignFreeOracle.Separation

theorem perron_le_adjNorm {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : perron G ≤ adjNorm G := by
  classical
  unfold perron adjNorm SpecExtremalConj.specRad
  set A := G.adjMatrix ℝ
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let f : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have hf : ∀ x : EuclideanSpace ℝ V,
      (WithLp.toLp 2 (fun v => ∑ u, (if G.Adj v u then (1 : ℝ) else 0) * x u) :
        EuclideanSpace ℝ V) = f x := by
    intro x
    ext v
    simp [f, Matrix.toEuclideanLin, A, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
  have hbdd : BddAbove {z : ℝ | ∃ x : EuclideanSpace ℝ V, ‖x‖ = 1 ∧
      z = ‖(WithLp.toLp 2 (fun v => ∑ u, (if G.Adj v u then (1 : ℝ) else 0) * x u) :
        EuclideanSpace ℝ V)‖} := by
    refine ⟨‖f‖, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    rw [hf]
    simpa [hx] using f.le_opNorm x
  apply ciSup_le
  intro i
  apply le_csSup_of_le hbdd
  · refine ⟨hA.eigenvectorBasis i, hA.eigenvectorBasis.orthonormal.1 i, rfl⟩
  · have hmv := hA.mulVec_eigenvectorBasis i
    have heq : (WithLp.toLp 2 (fun v => ∑ u, (if G.Adj v u then (1 : ℝ) else 0) *
        (hA.eigenvectorBasis i) u) : EuclideanSpace ℝ V) =
        hA.eigenvalues i • hA.eigenvectorBasis i := by
      ext v
      have := congrFun hmv v
      simp only [Matrix.mulVec, dotProduct, A, SimpleGraph.adjMatrix_apply, Pi.smul_apply] at this
      simpa using this
    rw [heq, norm_smul, hA.eigenvectorBasis.orthonormal.1 i, mul_one, Real.norm_eq_abs]
    exact le_abs_self _

theorem maxDegree_mono {V : Type} [Fintype V] (G H : SimpleGraph V) (h : G ≤ H) :
    maxDegree G ≤ maxDegree H := by
  classical
  unfold maxDegree
  apply ciSup_le'
  intro v
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove v)
  exact Nat.card_mono (Set.toFinite _) (fun u hu => h hu)

end SignFreeOracle.Separation.SPECB

open SignFreeOracle.Separation QAlgorithms.Complexity QAdvFew.PoQOracle in
theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
      ∀ U : Set (Fin (2 ^ bits n)), U.ncard ≤ 2 ^ Nat.sqrt n →
        perron (noGraph n NB B U) ≤ 4 * Real.sqrt n := by
  obtain ⟨n₁, h₁⟩ := lemma_3_11
  obtain ⟨n₂, h₂⟩ := Diag.yes_maxDegree
  refine ⟨max n₁ n₂, fun n hn hadm NB B hB U hU => ?_⟩
  have hdeg := h₁ n (le_of_max_le_left hn) hadm NB B hB U hU
  have hmax : maxDegree (noGraph n NB B U) ≤ 2 * n - Nat.sqrt n :=
    le_trans (SPECB.maxDegree_mono _ _ (fun u v h => h.1))
      (h₂ n (le_of_max_le_right hn) hadm NB B hB)
  have hnorm := lemma_2_4 (noGraph n NB B U) 2 (2 * n - Nat.sqrt n) hdeg hmax
  have hp := SPECB.perron_le_adjNorm (noGraph n NB B U)
  have hc : ((2 * n - Nat.sqrt n : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - Nat.sqrt n ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have hs : Real.sqrt ((2 : ℕ) * ((2 * n - Nat.sqrt n : ℕ) : ℝ)) ≤ 2 * Real.sqrt n := by
    rw [show (2 : ℝ) * Real.sqrt n = Real.sqrt (4 * n) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  linarith
