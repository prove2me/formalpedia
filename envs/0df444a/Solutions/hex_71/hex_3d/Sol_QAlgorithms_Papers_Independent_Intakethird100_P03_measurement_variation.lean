-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.measurement_variation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:09:44.681276+00:00
-- url     : https://prove2.me/submissions/326317f8-5d7b-43d3-98ae-64886cd0e7dd

import Definitions.hex_59.hex_a7.Def_QAlgorithms_Papers_Independent_Intakethird100_P03
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

set_option autoImplicit false

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open Matrix

namespace Round2HKOT

private def reindexStarAlgEquiv {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) :
    Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := by intro M; rfl
    map_smul' := by intros; rfl }

private theorem trace_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (M : Matrix I I ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

private theorem reindex_real_sqrt {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (M : Matrix I I ℂ) :
    Matrix.reindex e e (cfc Real.sqrt (Mᴴ * M)) =
      cfc Real.sqrt ((Matrix.reindex e e M)ᴴ * Matrix.reindex e e M) := by
  let f := reindexStarAlgEquiv e
  have heq : f (Mᴴ * M) = (Matrix.reindex e e M)ᴴ * Matrix.reindex e e M := by
    change Matrix.reindexAlgEquiv ℂ ℂ e (Mᴴ * M) = _
    rw [map_mul]
    rfl
  have hcont : Continuous f := by
    change Continuous (Matrix.reindex e e)
    exact continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))))
  have h := StarAlgHomClass.map_cfc (S := ℂ) f Real.sqrt (Mᴴ * M)
    Real.continuous_sqrt.continuousOn hcont
    (IsSelfAdjoint.star_mul_self M) (by
      rw [heq]
      exact IsSelfAdjoint.star_mul_self _)
  change Matrix.reindex e e (cfc Real.sqrt (Mᴴ * M)) = _ at h
  simpa only [heq] using h

private theorem sqrt_bridge {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) : CFC.sqrt (Mᴴ * M) = cfc Real.sqrt (Mᴴ * M) := by
  rw [CFC.sqrt_eq_real_sqrt (Mᴴ * M)
    (Matrix.posSemidef_conjTranspose_mul_self M).nonneg]
  exact cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)

private theorem traceNorm_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (M : Matrix I I ℂ) :
    QAlgorithms.traceNorm (Matrix.reindex e e M) = QAlgorithms.traceNorm M := by
  unfold QAlgorithms.traceNorm
  rw [← reindex_real_sqrt, trace_reindex]

private theorem traceNorm_eq_wilde {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) : QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  unfold QAlgorithms.traceNorm WildeQIT.traceNorm
  rw [sqrt_bridge]

private theorem reindex_mul_rect {I J K I' J' K' : Type*}
    [Fintype J] [Fintype J']
    (eI : I ≃ I') (eJ : J ≃ J') (eK : K ≃ K')
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    Matrix.reindex eI eJ A * Matrix.reindex eJ eK B =
      Matrix.reindex eI eK (A * B) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ eI eJ eK A B

end Round2HKOT

open QAlgorithms Round2HKOT QAlgorithms.Papers.Independent.Intakethird100.P03

private theorem trace_mul_le_traceNorm {I : Type*} [Fintype I] [DecidableEq I]
    (X A : Matrix I I ℂ) (hA : Aᴴ * A ≤ 1) :
    ‖(X * A).trace‖ ≤ QAlgorithms.traceNorm X := by
  let e := Fintype.equivFin I
  have hA' : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A ≤ 1 := by
    have hp := (Matrix.le_iff.mp hA).submatrix e.symm
    change (Matrix.reindexAlgEquiv ℂ ℂ e (1 - Aᴴ * A)).PosSemidef at hp
    rw [map_sub, map_one, map_mul] at hp
    exact hp
  have h := (BenyOreshkov.AQEC.traceNorm_dual (Matrix.reindex e e X)).2
    (Matrix.reindex e e A) hA'
  rw [reindex_mul_rect, trace_reindex, ← traceNorm_eq_wilde, traceNorm_reindex] at h
  exact h

private theorem measurement_bound {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℕ) (O : OrthogonalProjectorFamily I r) (rho gamma : Matrix I I ℂ) :
    (∑ v, |subspaceProbability rho (O.proj v) -
      subspaceProbability gamma (O.proj v)|) ≤ QAlgorithms.traceNorm (rho - gamma) := by
  classical
  let X := rho - gamma
  let S := ∑ v, O.proj v
  let signed (v : Fin r) := if 0 ≤ (X * O.proj v).trace.re then O.proj v else -O.proj v
  let W := ∑ v, signed v
  have hproj (v u : Fin r) : O.proj v * O.proj u = if v = u then O.proj v else 0 := by
    by_cases h : v = u
    · subst u
      simp only [ite_true, O.idempotent]
    · simp only [h, ite_false, O.orthogonal v u h]
  have hSherm : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro v _
    exact O.hermitian v
  have hSsquare : S * S = S := by
    simp only [S, Finset.sum_mul, Finset.mul_sum, hproj, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hSignedHerm (v : Fin r) : (signed v)ᴴ = signed v := by
    dsimp only [signed]
    split_ifs <;> simp only [Matrix.conjTranspose_neg, (O.hermitian v).eq]
  have hSignedMul (v u : Fin r) : signed v * signed u = if v = u then O.proj v else 0 := by
    by_cases h : v = u
    · subst u
      rw [if_pos rfl]
      dsimp only [signed]
      split_ifs <;> simp only [neg_mul_neg, O.idempotent]
    · rw [if_neg h]
      dsimp only [signed]
      split_ifs <;> simp only [neg_mul, mul_neg,
        O.orthogonal v u h, neg_zero]
  have hWsquare : Wᴴ * W = S := by
    simp only [W, Matrix.conjTranspose_sum, hSignedHerm, Finset.sum_mul, Finset.mul_sum,
      hSignedMul, Finset.sum_ite_eq', Finset.mem_univ, if_true, S]
  have hcomplement : (1 - S)ᴴ * (1 - S) = 1 - S := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSherm,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hSsquare]
    abel
  have hW : Wᴴ * W ≤ 1 := by
    change (1 - Wᴴ * W).PosSemidef
    rw [hWsquare, ← hcomplement]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have htrace : (X * W).trace.re = ∑ v, |(X * O.proj v).trace.re| := by
    simp only [W, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [signed]
    split_ifs with hv
    · exact (abs_of_nonneg hv).symm
    · rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
      exact (abs_of_neg (lt_of_not_ge hv)).symm
  calc
    _ = ∑ v, |(X * O.proj v).trace.re| := by
      simp only [X, subspaceProbability, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    _ = (X * W).trace.re := htrace.symm
    _ ≤ ‖(X * W).trace‖ := Complex.re_le_norm _
    _ ≤ QAlgorithms.traceNorm X := trace_mul_le_traceNorm X W hW

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℕ) (O : OrthogonalProjectorFamily I r) (rho gamma : Matrix I I ℂ)
    (hrho : IsDensityMatrix rho) (hgamma : IsDensityMatrix gamma) :
    (∑ v, |subspaceProbability rho (O.proj v) -
      subspaceProbability gamma (O.proj v)|) ≤ traceNorm (rho - gamma) := by
  exact measurement_bound r O rho gamma
