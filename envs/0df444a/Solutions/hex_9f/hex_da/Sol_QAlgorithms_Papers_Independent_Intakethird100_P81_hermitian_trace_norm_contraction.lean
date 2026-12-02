-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P81.hermitian_trace_norm_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:05:31.197148+00:00
-- url     : https://prove2.me/submissions/20b0459c-6f8e-4e81-8064-cdaf2f670531

import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit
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

open QAlgorithms Round2HKOT

theorem solution {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (rho : Matrix I I ℂ) (hrho : rho.IsHermitian) (F : Superop I J)
    (hF : IsChannel F) : traceNorm (F rho) ≤ traceNorm rho := by
  classical
  obtain ⟨m, E, hE, hFE⟩ := hF
  let eI := Fintype.equivFin I
  let eJ := Fintype.equivFin J
  let E' (k : Fin m) := Matrix.reindex eJ eI (E k)
  have hE' : ∑ k, (E' k)ᴴ * E' k = 1 := by
    calc
      _ = ∑ k, Matrix.reindexAlgEquiv ℂ ℂ eI ((E k)ᴴ * E k) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [E']
        rw [Matrix.conjTranspose_reindex]
        exact reindex_mul_rect eI eJ eI (E k)ᴴ (E k)
      _ = Matrix.reindexAlgEquiv ℂ ℂ eI (∑ k, (E k)ᴴ * E k) := by
        rw [map_sum]
      _ = 1 := by
        rw [show ∑ k, (E k)ᴴ * E k = 1 from hE, map_one]
  let N : WildeQIT.QChannel (Fin (Fintype.card I)) (Fin (Fintype.card J)) :=
    { ι := Fin m, K := E', complete := hE' }
  have hApply : N.apply (Matrix.reindex eI eI rho) = Matrix.reindex eJ eJ (F rho) := by
    rw [hFE rho]
    change (∑ k, E' k * Matrix.reindex eI eI rho * (E' k)ᴴ) =
      Matrix.reindexAlgEquiv ℂ ℂ eJ (∑ k, E k * rho * (E k)ᴴ)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [E']
    rw [Matrix.conjTranspose_reindex, reindex_mul_rect, reindex_mul_rect]
    rfl
  have h := ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.2.2.1 N
    (Matrix.reindex eI eI rho)
  rw [hApply, ← traceNorm_eq_wilde, ← traceNorm_eq_wilde,
    traceNorm_reindex, traceNorm_reindex] at h
  exact h
