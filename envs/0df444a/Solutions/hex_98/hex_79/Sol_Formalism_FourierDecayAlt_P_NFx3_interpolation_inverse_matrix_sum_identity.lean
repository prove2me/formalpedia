-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.interpolation_inverse_matrix_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T15:51:26.118644+00:00
-- url     : https://prove2.me/submissions/9d8a5123-0f56-4968-b9f9-3abe8963ef47

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem solution {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : M →ₗ[ℂ] N) (he : Function.Injective e) (F : ℂ → Module.End ℂ M) (m : ℕ) (c : ℕ → M → N)
    (h : ∀ Y v, e (F Y v) = ∑ j ∈ Finset.range m, Y ^ j • c j v)
    (v : Fin m → ℂ) (W : Matrix (Fin m) (Fin m) ℂ) (hWV : W * Matrix.vandermonde v = 1) :
    ∃ C : ℕ → Module.End ℂ M, ∀ Y, F Y = ∑ j ∈ Finset.range m, Y ^ j • C j := by
--EXTRA--
  have key : ∀ (j : Fin m) (x : M), e (∑ i, W j i • F (v i) x) = c j x := by
    intro j x
    simp only [map_sum, map_smul, h]
    simp_rw [← Fin.sum_univ_eq_sum_range (fun l => (v _) ^ l • c l x), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hW' : ∀ l : Fin m, ∑ i, W j i * v i ^ (l : ℕ) = if j = l then 1 else 0 := by
      intro l
      have := congrFun (congrFun hWV j) l
      simpa [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] using this
    simp [hW']
  refine ⟨fun j => if hj : j < m then ∑ i, W ⟨j, hj⟩ i • F (v i) else 0, fun Y => ?_⟩
  refine LinearMap.ext fun x => he ?_
  rw [h Y x, LinearMap.sum_apply, map_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun l => Y ^ l • c l x),
    ← Fin.sum_univ_eq_sum_range (fun l => e ((Y ^ l • (if hj : l < m then ∑ i, W ⟨l, hj⟩ i • F (v i) else 0)) x))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos j.2, LinearMap.smul_apply, map_smul, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  rw [key]

