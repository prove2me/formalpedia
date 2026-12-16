-- Prove2me | solution 2 for GlobalTheory.ShFam.HodgeSeq.exact_of_decomp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:36:10.442591+00:00
-- url     : https://prove2.me/submissions/f01786d4-b5da-4f6b-8f15-b6cb5082f6d3

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_3b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsEigAtIffOfIsDerivAt0
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HodgeSeq
theorem _root_.solution {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Γ : Matrix (m ⊕ n) (m ⊕ n) ℂ) (C M : Matrix n (m ⊕ n) ℂ) (C' M' : Matrix m (m ⊕ n) ℂ) (hΓ : Γ.det ≠ 0)
    (h : Γ = Cᵀ * M + M'ᵀ * C') :
    C * ((Γᵀ)⁻¹ * C'ᵀ) = 0 ∧ (∃ R : Matrix m (m ⊕ n) ℂ, R * ((Γᵀ)⁻¹ * C'ᵀ) = 1) ∧
      ∃ S : Matrix (m ⊕ n) n ℂ, C * S = 1 := by
  classical
  set X := (Γᵀ)⁻¹ with hX
  have hdT : IsUnit Γᵀ.det := by rw [Matrix.det_transpose]; exact Ne.isUnit hΓ
  have hXr : Γᵀ * X = 1 := Matrix.mul_nonsing_inv _ hdT
  have hT : Γᵀ = Matrix.fromCols Mᵀ C'ᵀ * Matrix.fromRows C M' := by
    rw [Matrix.fromCols_mul_fromRows, h, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  set Qt := Matrix.fromCols Mᵀ C'ᵀ
  set Pt := Matrix.fromRows C M'
  have h1 : Qt * (Pt * X) = 1 := by rw [← Matrix.mul_assoc, ← hT]; exact hXr
  have hZ : Pt * X * Qt = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.sumComm m n)).1 h1
  have hB : Pt * X * Qt = Matrix.fromBlocks (C * X * Mᵀ) (C * X * C'ᵀ) (M' * X * Mᵀ) (M' * X * C'ᵀ) := by
    simp only [Pt, Qt, Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromRows_fromCols_eq_fromBlocks]
    ext (i | i) (j | j) <;> rfl
  rw [hB, ← Matrix.fromBlocks_one] at hZ
  obtain ⟨z1, z2, z3, z4⟩ := Matrix.fromBlocks_inj.1 hZ
  refine ⟨by rw [← Matrix.mul_assoc]; exact z2, ⟨M', by rw [← Matrix.mul_assoc]; exact z4⟩, ⟨X * Mᵀ, by rw [← Matrix.mul_assoc]; exact z1⟩⟩
