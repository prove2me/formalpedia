-- Prove2me | solution 1 for Fermion.Dirac.gammaMatrix_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:51:07.753139+00:00
-- url     : https://prove2.me/submissions/61583dcb-58b3-403d-b999-d53944b865d9

import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_eb.hex_5f.Def_Physlib_Relativity_Fermions_Dirac_Basic
import Definitions.hex_e2.hex_ca.Def_Physlib_Relativity_Fermions_Dirac_GammaMatrices
import Definitions.hex_8a.hex_17.Def_Physlib_Relativity_Fermions_Weyl_DualRightHanded
import Definitions.hex_8a.hex_1b.Def_Physlib_Relativity_Fermions_Weyl_LeftHanded
import Definitions.hex_2d.hex_58.Def_Physlib_Relativity_LorentzGroup_Basic
import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Definitions.hex_10.hex_92.Def_Physlib_Relativity_PauliMatrices_SelfAdjoint
import Definitions.hex_1b.hex_08.Def_Physlib_Relativity_Tensors_Basic
import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_cc.hex_8a.Def_Physlib_Relativity_Tensors_ComponentIdx_Contraction
import Definitions.hex_56.hex_ae.Def_Physlib_Relativity_Tensors_ComponentIdx_Product
import Definitions.hex_f1.hex_82.Def_Physlib_Relativity_Tensors_ComponentIdx_Single
import Definitions.hex_b4.hex_c7.Def_Physlib_Relativity_Tensors_Constructors
import Definitions.hex_9c.hex_21.Def_Physlib_Relativity_Tensors_Contraction_Basic
import Definitions.hex_2f.hex_e6.Def_Physlib_Relativity_Tensors_Contraction_Basis
import Definitions.hex_26.hex_42.Def_Physlib_Relativity_Tensors_Contraction_Pure
import Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
import Definitions.hex_a0.hex_70.Def_Physlib_Relativity_Tensors_MetricTensor
import Definitions.hex_47.hex_88.Def_Physlib_Relativity_Tensors_Product
import Definitions.hex_d6.hex_96.Def_Physlib_Relativity_Tensors_RealTensor_Basic
import Definitions.hex_73.hex_3b.Def_Physlib_Relativity_Tensors_RealTensor_Matrix_Pre
import Definitions.hex_51.hex_4e.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Basic
import Definitions.hex_18.hex_8d.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Pre
import Definitions.hex_a8.hex_79.Def_Physlib_Relativity_Tensors_RealTensor_Units_Pre
import Definitions.hex_24.hex_d4.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Basic
import Definitions.hex_80.hex_ff.Def_Physlib_Relativity_Tensors_RealTensor_Vector_MinkowskiProduct
import Definitions.hex_0d.hex_83.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Basic
import Definitions.hex_9f.hex_89.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Contraction
import Definitions.hex_80.hex_2d.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Modules
import Definitions.hex_f2.hex_8e.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Tensorial
import Definitions.hex_6d.hex_d7.Def_Physlib_Relativity_Tensors_Reindexing
import Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
import Definitions.hex_ea.hex_66.Def_Physlib_Relativity_Tensors_TensorSpecies_DualBasis
import Definitions.hex_b5.hex_2f.Def_Physlib_Relativity_Tensors_Tensorial
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.Cases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/

section

/-!

# Lorentz Vectors

In this module we define Lorentz vectors as real Lorentz tensors with a single up index.
We create an API around Lorentz vectors to make working with them as easy as possible.

-/

@[expose] public section

open Module

open Matrix

open MatrixGroups

open Complex

open TensorProduct

noncomputable section

namespace Lorentz

namespace Vector

open InnerProductSpace

/-!

## Basis

-/

@[simp]
private lemma basis_apply {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) :
    basis μ ν = if μ = ν then 1 else 0 := by
  simp [basis]
  rw [Pi.basisFun_apply, Pi.single_apply]
  congr 1
  exact Lean.Grind.eq_congr' rfl rfl

end Vector

end Lorentz
end
end
end

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/

section

/-!

# Minkowski product on Lorentz vectors

In this module we define and create an API around the Minkowski product on Lorentz vectors.

-/

@[expose] public section

open Module

open Matrix

open MatrixGroups

noncomputable section

namespace Lorentz

open realLorentzTensor

namespace Vector

open TensorSpecies

open Tensor

/-!

# The minkowskiProduct

-/

private lemma minkowskiProduct_apply {d : ℕ} (p q : Vector d) :
    ⟪p, q⟫ₘ = minkowskiProductMap p q := rfl

private lemma minkowskiProduct_symm {d : ℕ} (p q : Vector d) :
    ⟪p, q⟫ₘ = ⟪q, p⟫ₘ := by
  rw [minkowskiProduct_apply, minkowskiProductMap_symm]
  rfl

private lemma minkowskiProduct_toCoord {d : ℕ} (p q : Vector d) :
    ⟪p, q⟫ₘ = p (Sum.inl 0) * q (Sum.inl 0) - ∑ i, p (Sum.inr i) * q (Sum.inr i) := by
  rw [minkowskiProduct_apply, minkowskiProductMap_toCoord]

private lemma minkowskiProduct_toCoord_minkowskiMatrix {d : ℕ} (p q : Vector d) :
    ⟪p, q⟫ₘ = ∑ μ, minkowskiMatrix μ μ * p μ * q μ := by
  rw [minkowskiProduct_toCoord]
  simp only [Fin.isValue, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, minkowskiMatrix.inl_0_inl_0, one_mul, minkowskiMatrix.inr_i_inr_i,
    neg_mul, Finset.sum_neg_distrib]
  rfl

@[simp]
private lemma minkowskiProduct_basis_left {d : ℕ} (μ : Fin 1 ⊕ Fin d) (p : Vector d) :
    ⟪basis μ, p⟫ₘ = minkowskiMatrix μ μ * p μ := by
  rw [minkowskiProduct_toCoord_minkowskiMatrix]
  simp

@[simp]
private lemma minkowskiProduct_basis_right {d : ℕ} (μ : Fin 1 ⊕ Fin d) (p : Vector d) :
    ⟪p, basis μ⟫ₘ = minkowskiMatrix μ μ * p μ := by
  rw [minkowskiProduct_symm, minkowskiProduct_basis_left]

end Vector

end Lorentz
end
end
end

/-
Copyright (c) 2026 Zhuoran Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuoran Li
-/

section

/-!
# Gamma endomorphisms of Dirac fermions

The basis `chiralBasis` orders the coordinates as
`(left 0, left 1, dualRight 0, dualRight 1)`. The Weyl bases are the standard
coordinate bases: the first component has an undotted upper spinor index and the
second a dotted lower spinor index.

`gammaMatrix` is Clifford multiplication by a real Lorentz vector, valued in
complex linear endomorphisms of `Dirac`. Physlib's `Lorentz.Vector` has upper
Lorentz indices and uses the Pauli basis `(1, -σ¹, -σ², -σ³)` for its Hermitian
matrix representation. Thus `gammaMatrix v` has upper-right block
`v⁰ 1 - vⁱ σⁱ` and lower-left block `v⁰ 1 + vⁱ σⁱ` in the chiral basis.

The upper-index components `gamma μ` are derived by raising the index of
`gammaMatrix (Lorentz.Vector.basis μ)`. In particular,
`gammaMatrix v = v⁰ gamma 0 - vⁱ gamma i`, with signature `(+,-,-,-)`.
These coordinates differ from the Dirac representation in
`Physlib.Relativity.CliffordAlgebra`.

The Clifford relations hold at the endomorphism level. The chirality operator
`gamma5` has matrix `diag(-1, -1, 1, 1)`, and defines the complementary projectors
`leftChiralProjector` and `rightChiralProjector`.
-/

@[expose] public section

namespace Fermion.Dirac

noncomputable section

open Complex Matrix

open scoped Lorentz.Vector

/-! ## A. Clifford multiplication by Lorentz vectors -/

/-- The chiral matrix of Clifford multiplication has blocks `[0, v_μ σ^μ; v^μ σ^μ, 0]`. -/
@[simp]
private lemma gammaMatrix_toMatrix (v : Lorentz.Vector) :
    LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix v) =
      (fromBlocks 0 (∑ μ, (minkowskiMatrix μ μ * v μ) • PauliMatrix.pauliMatrix μ)
        (∑ μ, v μ • PauliMatrix.pauliMatrix μ) 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm :=
  (LinearMap.toMatrix chiralBasis chiralBasis).apply_symm_apply _

/-- The chiral matrices of Clifford multiplication on the Lorentz basis vectors. -/
private lemma gammaMatrix_basis_toMatrix (μ : Fin 1 ⊕ Fin 3) :
    LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix (Lorentz.Vector.basis μ)) =
      match μ with
      | Sum.inl 0 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
      | Sum.inr 0 => !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
      | Sum.inr 1 => !![0, 0, 0, I; 0, 0, -I, 0; 0, -I, 0, 0; I, 0, 0, 0]
      | Sum.inr 2 => !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0] := by
  rw [gammaMatrix_toMatrix]
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    norm_num [Lorentz.Vector.basis_apply, PauliMatrix.pauliMatrix, finSumFinEquiv,
      Matrix.fromBlocks, Fin.castAdd, Fin.castLE, Fin.natAdd, Fin.addNat,
      Matrix.cons_val_two, Matrix.cons_val_three]

/-- The Clifford anticommutator on pairs of Lorentz basis vectors. -/
private lemma gammaMatrix_basis_anticomm (μ ν : Fin 1 ⊕ Fin 3) :
    gammaMatrix (Lorentz.Vector.basis μ) * gammaMatrix (Lorentz.Vector.basis ν) +
      gammaMatrix (Lorentz.Vector.basis ν) * gammaMatrix (Lorentz.Vector.basis μ) =
      (2 * ⟪Lorentz.Vector.basis μ, Lorentz.Vector.basis ν⟫ₘ) •
        (1 : Module.End ℂ Dirac) := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [← Complex.coe_smul]
  simp only [map_add, LinearMap.toMatrix_mul, map_smul,
    LinearMap.toMatrix_one, gammaMatrix_basis_toMatrix]
  fin_cases μ <;> fin_cases ν <;> simp <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.one_apply]

end

end Fermion.Dirac
end
end


/-
Copyright (c) 2026 Zhuoran Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuoran Li
-/

/-!
# Gamma endomorphisms of Dirac fermions

The basis `chiralBasis` orders the coordinates as
`(left 0, left 1, dualRight 0, dualRight 1)`. The Weyl bases are the standard
coordinate bases: the first component has an undotted upper spinor index and the
second a dotted lower spinor index.

`gammaMatrix` is Clifford multiplication by a real Lorentz vector, valued in
complex linear endomorphisms of `Dirac`. Physlib's `Lorentz.Vector` has upper
Lorentz indices and uses the Pauli basis `(1, -σ¹, -σ², -σ³)` for its Hermitian
matrix representation. Thus `gammaMatrix v` has upper-right block
`v⁰ 1 - vⁱ σⁱ` and lower-left block `v⁰ 1 + vⁱ σⁱ` in the chiral basis.

The upper-index components `gamma μ` are derived by raising the index of
`gammaMatrix (Lorentz.Vector.basis μ)`. In particular,
`gammaMatrix v = v⁰ gamma 0 - vⁱ gamma i`, with signature `(+,-,-,-)`.
These coordinates differ from the Dirac representation in
`Physlib.Relativity.CliffordAlgebra`.

The Clifford relations hold at the endomorphism level. The chirality operator
`gamma5` has matrix `diag(-1, -1, 1, 1)`, and defines the complementary projectors
`leftChiralProjector` and `rightChiralProjector`.
-/

open Fermion

open Fermion.Dirac

open Complex Matrix

open scoped Lorentz.Vector

/-! ## A. Clifford multiplication by Lorentz vectors -/

theorem solution (v w : Lorentz.Vector) :
    gammaMatrix v * gammaMatrix w + gammaMatrix w * gammaMatrix v =
      (2 * ⟪v, w⟫ₘ) • (1 : Module.End ℂ Dirac) := by
  let B := (LinearMap.mul ℝ (Module.End ℂ Dirac)).compl₁₂ gammaMatrix gammaMatrix
  let G : Lorentz.Vector →ₗ[ℝ] Lorentz.Vector →ₗ[ℝ] Module.End ℂ Dirac :=
    LinearMap.mk₂ ℝ (fun v w => (2 * ⟪v, w⟫ₘ) • (1 : Module.End ℂ Dirac))
      (by intros; simp [mul_add, add_smul])
      (by intros; simp [mul_smul, mul_left_comm])
      (by intros; simp [mul_add, add_smul])
      (by intros; simp [mul_smul, mul_left_comm])
  have h : B + B.flip = G := by
    apply Lorentz.Vector.basis.ext
    intro μ
    apply Lorentz.Vector.basis.ext
    intro ν
    exact gammaMatrix_basis_anticomm μ ν
  exact LinearMap.congr_fun₂ h v w
