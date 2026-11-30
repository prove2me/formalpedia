-- Prove2me | solution 1 for MState.multiset_spectrum_relabel_eq
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:53:30.953534+00:00
-- url     : https://prove2.me/submissions/f58df74f-29de-447a-a14b-561a265fe0a1

import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.hex_4d.hex_81.Def_QuantumInfo_ClassicalInfo_Distribution
import Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
import Definitions.hex_4c.hex_d4.Def_QuantumInfo_ForMathlib_HermitianMat_Basic
import Definitions.hex_bc.hex_78.Def_QuantumInfo_ForMathlib_HermitianMat_CFC
import Definitions.hex_49.hex_1e.Def_QuantumInfo_ForMathlib_HermitianMat_Inner
import Definitions.hex_d3.hex_b5.Def_QuantumInfo_ForMathlib_HermitianMat_LogExp
import Definitions.hex_b8.hex_26.Def_QuantumInfo_ForMathlib_HermitianMat_NonSingular
import Definitions.hex_4a.hex_b4.Def_QuantumInfo_ForMathlib_HermitianMat_Order
import Definitions.hex_5f.hex_17.Def_QuantumInfo_ForMathlib_HermitianMat_Proj
import Definitions.hex_e0.hex_8e.Def_QuantumInfo_ForMathlib_HermitianMat_Reindex
import Definitions.hex_ff.hex_5a.Def_QuantumInfo_ForMathlib_HermitianMat_Trace
import Definitions.hex_17.hex_24.Def_QuantumInfo_ForMathlib_IsMaximalSelfAdjoint
import Definitions.hex_84.hex_02.Def_QuantumInfo_ForMathlib_Matrix
import Definitions.hex_94.hex_56.Def_QuantumInfo_ForMathlib_Misc
import Definitions.hex_57.hex_4f.Def_QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
import Definitions.hex_d0.hex_2f.Def_QuantumInfo_States_Mixed_MState
import Definitions.hex_da.hex_58.Def_QuantumInfo_States_Pure_Braket
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.TietzeExtension

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa
-/

section

/-!
Finite dimensional quantum mixed states, ρ.

The same comments apply as in `Braket`:

These could be done with a Hilbert space of Fintype, which would look like
```lean4
(H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
```
or by choosing a particular `Basis` and asserting it is `Fintype`. But frankly it seems easier to
mostly focus on the basis-dependent notion of `Matrix`, which has the added benefit of an obvious
"classical" interpretation (as the basis elements, or diagonal elements of a mixed state). In that
sense, this quantum theory comes with the a particular classical theory always preferred.

Important definitions:
 * `instMixable`: the `Mixable` instance allowing convex combinations of `MState`s
 * `ofClassical`: Mixed states representing classical distributions
 * `purity`: The purity `Tr[ρ^2]` of a state
 * `spectrum`: The spectrum of the matrix
 * `uniform`: The maximally mixed state
 * `mix`: The total state corresponding to an ensemble
 * `average`: Averages a function over an ensemble, with appropriate weights
-/

@[expose] public section

noncomputable section

open BigOperators

open ComplexConjugate

open HermitianMat

open scoped Matrix ComplexOrder

variable {d d₁ d₂ d₃ : Type*}

variable [Fintype d] [Fintype d₁] [Fintype d₂] [Fintype d₃]

variable [DecidableEq d] [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]

variable (ψ φ : Ket d)

variable (ρ σ : MState d)

namespace MState

open scoped RealInnerProductSpace InnerProductSpace

@[simp]
private lemma relabel_m (ρ : MState d₁) (e : d₂ ≃ d₁) :
    (ρ.relabel e).m = ρ.m.submatrix e e := by
  rfl

end MState
end
end
end


/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa
-/

/-!
Finite dimensional quantum mixed states, ρ.

The same comments apply as in `Braket`:

These could be done with a Hilbert space of Fintype, which would look like
```lean4
(H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
```
or by choosing a particular `Basis` and asserting it is `Fintype`. But frankly it seems easier to
mostly focus on the basis-dependent notion of `Matrix`, which has the added benefit of an obvious
"classical" interpretation (as the basis elements, or diagonal elements of a mixed state). In that
sense, this quantum theory comes with the a particular classical theory always preferred.

Important definitions:
 * `instMixable`: the `Mixable` instance allowing convex combinations of `MState`s
 * `ofClassical`: Mixed states representing classical distributions
 * `purity`: The purity `Tr[ρ^2]` of a state
 * `spectrum`: The spectrum of the matrix
 * `uniform`: The maximally mixed state
 * `mix`: The total state corresponding to an ensemble
 * `average`: Averages a function over an ensemble, with appropriate weights
-/

open BigOperators

open ComplexConjugate

open HermitianMat

open scoped Matrix ComplexOrder

variable {d d₁ d₂ d₃ : Type*}

variable [Fintype d] [Fintype d₁] [Fintype d₂] [Fintype d₃]

variable [DecidableEq d] [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]

variable (ψ φ : Ket d)

variable (ρ σ : MState d)

open MState

open scoped RealInnerProductSpace InnerProductSpace

theorem solution {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ : MState d₁) (e : d₂ ≃ d₁) :
    Multiset.map (ρ.relabel e).spectrum Finset.univ.val = Multiset.map ρ.spectrum Finset.univ.val := by
  have h_charpoly : Matrix.charpoly (ρ.relabel e).m = Matrix.charpoly ρ.m := by
    exact Matrix.charpoly_reindex e.symm ρ.m
  have h_eigenvalues : Multiset.map (ρ.relabel e).M.H.eigenvalues Finset.univ.val = Multiset.map ρ.M.H.eigenvalues Finset.univ.val := by
    have h_eigenvalues : Polynomial.roots (Matrix.charpoly (ρ.relabel e).m) = Polynomial.roots (Matrix.charpoly ρ.m) := by
      rw [h_charpoly];
    have := ρ.M.H.roots_charpoly_eq_eigenvalues
    have := (ρ.relabel e).M.H.roots_charpoly_eq_eigenvalues
    simp_all only [relabel_m, mat_M, Complex.coe_algebraMap, Function.comp_apply, relabel_M,
      mat_reindex, Matrix.reindex_apply, Equiv.symm_symm]
    replace this := congr_arg ( fun m => m.map ( fun x => x.re ) ) this
    aesop;
  unfold MState.spectrum;
  ext
  rename_i a
  simp_all only [relabel_m, relabel_M, mat_reindex, mat_M, Matrix.reindex_apply, Equiv.symm_symm]
  obtain ⟨val, property⟩ := a
  obtain ⟨left, right⟩ := property
  convert congr_arg ( fun m => Multiset.count val m ) h_eigenvalues using 1;
  · rw [ Multiset.count_map, Multiset.count_map ];
    simp [ Subtype.ext_iff ];
    congr! 2;
  · rw [ Multiset.count_map, Multiset.count_map ];
    congr! 2;
    exact beq_eq_beq.mp rfl
