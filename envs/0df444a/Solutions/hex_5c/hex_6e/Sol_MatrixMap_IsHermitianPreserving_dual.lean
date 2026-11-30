-- Prove2me | solution 1 for MatrixMap.IsHermitianPreserving.dual
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:54:28.451138+00:00
-- url     : https://prove2.me/submissions/4a03eaec-192a-4aa3-9272-2d3d444b3faf

import Aesop.Frontend.Basic
import Aesop.Frontend.Command
import Definitions.hex_91.hex_f1.Def_QuantumInfo_Channels_Bundled
import Definitions.hex_95.hex_1a.Def_QuantumInfo_Channels_Dual
import Definitions.hex_79.hex_05.Def_QuantumInfo_Channels_MatrixMap
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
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
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Hom.Basic
import Mathlib.Topology.TietzeExtension
import Theorems.hex_71.hex_4e.Thm_MatrixMap_Dual_trace_eq



/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Dennj Osele
-/

/-! # Duals of matrix map

Definitions and theorems about the dual of a matrix map. -/

open ComplexOrder

open scoped Kronecker

variable {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]

variable {R : Type*} [CommRing R]

variable {𝕜 : Type*} [RCLike 𝕜]

open MatrixMap

variable [DecidableEq dIn] [DecidableEq dOut] {M : MatrixMap dIn dOut 𝕜}

set_option backward.isDefEq.respectTransparency false in
theorem solution {M : MatrixMap dIn dOut ℂ} (h : M.IsHermitianPreserving) :
    M.dual.IsHermitianPreserving := by
  have map_conjTranspose (x : Matrix dIn dIn ℂ) :
      M (Matrix.conjTranspose x) = Matrix.conjTranspose (M x) := by
    have hxstar : (realPart x : Matrix dIn dIn ℂ) - Complex.I • (imaginaryPart x : Matrix dIn dIn ℂ) =
        Matrix.conjTranspose x := by
      rw [← Matrix.star_eq_conjTranspose]
      have hreal_star : (realPart (star x) : Matrix dIn dIn ℂ) = realPart x := by
        rw [realPart_apply_coe, realPart_apply_coe, star_star, add_comm]
      have himag_star : (imaginaryPart (star x) : Matrix dIn dIn ℂ) = -imaginaryPart x := by
        rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_star]
        module
      have h := realPart_add_I_smul_imaginaryPart (star x : Matrix dIn dIn ℂ)
      rw [hreal_star, himag_star, smul_neg] at h
      simpa [sub_eq_add_neg] using h
    calc
      M (Matrix.conjTranspose x) = M (realPart x - Complex.I • imaginaryPart x) := by
        rw [← hxstar]
      _ = M (realPart x) - Complex.I • M (imaginaryPart x) := by
        simp [sub_eq_add_neg, map_add, map_smul]
      _ = Matrix.conjTranspose (M (realPart x) + Complex.I • M (imaginaryPart x)) := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
        rw [show Matrix.conjTranspose (M (realPart x)) = M (realPart x) by
          simpa [Matrix.IsHermitian] using h (HermitianMat.H _)]
        rw [show Matrix.conjTranspose (M (imaginaryPart x)) = M (imaginaryPart x) by
          simpa [Matrix.IsHermitian] using h (HermitianMat.H _)]
        simp [sub_eq_add_neg]
      _ = Matrix.conjTranspose (M x) := by
        congr 1
        simpa [map_add, map_smul] using congrArg M (realPart_add_I_smul_imaginaryPart x)
  intro x hx
  simpa [Matrix.IsHermitian] using show Matrix.conjTranspose (M.dual x) = M.dual x by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro A
    have htrace2 := congrArg star (Dual.trace_eq M (Matrix.conjTranspose A) (Matrix.conjTranspose x))
    rw [← Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose] at htrace2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      map_conjTranspose, hx, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm x (M A),
      Matrix.trace_mul_comm (Matrix.conjTranspose (M.dual x)) A] at htrace2
    exact htrace2.symm.trans (Dual.trace_eq M A x)
