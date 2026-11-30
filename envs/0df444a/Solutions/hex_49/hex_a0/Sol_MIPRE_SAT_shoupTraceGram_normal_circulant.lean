-- Prove2me | solution 1 for MIPRE.SAT.shoupTraceGram_normal_circulant
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T06:01:10.929501+00:00
-- url     : https://prove2.me/submissions/4976ab89-719d-44a0-8e43-afe267ef8cf1

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/SAT/NormalGram.lean (solution of MIPRE.SAT.shoupTraceGram_normal_circulant);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_d7.hex_f7.Def_MIPRE_Foundations_SAT_Succinct
import Definitions.hex_f2.hex_0c.Def_MIPRE_Foundations_SAT_Decoupled
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_6e.hex_f4.Def_MIPRE_Foundations_SAT_Pcp
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_b7.hex_4a.Def_MIPRE_Foundations_LowDegree_BinaryConstants
import Definitions.hex_c8.hex_52.Def_MIPRE_Foundations_LowDegree_BinaryPower
import Definitions.hex_22.hex_19.Def_MIPRE_Foundations_LowDegree_BinaryTrace
import Definitions.hex_ad.hex_fc.Def_MIPRE_Foundations_LowDegree_BinaryQuotient
import Definitions.hex_c0.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryNormalize
import Definitions.hex_8f.hex_72.Def_MIPRE_Foundations_LowDegree_BinaryDivision
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_f0.hex_4f.Def_MIPRE_Foundations_LowDegree_BinaryLinear
import Definitions.hex_e9.hex_28.Def_MIPRE_Foundations_LowDegree_BinaryElimination
import Definitions.hex_da.hex_b5.Def_MIPRE_Foundations_LowDegree_BinaryBasisProg
import Definitions.hex_45.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryEchelon
import Definitions.hex_44.hex_c2.Def_MIPRE_Foundations_LowDegree_BinaryEchelon_B
import Definitions.hex_f3.hex_94.Def_MIPRE_Foundations_LowDegree_BinaryBasis
import Definitions.hex_eb.hex_d0.Def_MIPRE_Foundations_LowDegree_BinarySolve
import Definitions.hex_c6.hex_ba.Def_MIPRE_Foundations_LowDegree_BinarySolve_B
import Definitions.hex_87.hex_38.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve
import Definitions.hex_d3.hex_19.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve_B
import Definitions.hex_78.hex_12.Def_MIPRE_Foundations_LowDegree_BinaryMatrixInverse
import Definitions.hex_80.hex_ad.Def_MIPRE_Foundations_LowDegree_SelfDualize
import Definitions.hex_a6.hex_10.Def_MIPRE_Foundations_LowDegree_BinarySquareRoot
import Definitions.hex_15.hex_3f.Def_MIPRE_Foundations_LowDegree_BinaryCirculant
import Definitions.hex_6f.hex_d0.Def_MIPRE_Foundations_Cost_Iterates
import Definitions.hex_18.hex_da.Def_MIPRE_Foundations_LowDegree_BinaryCirculantProg
import Definitions.hex_9f.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryCirculantProg_B
import Definitions.hex_86.hex_a7.Def_MIPRE_Foundations_LowDegree_BinaryKernel
import Definitions.hex_45.hex_c6.Def_MIPRE_Foundations_LowDegree_BinaryGroupAlgebra
import Definitions.hex_7c.hex_db.Def_MIPRE_Foundations_LowDegree_BinaryGroupAlgebra_B
import Definitions.hex_03.hex_a4.Def_MIPRE_Foundations_LowDegree_FiniteReducedComponents
import Definitions.hex_fa.hex_aa.Def_MIPRE_Foundations_LowDegree_IdempotentSplit
import Definitions.hex_a8.hex_c7.Def_MIPRE_Foundations_LowDegree_BinaryComponents
import Definitions.hex_97.hex_1e.Def_MIPRE_Foundations_LowDegree_BinaryComponents_B
import Definitions.hex_0a.hex_ab.Def_MIPRE_Foundations_LowDegree_BinaryComponentsProg
import Definitions.hex_23.hex_15.Def_MIPRE_Foundations_LowDegree_BinaryComponentsProg_B
import Definitions.hex_9a.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryQuotientFrobenius
import Definitions.hex_c6.hex_58.Def_MIPRE_Foundations_LowDegree_BinaryQuotientComponents
import Definitions.hex_ff.hex_e9.Def_MIPRE_Foundations_LowDegree_BinaryQuotientFactors
import Definitions.hex_52.hex_09.Def_MIPRE_Foundations_LowDegree_BinaryGCD
import Definitions.hex_f6.hex_c0.Def_MIPRE_Foundations_LowDegree_BinaryFactorization
import Definitions.hex_97.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryCyclotomicSeed
import Definitions.hex_80.hex_fe.Def_MIPRE_Foundations_LowDegree_BinarySubstitution
import Definitions.hex_ca.hex_54.Def_MIPRE_Foundations_LowDegree_BinaryNonresidueLoop
import Definitions.hex_09.hex_ff.Def_MIPRE_Foundations_LowDegree_BinaryNonresidueCorrectness
import Definitions.hex_16.hex_7c.Def_MIPRE_Foundations_LowDegree_BinaryQuotientOrbit
import Definitions.hex_85.hex_4f.Def_MIPRE_Foundations_LowDegree_BinaryTraceBits
import Definitions.hex_2a.hex_69.Def_MIPRE_Foundations_LowDegree_BinaryOrbitPolynomial
import Definitions.hex_31.hex_51.Def_MIPRE_Foundations_LowDegree_BinaryOrbitDescent
import Definitions.hex_47.hex_03.Def_MIPRE_Foundations_LowDegree_BinaryQuotientPolynomial
import Definitions.hex_5e.hex_fd.Def_MIPRE_Foundations_LowDegree_BinaryQuotientTranslation
import Definitions.hex_2e.hex_4b.Def_MIPRE_Foundations_LowDegree_BinaryCoprimeDegree
import Definitions.hex_0c.hex_54.Def_MIPRE_Foundations_LowDegree_BinaryComposedSumPolynomial
import Definitions.hex_0b.hex_c7.Def_MIPRE_Foundations_LowDegree_BinaryComposedSumProg
import Definitions.hex_de.hex_72.Def_MIPRE_Foundations_LowDegree_BinaryOddPrimeProgram
import Definitions.hex_70.hex_8f.Def_MIPRE_Foundations_LowDegree_BinaryPrimePowerTrace
import Definitions.hex_a7.hex_62.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreier
import Definitions.hex_fc.hex_da.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierProg
import Definitions.hex_c2.hex_6b.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierTower
import Definitions.hex_e1.hex_f5.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierLoop
import Definitions.hex_be.hex_8b.Def_MIPRE_Foundations_LowDegree_UnaryDegreeArithmetic
import Definitions.hex_63.hex_94.Def_MIPRE_Foundations_LowDegree_UnaryPrimality
import Definitions.hex_74.hex_87.Def_MIPRE_Foundations_LowDegree_UnaryPrimePower
import Definitions.hex_29.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryDegreeFactors
import Definitions.hex_4b.hex_86.Def_MIPRE_Foundations_LowDegree_BinaryDegreeDecomposition
import Definitions.hex_59.hex_ec.Def_MIPRE_Foundations_LowDegree_BinaryPrimePowerDispatch
import Definitions.hex_2f.hex_ed.Def_MIPRE_Foundations_LowDegree_BinaryIrreducibleAssembly
import Definitions.hex_77.hex_71.Def_MIPRE_Foundations_LowDegree_BinaryIrreducibleConstructor
import Definitions.hex_76.hex_19.Def_MIPRE_Foundations_LowDegree_Shoup
import Definitions.hex_2c.hex_76.Def_MIPRE_Foundations_LowDegree_ShoupCoefficients
import Definitions.hex_2a.hex_90.Def_MIPRE_Foundations_SAT_QuotientField
import Definitions.hex_d6.hex_c0.Def_MIPRE_Foundations_SAT_FieldTrace
import Definitions.hex_72.hex_21.Def_MIPRE_Foundations_SAT_FieldTrace_B
import Definitions.hex_08.hex_8a.Def_MIPRE_Foundations_SAT_FieldCoordinates
import Definitions.hex_8a.hex_88.Def_MIPRE_Foundations_SAT_TraceGram
import Definitions.hex_c8.hex_aa.Def_MIPRE_Foundations_LowDegree_SelfDual
import Definitions.hex_09.hex_65.Def_MIPRE_Foundations_LowDegree_NormalBasis
import Definitions.hex_15.hex_96.Def_MIPRE_Foundations_SAT_NormalGram

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.LowDegree
section
open Finset
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] [Finite K]
  [FiniteDimensional F K] [IsGalois F K]
variable {F K}
attribute [local instance] IsCyclic.commGroup
omit [Fintype F] [Finite K] in
/-- The trace is invariant under the Galois action. -/
theorem trace_algEquiv (σ : K ≃ₐ[F] K) (x : K) :
    Algebra.trace F K (σ x) = Algebra.trace F K x := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [_root_.trace_eq_sum_automorphisms (K := F) (σ x),
    _root_.trace_eq_sum_automorphisms (K := F) x]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun ρ => rfl
end
end MIPRE.LowDegree

namespace MIPRE.LowDegree
section
open Finset
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] [Finite K]
  [FiniteDimensional F K] [IsGalois F K]
variable {F K}
attribute [local instance] IsCyclic.commGroup
omit [Fintype F] in
/-- The trace pairing of two members of one Frobenius orbit depends only on their ratio. -/
theorem trace_orbit (σ τ : K ≃ₐ[F] K) (x : K) :
    Algebra.trace F K (σ x * τ x) = Algebra.trace F K (x * (σ⁻¹ * τ) x) := by
  have h : σ (x * (σ⁻¹ * τ) x) = σ x * τ x := by
    rw [map_mul, ← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← h, trace_algEquiv]
end
end MIPRE.LowDegree

namespace MIPRE.SAT
noncomputable section
open Cost LowDegree LowDegree.BinaryLinear
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_3
/-- The finite cyclic action agrees with the Frobenius powers used in normality. -/
theorem shoupFrobeniusCycle_apply (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (i : Fin k) (a : (shoupBinField k hk).carrier) :
    shoupFrobeniusCycle k hk (Multiplicative.ofAdd i) a = a ^ (2 ^ i.val) := by
  change (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2)
    (shoupBinField k hk).carrier ^ i.val) a = _
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  simp
end
end MIPRE.SAT

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.SAT
open Cost LowDegree LowDegree.BinaryLinear
attribute [local instance] MIPRE.SAT.instFactPrimeOfNatNat_mIPRE_3
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) :
    shoupTraceGram k hk b = Matrix.circulant (fun i => shoupTraceGram k hk b i 0) := by
  obtain ⟨a, ha⟩ := hb
  have hb' (i : Fin k) : b i = shoupFrobeniusCycle k hk (Multiplicative.ofAdd i) a := by
    rw [ha, shoupFrobeniusCycle_apply]
    simp
  have hdiff (i j : Fin k) :
      (shoupFrobeniusCycle k hk (Multiplicative.ofAdd j))⁻¹ *
        shoupFrobeniusCycle k hk (Multiplicative.ofAdd i) =
      shoupFrobeniusCycle k hk (Multiplicative.ofAdd (i - j)) := by
    rw [← map_inv, ← map_mul]
    congr 1
    change Multiplicative.ofAdd (-j + i) = _
    rw [sub_eq_add_neg, add_comm]
  ext i j
  change Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (b i * b j) =
    Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (b (i - j) * b 0)
  rw [mul_comm (b i) (b j), hb', hb', trace_orbit, hdiff, hb', hb']
  simp only [show Multiplicative.ofAdd (0 : Fin k) = 1 from rfl, map_one,
    AlgEquiv.one_apply, mul_comm]
end MIPRE.SAT
