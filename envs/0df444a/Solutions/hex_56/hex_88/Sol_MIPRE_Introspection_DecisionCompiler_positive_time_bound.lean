-- Prove2me | solution 1 for MIPRE.Introspection.DecisionCompiler.positive_time_bound
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T07:26:29.253537+00:00
-- url     : https://prove2.me/submissions/5c9889f8-5236-47c1-b47f-be0c07bd377d

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/Introspection/DecisionCompilerTime.lean (solution of MIPRE.Introspection.DecisionCompiler.positive_time_bound);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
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
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_eb.hex_bf.Def_MIPRE_Foundations_RegisterReindex_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_4f.hex_e0.Def_MIPRE_Foundations_CL_Downsize
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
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
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_f1.hex_61.Def_MIPRE_Foundations_Introspection_SeedSelectorProg
import Definitions.hex_8a.hex_88.Def_MIPRE_Foundations_SAT_TraceGram
import Definitions.hex_c8.hex_aa.Def_MIPRE_Foundations_LowDegree_SelfDual
import Definitions.hex_09.hex_65.Def_MIPRE_Foundations_LowDegree_NormalBasis
import Definitions.hex_15.hex_96.Def_MIPRE_Foundations_SAT_NormalGram
import Definitions.hex_1f.hex_12.Def_MIPRE_Foundations_SAT_FrobeniusAction
import Definitions.hex_97.hex_f0.Def_MIPRE_Foundations_SAT_NormalElement
import Definitions.hex_33.hex_b4.Def_MIPRE_Foundations_SAT_FrobeniusMatrix
import Definitions.hex_84.hex_78.Def_MIPRE_Foundations_SAT_FrobeniusActionProg
import Definitions.hex_1b.hex_5d.Def_MIPRE_Foundations_LowDegree_BinaryFold
import Definitions.hex_ba.hex_09.Def_MIPRE_Foundations_SAT_NormalElementProg
import Definitions.hex_15.hex_d2.Def_MIPRE_Foundations_SAT_NormalElementProg_B
import Definitions.hex_d8.hex_d2.Def_MIPRE_Foundations_LowDegree_BinaryInverse
import Definitions.hex_0a.hex_9e.Def_MIPRE_Foundations_Introspection_LineRepresentativeProg
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_fe.hex_4b.Def_MIPRE_Foundations_Introspection_SeededLineProg
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_fc.hex_c9.Def_MIPRE_Foundations_SAT_BasisTransport
import Definitions.hex_39.hex_61.Def_MIPRE_Foundations_SAT_EffectiveSelfDual
import Definitions.hex_c6.hex_40.Def_MIPRE_Foundations_SAT_EffectiveNormalBasis
import Definitions.hex_96.hex_e9.Def_MIPRE_Foundations_Introspection_BasisProg
import Definitions.hex_64.hex_8f.Def_MIPRE_Foundations_Introspection_BinaryBlockProg
import Definitions.hex_d7.hex_83.Def_MIPRE_Foundations_Introspection_BinaryBlockProg_B
import Definitions.hex_f4.hex_a8.Def_MIPRE_Background_LIDT_Adapter_Geometry
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall
import Definitions.hex_23.hex_73.Def_MIPRE_Foundations_CL_DetypingProgRoute
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_f5.hex_96.Def_MIPRE_Foundations_Cost_FiniteEncoding
import Definitions.hex_bf.hex_9e.Def_MIPRE_Foundations_Introspection_FieldPolynomialProg
import Definitions.hex_9c.hex_e3.Def_MIPRE_Foundations_Introspection_FieldLineCheckProg
import Definitions.hex_a8.hex_5f.Def_MIPRE_Foundations_Introspection_PauliStageProg
import Definitions.hex_07.hex_7a.Def_MIPRE_Foundations_Introspection_PauliStageProg_B
import Definitions.hex_80.hex_09.Def_MIPRE_Foundations_Introspection_FieldQuestionProg
import Definitions.hex_4c.hex_88.Def_MIPRE_Foundations_Cost_SizeProgram
import Definitions.hex_a5.hex_a2.Def_MIPRE_Foundations_SAT_PcpFormat
import Definitions.hex_5d.hex_aa.Def_MIPRE_Foundations_Cost_FiniteChoice
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_5d.hex_bf.Def_MIPRE_Foundations_Halting_Arith_B
import Definitions.hex_4f.hex_d9.Def_MIPRE_Foundations_Repeat_Prims
import Definitions.hex_e0.hex_49.Def_MIPRE_Foundations_CL_Repeat
import Definitions.hex_7f.hex_2c.Def_MIPRE_Foundations_Repeat_Bits
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_fb.hex_40.Def_MIPRE_Foundations_CL_DetypingProgCost
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_b9.hex_e1.Def_MIPRE_Foundations_CL_DetypingDeciderProg
import Definitions.hex_6b.hex_a9.Def_MIPRE_Foundations_CL_DetypingClock
import Definitions.hex_2c.hex_01.Def_MIPRE_Foundations_Pipeline_Introspection
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_aa.hex_28.Def_MIPRE_Foundations_Introspection_ClockArithmetic
import Definitions.hex_28.hex_a4.Def_MIPRE_Foundations_Introspection_ParserBits
import Definitions.hex_dd.hex_7b.Def_MIPRE_Foundations_Introspection_ParserAnswers
import Definitions.hex_30.hex_bf.Def_MIPRE_Foundations_Introspection_DynamicParserSlice
import Definitions.hex_73.hex_f7.Def_MIPRE_Foundations_Introspection_DynamicParser
import Definitions.hex_e7.hex_9c.Def_MIPRE_Foundations_Introspection_SourceCompilerParams
import Definitions.hex_8f.hex_ad.Def_MIPRE_Foundations_Introspection_PauliSamplerParams
import Definitions.hex_98.hex_8a.Def_MIPRE_Foundations_Introspection_Clock
import Definitions.hex_01.hex_26.Def_MIPRE_Foundations_Introspection_ClockCost
import Definitions.hex_ff.hex_5a.Def_MIPRE_Foundations_Introspection_ClockSimulation
import Definitions.hex_ff.hex_bc.Def_MIPRE_Foundations_Introspection_ClockCompiler
import Definitions.hex_67.hex_12.Def_MIPRE_Foundations_Introspection_ClockSimulationCost
import Definitions.hex_c4.hex_64.Def_MIPRE_Foundations_Introspection_SourceCompilerParamsCost
import Definitions.hex_b6.hex_ae.Def_MIPRE_Foundations_Introspection_PauliSamplerParamsCost
import Definitions.hex_d4.hex_d4.Def_MIPRE_Foundations_Introspection_SourceCompilerGuard
import Definitions.hex_ee.hex_65.Def_MIPRE_Foundations_Introspection_ParserGuard
import Definitions.hex_b4.hex_28.Def_MIPRE_Foundations_Introspection_SourceCompiler
import Definitions.hex_30.hex_54.Def_MIPRE_Foundations_Introspection_SourceCompilerCost
import Definitions.hex_d0.hex_85.Def_MIPRE_Foundations_Introspection_DecisionPreparation
import Definitions.hex_a4.hex_94.Def_MIPRE_Foundations_Introspection_DecisionPreparationCost
import Definitions.hex_ff.hex_0c.Def_MIPRE_Background_Introspection_DecisionCompilerCutoff
import Definitions.hex_31.hex_23.Def_MIPRE_LCS_Basic
import Definitions.hex_3c.hex_05.Def_MIPRE_LCS_Common
import Definitions.hex_bb.hex_08.Def_MIPRE_LCS_Measurement
import Definitions.hex_72.hex_95.Def_MIPRE_LCS_Observable
import Definitions.hex_79.hex_ba.Def_MIPRE_LCS_Strategy_ObservableToProjector
import Definitions.hex_0a.hex_36.Def_MIPRE_LCS_NonlocalGame
import Definitions.hex_f4.hex_df.Def_MIPRE_LCS_Pauli
import Definitions.hex_63.hex_d1.Def_MIPRE_LCS_MagicSquare_Strategy
import Definitions.hex_07.hex_e6.Def_MIPRE_LCS_MagicSquare_Game
import Definitions.hex_56.hex_5a.Def_MIPRE_Background_QLD_Game
import Definitions.hex_18.hex_bc.Def_MIPRE_Background_QLD_CLPresentation
import Definitions.hex_00.hex_6c.Def_MIPRE_Background_QLD_CLBinary
import Definitions.hex_2d.hex_22.Def_MIPRE_Background_QLD_CLExplicitSeed
import Definitions.hex_e3.hex_2e.Def_MIPRE_Background_QLD_PauliStagePrograms
import Definitions.hex_fe.hex_32.Def_MIPRE_Background_QLD_TypeEncoding
import Definitions.hex_80.hex_da.Def_MIPRE_Foundations_Introspection_FieldAnswerParserProg
import Definitions.hex_94.hex_f0.Def_MIPRE_Background_QLD_PauliAnswerPrograms
import Definitions.hex_9d.hex_10.Def_MIPRE_Foundations_Introspection_FieldIndicatorProg
import Definitions.hex_76.hex_05.Def_MIPRE_Foundations_Introspection_FieldTableProg
import Definitions.hex_93.hex_31.Def_MIPRE_Background_QLD_PauliAnswerCoding
import Definitions.hex_05.hex_c3.Def_MIPRE_Background_QLD_PauliBranchPrograms
import Definitions.hex_e0.hex_0a.Def_MIPRE_Foundations_Introspection_FieldGammaProg
import Definitions.hex_e8.hex_58.Def_MIPRE_Background_QLD_PauliArithmeticPrograms
import Definitions.hex_5c.hex_be.Def_MIPRE_Background_QLD_PauliBooleanPrograms
import Definitions.hex_5c.hex_f6.Def_MIPRE_Background_QLD_BinaryBlocks
import Definitions.hex_52.hex_75.Def_MIPRE_Foundations_Introspection_PauliRowsProg
import Definitions.hex_60.hex_e0.Def_MIPRE_Background_QLD_PauliBinaryPrograms
import Definitions.hex_67.hex_b1.Def_MIPRE_Background_QLD_PauliBooleanCorrect
import Definitions.hex_40.hex_58.Def_MIPRE_Background_QLD_PauliBooleanSymmetry
import Definitions.hex_c1.hex_03.Def_MIPRE_Background_QLD_PauliBooleanDispatch
import Definitions.hex_eb.hex_17.Def_MIPRE_Background_QLD_PauliAnswerRoundtrip
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_09.hex_f7.Def_MIPRE_Foundations_WeylBinary
import Definitions.hex_09.hex_ef.Def_MIPRE_Background_QLD_PauliFullAnswerPrograms
import Definitions.hex_25.hex_33.Def_MIPRE_Background_QLD_PauliFullAnswerCorrect
import Definitions.hex_98.hex_33.Def_MIPRE_Background_QLD_PauliBinaryInterface
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_07.hex_59.Def_MIPRE_Foundations_Introspection_SamplingPrefix
import Definitions.hex_3b.hex_f7.Def_MIPRE_Foundations_Introspection_TwirlDistance
import Definitions.hex_c3.hex_dc.Def_MIPRE_Foundations_Introspection_LinearMeasurement
import Definitions.hex_a9.hex_84.Def_MIPRE_Foundations_Introspection_CommutatorParseval
import Definitions.hex_8c.hex_83.Def_MIPRE_Foundations_Introspection_BlockTwirl
import Definitions.hex_96.hex_68.Def_MIPRE_Foundations_Introspection_BlockPOVM
import Definitions.hex_c9.hex_dd.Def_MIPRE_Foundations_Introspection_EPR
import Definitions.hex_d3.hex_09.Def_MIPRE_Foundations_Introspection_BlockRetention
import Definitions.hex_fc.hex_53.Def_MIPRE_Foundations_Introspection_PauliMixing
import Definitions.hex_df.hex_2a.Def_MIPRE_Foundations_Introspection_RegisterTransport
import Definitions.hex_9e.hex_b8.Def_MIPRE_Foundations_Introspection_RegisterEPR
import Definitions.hex_d7.hex_eb.Def_MIPRE_Foundations_Introspection_RegisterMixing
import Definitions.hex_b1.hex_fc.Def_MIPRE_Foundations_Introspection_RegisterCoordinates
import Definitions.hex_a1.hex_30.Def_MIPRE_Foundations_Introspection_AuxiliaryChecks
import Definitions.hex_c1.hex_77.Def_MIPRE_Foundations_Introspection_TypedPredicate
import Definitions.hex_88.hex_10.Def_MIPRE_Foundations_Introspection_AuxiliaryReadProgram
import Definitions.hex_6c.hex_74.Def_MIPRE_Background_Introspection_DecisionKernelInput
import Definitions.hex_79.hex_5e.Def_MIPRE_Foundations_Introspection_ClockedQueryProgram
import Definitions.hex_10.hex_e5.Def_MIPRE_Foundations_Introspection_AuxiliarySamplingProgram
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Definitions.hex_ec.hex_9a.Def_MIPRE_Foundations_Introspection_SourcePadding
import Definitions.hex_78.hex_f8.Def_MIPRE_Foundations_Introspection_AuxiliaryRegisterBits
import Definitions.hex_b9.hex_64.Def_MIPRE_Foundations_Introspection_AuxiliarySamplingCorrect
import Definitions.hex_c9.hex_5f.Def_MIPRE_Foundations_Introspection_ClockedSourceChecks
import Definitions.hex_72.hex_08.Def_MIPRE_Foundations_Introspection_ConditionalNormalizer
import Definitions.hex_9f.hex_0a.Def_MIPRE_Foundations_Introspection_HonestFirstHide
import Definitions.hex_49.hex_61.Def_MIPRE_Foundations_Introspection_HonestAdaptive
import Definitions.hex_1e.hex_9b.Def_MIPRE_Foundations_Introspection_HonestRead
import Definitions.hex_92.hex_c7.Def_MIPRE_Foundations_Introspection_HonestXCoordinates
import Definitions.hex_34.hex_d5.Def_MIPRE_Foundations_Introspection_HonestHidingStep
import Definitions.hex_9c.hex_6e.Def_MIPRE_Foundations_Introspection_HonestHiding
import Definitions.hex_56.hex_31.Def_MIPRE_Foundations_Introspection_HonestLabelSupport
import Definitions.hex_1b.hex_eb.Def_MIPRE_Foundations_Introspection_TypedPresentation
import Definitions.hex_d1.hex_59.Def_MIPRE_Foundations_Introspection_TypedEstimates
import Definitions.hex_3d.hex_9f.Def_MIPRE_Foundations_Introspection_HidingRigidity
import Definitions.hex_30.hex_7a.Def_MIPRE_Foundations_Introspection_HonestHidingChecks
import Definitions.hex_c0.hex_ee.Def_MIPRE_Foundations_Introspection_HonestHidingAcceptance
import Definitions.hex_89.hex_84.Def_MIPRE_Foundations_Introspection_HidingMaps
import Definitions.hex_3e.hex_f1.Def_MIPRE_Foundations_Introspection_ConditionalNormalizerIdeal
import Definitions.hex_e7.hex_72.Def_MIPRE_Foundations_Introspection_AdaptivePrefixFactor
import Definitions.hex_f0.hex_9e.Def_MIPRE_Foundations_Introspection_TypedPrefixChain
import Definitions.hex_d4.hex_77.Def_MIPRE_Foundations_Introspection_ReadChainMaps
import Definitions.hex_fc.hex_5c.Def_MIPRE_Foundations_Introspection_AdaptiveResidual
import Definitions.hex_dd.hex_e8.Def_MIPRE_Foundations_Introspection_AuxiliaryPrefixSolve
import Definitions.hex_0a.hex_af.Def_MIPRE_Foundations_Introspection_AuxiliaryMaskProgram
import Definitions.hex_0e.hex_81.Def_MIPRE_Foundations_Introspection_AuxiliaryCanonicalProgram
import Definitions.hex_1c.hex_a5.Def_MIPRE_Foundations_Introspection_AuxiliaryDualProgram
import Definitions.hex_9a.hex_a1.Def_MIPRE_Foundations_Introspection_AuxiliaryDualKernel
import Definitions.hex_21.hex_ec.Def_MIPRE_Foundations_Introspection_AuxiliaryQuotientProgram
import Definitions.hex_5a.hex_6f.Def_MIPRE_Foundations_Introspection_AuxiliaryDualDecode
import Definitions.hex_f7.hex_94.Def_MIPRE_Foundations_Introspection_AuxiliaryQuotientChecks
import Definitions.hex_ac.hex_4b.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingCoreProgram
import Definitions.hex_b6.hex_ca.Def_MIPRE_Foundations_Introspection_AuxiliarySourceQueries
import Definitions.hex_6e.hex_4b.Def_MIPRE_Foundations_Introspection_AuxiliaryScanStage
import Definitions.hex_b0.hex_b5.Def_MIPRE_Foundations_Introspection_AuxiliaryScanProgram
import Definitions.hex_8d.hex_99.Def_MIPRE_Foundations_Introspection_AuxiliaryScanCorrect
import Definitions.hex_1c.hex_32.Def_MIPRE_Foundations_Introspection_AuxiliaryRegisterProgram
import Definitions.hex_3a.hex_61.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingNextProgram
import Definitions.hex_07.hex_bc.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingBoundaryProgram
import Definitions.hex_b4.hex_06.Def_MIPRE_Foundations_Introspection_SourcePaddingQueries
import Definitions.hex_38.hex_4c.Def_MIPRE_Foundations_Introspection_SourcePaddingQueryProg
import Definitions.hex_5b.hex_b9.Def_MIPRE_Foundations_Introspection_AuxiliaryDecisionProgram
import Definitions.hex_ba.hex_78.Def_MIPRE_Foundations_Introspection_SourcePaddingQueryCorrect
import Definitions.hex_71.hex_51.Def_MIPRE_Foundations_Introspection_PrefixGuard
import Definitions.hex_3c.hex_77.Def_MIPRE_Foundations_Introspection_AuxiliaryPrefixGuardProgram
import Definitions.hex_34.hex_ac.Def_MIPRE_Foundations_Introspection_GuardedAuxiliaryProgram
import Definitions.hex_fd.hex_54.Def_MIPRE_Background_Introspection_DecisionKernel
import Definitions.hex_d7.hex_9e.Def_MIPRE_Background_Introspection_DecisionCompilerRoute
import Definitions.hex_81.hex_8e.Def_MIPRE_Background_Introspection_DecisionCompilerZero
import Definitions.hex_55.hex_4b.Def_MIPRE_Foundations_Introspection_SourceDescriptionCompiler
import Definitions.hex_b7.hex_29.Def_MIPRE_Background_Introspection_DecisionCompiler
import Theorems.hex_51.hex_a5.Thm_MIPRE_CL_Detyping_Program_readNat_encode
import Theorems.hex_3a.hex_7b.Thm_MIPRE_Cost_Prog_routeOneCall_closed
import Theorems.hex_73.hex_93.Thm_MIPRE_Cost_hardcode_time
import Theorems.hex_67.hex_67.Thm_MIPRE_Introspection_ClockArithmetic_uniformProg_closed
import Theorems.hex_cd.hex_9c.Thm_MIPRE_Introspection_DecisionCompiler_zeroWrap_runs_pos
import Theorems.hex_fd.hex_3d.Thm_MIPRE_Introspection_DecisionPreparation_compiler_closed
import Theorems.hex_95.hex_01.Thm_MIPRE_Introspection_DecisionPreparation_prog_runs_poly
import Theorems.hex_41.hex_56.Thm_MIPRE_Introspection_PauliSamplerParameters_prog_closed
import Theorems.hex_ab.hex_e4.Thm_MIPRE_Introspection_polynomial_ansBound

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Cost.Prog
section
open PolyTimeFun
theorem callWithContext_closed {p : Prog} (hp : p.WellScoped 1)
    (post : PolyTimeFun (Data × Data) Data) : (callWithContext p post).WellScoped 1 := by
  refine ⟨fstProg_wellScoped, hp.mono (by omega) _, ?_⟩
  exact ⟨⟨callVar_wellScoped (by decide) sndProg_wellScoped, by simp [WellScoped]⟩,
    post.closed.mono (by omega) _⟩
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Polynomial
open Data
theorem mulProg_wellScoped : mulProg.WellScoped 1 := by
  simp [mulProg, WellScoped, mulBody, addProg, lenBody]
end
end MIPRE.Cost.Prog

namespace MIPRE.Introspection.ClockArithmetic
noncomputable section
open Cost Cost.Prog Polynomial
theorem bothUnary_closed : bothUnary.WellScoped 1 := by
  refine ⟨by omega, trivial, ?_⟩
  exact ⟨callVar_wellScoped (by omega) toUnaryProg_wellScoped,
    callVar_wellScoped (by omega) toUnaryProg_wellScoped, by simp [WellScoped]⟩
end
end MIPRE.Introspection.ClockArithmetic

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial
theorem powerUnaryProg_closed : powerUnaryProg.WellScoped 1 :=
  ⟨expBitsProg_wellScoped, toUnaryProg_wellScoped.mono (by omega) _⟩
end
end MIPRE.Introspection.SourceCompiler

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial
theorem boundsProg_closed (c : ℕ) : (boundsProg c).WellScoped 1 :=
  ⟨ClockArithmetic.bothUnary_closed, mulProg_wellScoped.mono (by omega) _,
    (parameterSeed c).closed.mono (by omega) _,
    (callWithContext_closed powerUnaryProg_closed parameterPost).mono (by omega) _,
    (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩
end
end MIPRE.Introspection.SourceCompiler

namespace MIPRE.Introspection.ClockArithmetic
noncomputable section
open Cost Polynomial
theorem esize_le_value {n M : ℕ} (h : n ≤ M) : esize n ≤ 4 * M + 1 := by
  have hs : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  exact (esize_nat_le n).trans (by omega)
end
end MIPRE.Introspection.ClockArithmetic

namespace MIPRE.Introspection.ClockArithmetic
noncomputable section
open Cost Polynomial
theorem clock_arguments_le {k lam n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    lam ≤ ansBound k lam n ∧ n ≤ ansBound k lam n ∧
      lam * n + 1 ≤ ansBound k lam n ∧ (lam * n + 1) ^ k ≤ ansBound k lam n := by
  have hm : lam * n + 1 ≤ (lam * n + 1) ^ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ lam * n + 1) hk
  have hq : (lam * n + 1) ^ k ≤ ansBound k lam n := Nat.lt_two_pow_self.le
  have hlam : lam ≤ lam * n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left lam hn
  have hnn : n ≤ lam * n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hl
  exact ⟨(by omega : lam ≤ lam * n + 1).trans (hm.trans hq),
    (by omega : n ≤ lam * n + 1).trans (hm.trans hq), hm.trans hq, hq⟩
end
end MIPRE.Introspection.ClockArithmetic

namespace MIPRE.Introspection.ClockSimulation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping CL.Detyping.Program
theorem reindexProg_closed : reindexProg.WellScoped 1 :=
  ⟨indexReader.closed, toUnaryProg_wellScoped.mono (by omega) _,
    expBitsProg_wellScoped.mono (by omega) _, by simp [WellScoped],
    callVar_wellScoped (by omega) treeTail.closed⟩
end
end MIPRE.Introspection.ClockSimulation

namespace MIPRE.Introspection.DecisionPreparation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler
theorem encode_kernelInput (c : ℕ) (M : Metadata) (x : Data) :
    encode (kernelInput c M x) = encode (resources c (.cons (encode M) x)) := by
  rcases M with ⟨⟨S,D⟩,lam⟩
  simp [kernelInput, resources, inputRaw, inputMetadata, inputLambda, encode_prod, readNat_encode]
end
end MIPRE.Introspection.DecisionPreparation

namespace MIPRE.Introspection.DecisionPreparation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler
theorem appendStage_closed (arg : PolyTimeFun Data Data) {p : Prog} (hp : p.WellScoped 1) :
    (appendStage arg p).WellScoped 1 := routeOneCall_closed _ hp _
end
end MIPRE.Introspection.DecisionPreparation

namespace MIPRE.Introspection.DecisionPreparation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler
theorem sequence_closed {p q : Prog} (hp : p.WellScoped 1) (hq : q.WellScoped 1) :
    (sequence p q).WellScoped 1 := ⟨hp, hq.mono (by omega) _⟩
end
end MIPRE.Introspection.DecisionPreparation

namespace MIPRE.Introspection.DecisionPreparation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler
theorem sequence_runs {p q : Prog} (hq : q.WellScoped 1) {x y z : Data} {s t : ℕ}
    (hp : p.Runs x y s) (hr : q.Runs y z t) : (sequence p q).Runs x z (s+t+1) :=
  Eval.let_ hp (Eval.append_of_wellScoped hr hq _)
end
end MIPRE.Introspection.DecisionPreparation

namespace MIPRE.Introspection.DecisionPreparation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler
theorem prog_closed (c : ℕ) : (prog c).WellScoped 1 :=
  sequence_closed (appendStage_closed _ (ClockArithmetic.uniformProg_closed 5))
    (sequence_closed (appendStage_closed _ ClockSimulation.reindexProg_closed)
      (sequence_closed (appendStage_closed _ (PauliSamplerParameters.prog_closed c))
        (sequence_closed (appendStage_closed _ (boundsProg_closed c)) finish.closed)))
end
end MIPRE.Introspection.DecisionPreparation

namespace MIPRE.Introspection.DecisionPreparation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler
theorem kernelProg_closed (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) :
    (kernelProg c kernel).WellScoped 1 := sequence_closed (prog_closed c) kernel.closed
end
end MIPRE.Introspection.DecisionPreparation

namespace MIPRE.Introspection.DecisionPreparation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler Polynomial
theorem kernelProg_runs_poly {c v : ℕ} (hc : 1 ≤ c)
    (kernel : PolyTimeFun KernelInput Bool) (M : Metadata) (x : Data)
    (hl : 1 ≤ M.2) (hn : 1 ≤ ClockSimulation.indexReader x)
    (hz : esize M + x.size + 1 ≤ v)
    (hB : ansBound 5 M.2 (ClockSimulation.indexReader x) ≤ v) :
    ∃ time ≤ (kernelPoly c kernel).eval v,
      (kernelProg c kernel).Runs (.cons (encode M) x)
        (encode (kernel (kernelInput c M x))) time := by
  have hmeta : inputLambda (.cons (encode M) x) = M.2 := by
    rcases M with ⟨⟨S,D⟩,lam⟩
    exact inputLambda_canonical S D lam x
  obtain ⟨s, hs, hr⟩ := prog_runs_poly hc (.cons (encode M) x)
    (by simpa only [hmeta] using hl) hn hz
      (by simpa only [hmeta, inputIndex_canonical] using hB)
  rw [← encode_kernelInput] at hr
  obtain ⟨t, ht, htRun⟩ := kernel.computes (kernelInput c M x)
  have hsize : esize (kernelInput c M x) ≤ (preparationPoly c).eval v := hr.size_le.trans hs
  have he := polynomial_eval_mono kernel.timeBound hsize
  refine ⟨_, ?_, sequence_runs kernel.closed hr htRun⟩
  simp only [kernelPoly, eval_add, eval_comp, eval_one]
  omega
end
end MIPRE.Introspection.DecisionPreparation

namespace MIPRE.Introspection.DecisionPreparation
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler Polynomial
/-- The actual binary compiler has only additive metadata-specialization
overhead beyond the prepared, fixed polynomial-time kernel. -/
theorem compiler_runs_poly {c v : ℕ} (hc : 1 ≤ c)
    (kernel : PolyTimeFun KernelInput Bool) (M : Metadata) (x : Data)
    (hl : 1 ≤ M.2) (hn : 1 ≤ ClockSimulation.indexReader x)
    (hz : esize M + x.size + 1 ≤ v)
    (hB : ansBound 5 M.2 (ClockSimulation.indexReader x) ≤ v) :
    ∃ time ≤ (compiledPoly c kernel).eval v,
      (compiler c kernel M).Runs x (encode (kernel (kernelInput c M x))) time := by
  obtain ⟨t, ht, hr⟩ := kernelProg_runs_poly hc kernel M x hl hn hz hB
  refine ⟨_, ?_, hardcode_time (kernelProg_closed c kernel) hr⟩
  change t + (encode M).size + x.size + 3 ≤ _
  simp only [compiledPoly, eval_add, eval_X, eval_ofNat]
  change (encode M).size + x.size + 1 ≤ v at hz
  omega
end
end MIPRE.Introspection.DecisionPreparation

namespace MIPRE.Introspection.SourceDescriptionCompiler
noncomputable section
open Cost Cost.PolyTimeFun Polynomial
theorem clampProgram_size (p : Prog) (lam : ℕ) : esize (clampProgram (p, lam)) ≤ lam + 5 := by
  rw [clampProgram_apply]
  split_ifs with h
  · omega
  · change 5 ≤ lam + 5
    omega
end
end MIPRE.Introspection.SourceDescriptionCompiler

namespace MIPRE.Introspection.SourceDescriptionCompiler
noncomputable section
open Cost Cost.PolyTimeFun Polynomial
/-- The entire clamped compiler input has size linear in `λ+1`, even at zero. -/
theorem clamp_size (S D : Prog) (lam : ℕ) : esize (clamp ((S, D), lam)) ≤ 13 * (lam + 1) := by
  have hS := clampProgram_size S lam
  have hD := clampProgram_size D lam
  have hn : Nat.size lam ≤ lam := Nat.size_le.mpr Nat.lt_two_pow_self
  have hl := esize_nat_le lam
  rw [clamp_apply, esize_prod, esize_prod]
  omega
end
end MIPRE.Introspection.SourceDescriptionCompiler

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Introspection.DecisionCompiler
open Cost Polynomial
theorem _root_.solution {c : ℕ} (hc : 1 ≤ c) (U : ClockedUniversalMachine) :
    ∃ C, ∀ S D lam n, 1 ≤ lam → 1 ≤ n →
      (decider c U S D lam).TimeBoundAt n (ansBound C lam n) C := by
  obtain ⟨d,hd⟩ := (PolyBounded.eval
    (DecisionPreparation.compiledPoly c (untypedKernel U)) PolyBounded.id).exists_le_pow
  obtain ⟨C,hC⟩ := polynomial_ansBound (6*(32*X)^(d+1)) 5
  refine ⟨max C (d+1),fun S D lam n hl hn payload => ?_⟩
  let M := SourceDescriptionCompiler.clamp ((S,D),lam)
  let B := ansBound 5 lam n
  let v := (32*B)*(payload.size+1)
  have hi : ClockSimulation.indexReader (.cons (encode n) payload) = n :=
    CL.Detyping.Program.readNat_encode n
  have hB : 2 ≤ B := by
    change 2^1 ≤ 2^((lam*n+1)^5)
    exact Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by omega))
  have hlB : lam ≤ B := (ClockArithmetic.clock_arguments_le (by decide : 1 ≤ 5) hl hn).1
  have hnB : n ≤ B := (ClockArithmetic.clock_arguments_le (by decide : 1 ≤ 5) hl hn).2.1
  have hM := SourceDescriptionCompiler.clamp_size S D lam
  have hmB : esize M ≤ 26*B := by dsimp only [M]; omega
  have hnSize := ClockArithmetic.esize_le_value hnB
  have hv : 2 ≤ v := by dsimp [v]; nlinarith
  have hz : esize M + (Data.cons (encode n) payload).size + 1 ≤ v := by
    change esize M + (esize n + payload.size + 1) + 1 ≤ v
    dsimp [v]
    nlinarith
  have hb : ansBound 5 M.2 (ClockSimulation.indexReader (.cons (encode n) payload)) ≤ v := by
    rw [hi]
    change B ≤ v
    dsimp [v]
    nlinarith
  obtain ⟨t,ht,hr⟩ := DecisionPreparation.compiler_runs_poly hc (untypedKernel U) M
    (.cons (encode n) payload) hl (by simpa only [hi] using hn) hz hb
  have hrun := zeroWrap_runs_pos
    (DecisionPreparation.compiler_closed c (untypedKernel U) M) hn payload _ t hr
  have hs : (Data.cons (encode n) payload).size + 4 ≤ 5*v := by omega
  have htd : t ≤ v^d := ht.trans (hd v hv)
  have hd1 : v^d ≤ v^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hv1 : v ≤ v^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ v) (by omega : 1 ≤ d+1)
  have htime : t + (Data.cons (encode n) payload).size + 4 ≤
      6*(32*B)^(d+1)*(payload.size+1)^(d+1) := by
    have ht' : t + (Data.cons (encode n) payload).size + 4 ≤ 6*v^(d+1) := by omega
    simpa only [v,mul_pow,mul_assoc] using ht'
  have hcoef : 6*(32*B)^(d+1) ≤ ansBound C lam n := by
    simpa only [eval_mul, eval_ofNat, eval_pow, eval_X] using hC lam n hl hn
  have hmono : ansBound C lam n ≤ ansBound (max C (d+1)) lam n := by
    unfold ansBound
    exact Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by omega) (le_max_left C (d+1)))
  have hbnd := htime.trans (Nat.mul_le_mul (hcoef.trans hmono)
    (Nat.pow_le_pow_right (by omega) (le_max_right C (d+1))))
  refine ⟨encode (untypedKernel U (DecisionPreparation.kernelInput c M
    (.cons (encode n) payload))),t + (Data.cons (encode n) payload).size + 4,hbnd,?_⟩
  change (compute c U ((S,D),lam)).Runs _ _ _
  rw [compute_apply, if_neg (by omega : lam ≠ 0)]
  exact hrun
end MIPRE.Introspection.DecisionCompiler
