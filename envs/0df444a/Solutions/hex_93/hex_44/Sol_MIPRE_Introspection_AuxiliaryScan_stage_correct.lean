-- Prove2me | solution 1 for MIPRE.Introspection.AuxiliaryScan.stage_correct
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T04:48:35.734209+00:00
-- url     : https://prove2.me/submissions/9f0e8a3e-aff0-4004-b3b0-10fbad27d272

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/AuxiliaryScanStage.lean (solution of MIPRE.Introspection.AuxiliaryScan.stage_correct);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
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
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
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
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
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
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_5d.hex_bf.Def_MIPRE_Foundations_Halting_Arith_B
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
import Definitions.hex_98.hex_8a.Def_MIPRE_Foundations_Introspection_Clock
import Definitions.hex_01.hex_26.Def_MIPRE_Foundations_Introspection_ClockCost
import Definitions.hex_ff.hex_5a.Def_MIPRE_Foundations_Introspection_ClockSimulation
import Definitions.hex_d4.hex_d4.Def_MIPRE_Foundations_Introspection_SourceCompilerGuard
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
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
import Definitions.hex_79.hex_5e.Def_MIPRE_Foundations_Introspection_ClockedQueryProgram
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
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
import Definitions.hex_b6.hex_ca.Def_MIPRE_Foundations_Introspection_AuxiliarySourceQueries
import Definitions.hex_6e.hex_4b.Def_MIPRE_Foundations_Introspection_AuxiliaryScanStage
import Theorems.hex_d7.hex_a8.Thm_MIPRE_Cost_encode_injective
import Theorems.hex_53.hex_9e.Thm_MIPRE_LowDegree_BinaryLinear_basisSolveProg_encoding
import Theorems.hex_a9.hex_c4.Thm_MIPRE_LowDegree_BinaryLinear_coordinateRows_matrixBits
import Theorems.hex_d9.hex_9d.Thm_MIPRE_LowDegree_BinaryLinear_xorBits_vectorBits

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_injective : Function.Injective (ofBool : Bool → ZMod 2) := by
  intro a b h
  have := congrArg bit h
  simpa using this
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_xor (a b : Bool) :
    (ofBool (a ^^ b) : ZMod 2) = ofBool a + ofBool b := by
  cases a <;> cases b <;> decide
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_and (a b : Bool) :
    (ofBool (a && b) : ZMod 2) = ofBool a * ofBool b := by
  cases a <;> cases b <;> decide
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_fold_dotStep (l : List (Bool × Bool)) (b : Bool) :
    (ofBool (l.foldl dotStep b) : ZMod 2) =
      ofBool b + (l.map (fun p => (ofBool p.1 : ZMod 2) * ofBool p.2)).sum := by
  induction l generalizing b with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    simp only [dotStep, ofBool_xor, ofBool_and, List.map_cons, List.sum_cons]
    ring
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem ofBool_dotBits (a b : BitStr) :
    (ofBool (dotBits a b) : ZMod 2) =
      ((a.zip b).map (fun p => (ofBool p.1 : ZMod 2) * ofBool p.2)).sum := by
  rw [dotBits, ofBool_fold_dotStep]
  simp [ofBool]
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
theorem zip_vectorBits {n : ℕ} (v w : Fin n → ZMod 2) :
    (vectorBits v).zip (vectorBits w) = List.ofFn (fun i => (bit (v i), bit (w i))) := by
  apply List.ext_getElem
  · simp [vectorBits]
  · intro i hi hj
    simp [vectorBits]
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
/-- The raw parity circuit computes the exact binary dot product. -/
theorem dotBits_vectorBits {n : ℕ} (v w : Fin n → ZMod 2) :
    dotBits (vectorBits v) (vectorBits w) = bit (∑ i, v i * w i) := by
  apply ofBool_injective
  rw [ofBool_dotBits, zip_vectorBits, ofBool_bit]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, ofBool_bit]
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.LowDegree.BinaryLinear
section
open Cost Cost.PolyTimeFun
/-- Executable matrix application agrees with the usual binary matrix-vector product. -/
theorem applyBits_matrixBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    applyBits (matrixBits A) (vectorBits v) = vectorBits (A.mulVec v) := by
  simp only [applyBits, matrixBits, List.map_ofFn, vectorBits]
  apply congrArg List.ofFn
  funext i
  exact dotBits_vectorBits (A i) v
end
end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.Introspection.AuxiliaryProgram
noncomputable section
open Cost Cost.PolyTimeFun CL.Detyping.Program
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
open SourceCompiler (GuardInput inputQ inputR inputLeft inputRight leftParts rightParts readInput)
theorem toBits_injective {Q : ℕ} : Function.Injective (@CL.toBits Q) := by
  intro x y h
  simpa only [CL.ofBits_toBits] using congrArg (CL.ofBits Q) h
end
end MIPRE.Introspection.AuxiliaryProgram

namespace MIPRE.Introspection.AuxiliaryBits
noncomputable section
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear LowDegree.BinaryPolynomial
theorem mask_correct {n : ℕ} (S : Finset (Fin n)) (x : Fin n → CL.𝔽₂) :
    mask (CL.indicatorBits S, CL.toBits x) = CL.toBits (CL.proj S x) := by
  change ((CL.indicatorBits S).zip (CL.toBits x)).map
    (fun p => if p.1 then p.2 else false) = _
  apply List.ext_getElem
  · simp [CL.indicatorBits, CL.toBits]
  · intro i hi hj
    simp only [CL.indicatorBits, CL.toBits, List.getElem_map, List.getElem_zip,
      List.getElem_ofFn]
    by_cases h : (⟨i, by simpa [CL.toBits] using hj⟩ : Fin n) ∈ S
    · simp [CL.proj_apply, h]
    · simp [CL.proj_apply, h]
end
end MIPRE.Introspection.AuxiliaryBits

namespace MIPRE.Introspection.AuxiliaryBits
noncomputable section
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear LowDegree.BinaryPolynomial
theorem complement_correct {n : ℕ} (S : Finset (Fin n)) :
    complement (CL.indicatorBits S) = CL.indicatorBits Sᶜ := by
  change (CL.indicatorBits S).map (fun b => if b then false else true) = _
  simp only [CL.indicatorBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, Finset.mem_compl]
  by_cases h : i ∈ S <;> simp [h]
end
end MIPRE.Introspection.AuxiliaryBits

namespace MIPRE.Introspection.AuxiliaryBits
noncomputable section
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear LowDegree.BinaryPolynomial
theorem replace_correct {n : ℕ} (S : Finset (Fin n)) (x z : Fin n → CL.𝔽₂) :
    replace (CL.indicatorBits S, CL.toBits x, CL.toBits z) =
      CL.toBits (CL.proj Sᶜ x + CL.proj S z) := by
  change xorBits (mask (complement (CL.indicatorBits S), CL.toBits x))
    (mask (CL.indicatorBits S, CL.toBits z)) = _
  rw [complement_correct, mask_correct, mask_correct]
  exact xorBits_vectorBits _ _
end
end MIPRE.Introspection.AuxiliaryBits

namespace MIPRE.Introspection.AuxiliaryBits
noncomputable section
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear LowDegree.BinaryPolynomial
theorem matrixSolve_encoding {m n : ℕ} (A : Matrix (Fin m) (Fin n) CL.𝔽₂)
    (v : Fin m → CL.𝔽₂) :
    matrixSolveProg (unary n, matrixBits A, CL.toBits v) =
      CL.toBits (vectorValue n (matrixSolveProg (unary n, matrixBits A, CL.toBits v))) := by
  have he : matrixSolveProg (unary n, matrixBits A, CL.toBits v) =
      vectorBits (typedReduce (typedBasis (columnRows A)) (v, 0)).2 := by
    change basisSolveProg (unary n,
      coordinateRows (transposeBits (unary n).length (matrixBits A)), vectorBits v) = _
    rw [length_unary, coordinateRows_matrixBits, basisSolveProg_encoding]
  rw [he]
  change vectorBits _ = vectorBits (vectorValue n (vectorBits _))
  rw [vectorValue_vectorBits]
end
end MIPRE.Introspection.AuxiliaryBits

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Introspection.AuxiliaryScan
open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.BinaryLinear LowDegree.BinaryPolynomial
set_option backward.isDefEq.respectTransparency false in
theorem _root_.solution (f : PolyTimeFun AuxiliarySource.Context BitStr) (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context) {n : ℕ}
    (S : Finset (Fin n)) (L : (Fin n → CL.𝔽₂) →ₗ[CL.𝔽₂] (Fin n → CL.𝔽₂))
    (u y x : Fin n → CL.𝔽₂)
    (hu : AuxiliarySource.inputPrefix ctx = CL.toBits u)
    (hS : f ctx = CL.indicatorBits S)
    (hL : m ctx = matrixBits (LinearMap.toMatrix' L)) :
    stage f m (ctx, CL.toBits y, CL.toBits x) =
      let v := CL.proj S y
      let z := AuxiliaryPrefix.solveStage L v
      (decide (L z = v), CL.toBits (u + v), CL.toBits (CL.proj Sᶜ x + CL.proj S z)) := by
  have ht : target f (ctx, CL.toBits y, CL.toBits x) = CL.toBits (CL.proj S y) := by
    change AuxiliaryBits.mask (f ctx, CL.toBits y) = _
    rw [hS, AuxiliaryBits.mask_correct]
  have hz : MIPRE.Introspection.AuxiliaryScan.solution f m (ctx, CL.toBits y, CL.toBits x) =
      CL.toBits (AuxiliaryPrefix.solveStage L (CL.proj S y)) := by
    change matrixSolveProg (unary (CL.toBits y).length,
      m ctx, target f (ctx, CL.toBits y, CL.toBits x)) = _
    rw [CL.length_toBits, hL, ht, AuxiliaryBits.matrixSolve_encoding]
    rfl
  have hm : applyBits (matrixBits (LinearMap.toMatrix' L))
      (CL.toBits (AuxiliaryPrefix.solveStage L (CL.proj S y))) =
        CL.toBits (L (AuxiliaryPrefix.solveStage L (CL.proj S y))) := by
    change applyBits (matrixBits (LinearMap.toMatrix' L))
      (vectorBits (AuxiliaryPrefix.solveStage L (CL.proj S y))) =
      vectorBits (L (AuxiliaryPrefix.solveStage L (CL.proj S y)))
    rw [applyBits_matrixBits]
    congr 1
    exact congrArg (fun f => f (AuxiliaryPrefix.solveStage L (CL.proj S y)))
      (Matrix.toLin'_toMatrix' L)
  simp only [stage, pair_apply, AuxiliaryProgram.equal, ap₂_apply, comp_apply,
    encoded_apply, treeEq_apply]
  change (decide (encode (applyBits (m ctx)
    (MIPRE.Introspection.AuxiliaryScan.solution f m (ctx, CL.toBits y, CL.toBits x))) =
      encode (target f (ctx, CL.toBits y, CL.toBits x))),
    xorBits (AuxiliarySource.inputPrefix ctx) (target f (ctx, CL.toBits y, CL.toBits x)),
    AuxiliaryBits.replace (f ctx, CL.toBits x,
      MIPRE.Introspection.AuxiliaryScan.solution f m (ctx, CL.toBits y, CL.toBits x))) = _
  have hadd : xorBits (CL.toBits u) (CL.toBits (CL.proj S y)) =
      CL.toBits (u + CL.proj S y) := xorBits_vectorBits _ _
  rw [hL, hS, hu, hz, ht, hm, AuxiliaryBits.replace_correct, hadd]
  simp only [encode_injective.eq_iff, AuxiliaryProgram.toBits_injective.eq_iff]
end MIPRE.Introspection.AuxiliaryScan
