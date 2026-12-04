-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:03:20.784681+00:00
-- url     : https://prove2.me/submissions/2f68a077-e584-414c-b0ac-4898fa74cc05

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024
import Theorems.hex_00.hex_f3.Thm_OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_compileWith_q684
import Theorems.hex_f2.hex_27.Thm_OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_primrec_dimensions_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact space certificates for root constructors and branches

The cap is measured on the encoded per-register stacks, including parked data.
Inspecting and popping a constructor preserves that cap. Only the pending
return from the single-instruction pop requires an additional return address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

namespace BoundedFits

theorem pass {env : Env} {r : Deck} {cap depth : ℕ} (hc : DeckCap cap r) :
    BoundedFits env .pass r r 1 cap depth := ⟨1, le_rfl, .pass hc⟩

end BoundedFits

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixError
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounding a common-denominator complex accumulator

A fixed dyadic row can first be accumulated exactly on Gaussian integers. Dropping the
common denominator bits truncates each signed component toward zero, so only one rounding
error per output record occurs, independently of the number of summands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication

/-- Decoding the rounded accumulator differs by at most two grid units. -/
theorem round_error (p d w : ℕ) (z : Grid.Cell)
    (h : ‖Grid.toC z / (2 : ℂ)^d‖ < (2 : ℝ)^w) :
    ‖Grid.meaning p w (Grid.wrapMap w (Grid.divA d z)) -
      Grid.toC z / (2 : ℂ)^d / (2 : ℂ)^p‖ ≤ (2 : ℝ) / 2^p := by
  rw [Grid.meaning, Grid.recovers _ (divA_fits d w z h), ← sub_div, norm_div, norm_pow,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  exact div_le_div_of_nonneg_right (Grid.embedded d z) (by positivity)

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixValue
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-denominator evaluation of a dyadic mixing row

The row constants determine one binary denominator. Multiplication by their signed
integer numerators and exact addition precede a single fixed-point division.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication KernelPass Matrix
open scoped BigOperators

variable {i o A h : ℕ}

theorem frac_le_denom (r : Fin i → Coefficient) (j : Fin i) : (r j).2 ≤ denom r :=
  Finset.le_sup (f := fun j => (r j).2) (Finset.mem_univ j)

theorem numerator_eq (D : ℕ) (a : Coefficient) (ha : a.2 ≤ D) :
    (numerator D a : ℚ) = value a * 2 ^ D := by
  unfold numerator value
  push_cast
  conv_rhs => rw [show D = a.2 + (D - a.2) by omega, pow_add]
  field_simp

/-- Both components of the one-shift evaluation agree with the ideal row sum. -/
theorem toC_accum_div (r : Fin i → Coefficient) (x : Fin i → Grid.Cell) :
    Grid.toC (accum r x) / (2 : ℂ) ^ denom r =
      ∑ j, ((value (r j) : ℚ) : ℂ) * Grid.toC (x j) := by
  have num (j : Fin i) : (numerator (denom r) (r j) : ℂ) =
      (value (r j) : ℂ) * (2 : ℂ)^denom r := by
    exact_mod_cast numerator_eq _ _ (frac_le_denom r j)
  simp only [accum, map_sum, zsmul_eq_mul, map_mul, map_intCast, num, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j hj
  field_simp

/-- Numerical meaning with input records already on the common fractional grid. -/
theorem accum_meaning (r : Fin i → Coefficient) (p k : ℕ) (x : Fin i → Dusk.Grain k) :
    Grid.toC (accum r (Grid.aspect ∘ x)) / (2:ℂ)^denom r / (2:ℂ)^p =
      ∑ j, (value (r j) : ℂ) * Grid.meaning p k (x j) := by
  rw [toC_accum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Grid.meaning, mul_div_assoc]

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleRecord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One selected dyadic multiplication on a marked complex record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleRecord
open IntegerMultiplication Code KernelPass KernelPassMix

private theorem row_meaning {w : ℕ} (c : Coefficient) (x : Dusk.Grain w) :
    Grid.toC (accum (row c) (fun _ => Grid.aspect x)) / (2:ℂ) ^ denom (row c)
      = (value c : ℂ) * Grid.toC (Grid.aspect x) := by
  simpa [row] using toC_accum_div (row c) (fun _ => Grid.aspect x)

theorem fits_of_norm {w : ℕ} (c : Coefficient) (x : Dusk.Grain w)
    (h : ‖(value c : ℂ) * Grid.toC (Grid.aspect x)‖ < (2:ℝ)^w) : fits c x :=
  divA_fits _ _ _ (by rwa [row_meaning])

/-- A selected real dyadic acts on both signed complex coordinates, with the
roundoff of one truncation on each. -/
theorem error {w : ℕ} (p : ℕ) (c : Coefficient) (x : Dusk.Grain w)
    (h : ‖(value c : ℂ) * Grid.toC (Grid.aspect x)‖ < (2:ℝ)^w) :
    ‖Grid.meaning p w (rounded c x) - (value c : ℂ) * Grid.meaning p w x‖ ≤ 2/(2:ℝ)^p := by
  have g := round_error p (denom (row c)) w (accum (row c) (fun _ => Grid.aspect x))
    (by rwa [row_meaning])
  rwa [row_meaning, mul_div_assoc] at g

end KernelScaleRecord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the normalized scale pass to one physical row bank

Leading spectator positions repeat the whole table, and trailing positions
repeat each table entry. The records for different spectator positions are
independent. At each address a finite tag selects a fixed dyadic operation on
one complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleBank
open IntegerMultiplication Code KernelPass
open KernelScaleStream (singleColumns tag )
open KernelScaleSpectator (expand)

variable {a q : ℕ} {I F : Type} (L : Layout a I F)

theorem count_eq (i : I) : (L.rows i).length = L.prefixCount i *
    (2^(width L i) * L.suffixCount i) := by
  simpa [width, KernelSelector.addressColumns] using congrArg List.length (L.address_order i)

end KernelScaleBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean error in a streamed phase diagonal

The input is the represented vector at the beginning of the layer. Coefficient
errors scale with its Euclidean norm, whereas scalar rounding errors accrue in
quadrature over the array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Uniform per-record errors in a complex array accumulate in quadrature. -/
theorem euclidean_norm_le_of_coordinates (z : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u) :
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * u := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : ι, u ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

/-- Coordinatewise relative errors carry no dimension-dependent factor in ℓ². -/
theorem euclidean_norm_le_mul_of_coordinates (z x : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u * ‖x i‖) :
    ‖z‖ ≤ u * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- Apply a diagonal to represented inputs, including a uniform absolute error
in its streamed coefficients and a uniform rounding error on every output. -/
theorem phaseLayer_error_le (c c' : ι → ℂ) (x y : EuclideanSpace ℂ ι)
    {u M : ℝ} (hu : 0 ≤ u) (hx : ‖x‖ ≤ M)
    (hc : ∀ i, ‖c' i - c i‖ ≤ u) (hy : ∀ i, ‖y i - c' i * x i‖ ≤ u) :
    ‖y - WithLp.toLp 2 (fun i => c i * x i)‖ ≤
      u * (M + Real.sqrt (Fintype.card ι)) := by
  let ideal : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => c i * x i)
  let approx : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => c' i * x i)
  have hround : ‖y - approx‖ ≤ Real.sqrt (Fintype.card ι) * u :=
    euclidean_norm_le_of_coordinates _ hu hy
  have hcoef : ‖approx - ideal‖ ≤ u * ‖x‖ := by
    apply euclidean_norm_le_mul_of_coordinates _ _ hu
    intro i
    change ‖c' i * x i - c i * x i‖ ≤ u * ‖x i‖
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
  calc
    ‖y - ideal‖ ≤ ‖y - approx‖ + ‖approx - ideal‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Real.sqrt (Fintype.card ι) * u + u * M :=
      add_le_add hround (hcoef.trans (mul_le_mul_of_nonneg_left hx hu))
    _ = _ := by ring

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean gain and numerical accuracy of a selected dyadic scale

The same gain bounds every active address and spectator copy. The truncation
error accounts for every complex record output in the bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleNorm
open IntegerMultiplication KernelPass
variable {q : ℕ} {ι : Type*} [Fintype ι]

private theorem norm_value_bound (a : Coefficient) : ‖(value a : ℂ)‖ ≤ (a.1.natAbs : ℝ) := by
  rw [value]
  push_cast
  simp only [norm_div, Complex.norm_intCast, norm_pow]
  rw [Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  simpa using le_mul_of_one_le_right (abs_nonneg (a.1 : ℝ))
    (one_le_pow₀ (show 1 ≤ ‖(2:ℂ)‖ by norm_num) : 1 ≤ ‖(2:ℂ)‖^a.2)

theorem table_bound (t : (Fin q → ZMod 2) → Coefficient) (s : Fin q → ZMod 2) :
    ‖(value (t s) : ℂ)‖ ≤ gain t := by
  apply (norm_value_bound _).trans
  have hs := Finset.le_sup (f := fun j => (t j).1.natAbs) (Finset.mem_univ s)
  exact_mod_cast (show (t s).1.natAbs ≤ gain t by unfold gain; omega)

theorem gain_bound (t : (Fin q → ZMod 2) → Coefficient) (key : ι → Fin q → ZMod 2)
    (v : EuclideanSpace ℂ ι) : ‖action t key v‖ ≤ gain t * ‖v‖ := by
  apply euclidean_norm_le_mul_of_coordinates _ _ (by positivity)
  intro z
  change ‖(value (t (key z)) : ℂ) * v z‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (table_bound _ _) (norm_nonneg _)

private theorem raw_norm (p w : ℕ) (t : (Fin q → ZMod 2) → Coefficient)
    (key : ι → Fin q → ZMod 2) (x : ι → Dusk.Grain w) (M : ℝ)
    (hb : ‖(WithLp.toLp 2 (Grid.meaning p w ∘ x) : EuclideanSpace ℂ ι)‖ ≤ M)
    (hw : (gain t : ℝ)*M*2^p < 2^w) (i : ι) :
    ‖(value (t (key i)) : ℂ) * Grid.toC (Grid.aspect (x i))‖ < (2:ℝ)^w := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (Grid.meaning p w ∘ x)
  have hs := (PiLp.norm_apply_le (action t key v) i).trans ((gain_bound t key v).trans
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
  change ‖(value (t (key i)) : ℂ) * (Grid.toC (Grid.aspect (x i)) / 2^p)‖ ≤ _ at hs
  rw [← mul_div_assoc, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)] at hs
  exact hs.trans_lt hw

theorem fits_of_norm (p w : ℕ) (t : (Fin q → ZMod 2) → Coefficient)
    (key : ι → Fin q → ZMod 2) (x : ι → Dusk.Grain w) (M : ℝ)
    (hb : ‖(WithLp.toLp 2 (Grid.meaning p w ∘ x) : EuclideanSpace ℂ ι)‖ ≤ M)
    (hw : (gain t : ℝ)*M*2^p < 2^w) (i : ι) :
    KernelScaleRecord.fits (t (key i)) (x i) :=
  KernelScaleRecord.fits_of_norm _ _ (raw_norm p w t key x M hb hw i)

theorem round_scale_perturbed (p w : ℕ) (t : (Fin q → ZMod 2) → Coefficient)
    (key : ι → Fin q → ZMod 2) (x : ι → Dusk.Grain w) (u : EuclideanSpace ℂ ι) (M : ℝ)
    (hb : ‖(WithLp.toLp 2 (Grid.meaning p w ∘ x) : EuclideanSpace ℂ ι)‖ ≤ M)
    (hw : (gain t : ℝ)*M*2^p < 2^w) :
    ‖WithLp.toLp 2 (fun z => Grid.meaning p w (KernelScaleRecord.rounded (t (key z)) (x z))) -
      action t key u‖ ≤ Real.sqrt (Fintype.card ι) * (2/(2:ℝ)^p) +
        gain t * ‖WithLp.toLp 2 (Grid.meaning p w ∘ x) - u‖ := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (Grid.meaning p w ∘ x)
  have sub : action t key v - action t key u = action t key (v-u) := by
    ext z
    exact (mul_sub _ _ _).symm
  apply (norm_sub_le_norm_sub_add_norm_sub _ (action t key v) _).trans
  apply add_le_add _ ((sub ▸ gain_bound t key (v-u)))
  apply euclidean_norm_le_of_coordinates _ (by positivity)
  intro i
  exact KernelScaleRecord.error _ _ _ (raw_norm p w t key x M hb hw i)

end KernelScaleNorm

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bank layout for parallel Walsh programs

Each packet starts with a shared header. The parallel instruction divides its
rows into two consecutive groups and gives a copy of the header to each
subprogram. The two outputs are reassembled in program order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBank

open IntegerMultiplication.Code

variable {H R : Type*}

theorem easy_combine [Codec H] [Codec R] : Easy (combine (H := H) (R := R)) := by
  unfold combine
  fun_prop

theorem split_rows {i j : ℕ} (h : H) (x : Fin i → R) (y : Fin j → R) :
    split i (h, List.ofFn (Fin.append x y)) = ((h, List.ofFn x), (h, List.ofFn y)) := by
  simp [split, List.ofFn_fin_append]

end PhysicalWalshBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A direct two-bit normalized Walsh pass on consecutive records

Each four-record group is one two-bit fiber. The columns and rows are in
ascending binary order, with the low bit first. The four signed accumulators
are shifted once, and every output returns to its slot in the flat stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open IntegerMultiplication Code KernelPass KernelPassMix

/-- Each output is within two grid units of its exact normalized two-bit row. -/
theorem entry_error {w : ℕ} (p : ℕ) (x : Fin 4 → Dusk.Grain w) (h : FitsGroup x) (b : Fin 4) :
    ‖Grid.meaning p w (transform x b) - ∑ a, (pairEntry (bits b) (bits a) : ℂ) * Grid.meaning p w (x a)‖
      ≤ 2 / (2 : ℝ)^p := by
  simpa only [transform, rounded, accum_meaning, coefficient_value] using
    round_error p (denom (coeff b)) w (accum (coeff b) (Grid.aspect ∘ x)) (h b)

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBaseNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unitary target and roundoff of the physical two-bit base

The split permutation sends an ordinal to its two-bit digit and a spectator
ordinal. On these addresses the ideal pass is the normalized four-point
Walsh matrix tensored with the identity on the spectator. This yields one
Euclidean error bound over all physical records and a sufficient global
headroom condition at the base call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open Matrix Kronecker KernelPass IntegerMultiplication SynchronizedPadding PhysicalWalsh.ChildLanes

noncomputable section

private theorem inverse_record {P B w : ℕ} (x : Field P B w) (j : Fin 4) (q : Fin (P*B)) :
    recordAt x ((laneEquiv P 4 B).symm (j,q)) = x q.divNat j q.modNat := by
  have d {m k : ℕ} (a : Fin m) (b : Fin k) : (finProdFinEquiv (a,b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a,b))
  have r {m k : ℕ} (a : Fin m) (b : Fin k) : (finProdFinEquiv (a,b)).modNat = b :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a,b))
  simp only [recordAt, laneEquiv, Equiv.coe_fn_symm_mk, d, r]

theorem fieldKernel_apply {P B : ℕ} (v : Fin (P*4*B) → ℂ) (t : Fin (P*4*B)) :
    (fieldKernel P B *ᵥ v) t = ∑ j, (pairEntry (bits ((laneEquiv P 4 B t).1)) (bits j) : ℂ) *
      v ((laneEquiv P 4 B).symm (j,(laneEquiv P 4 B t).2)) := by
  rw [fieldKernel,submatrix_mulVec_equiv]
  simp only [Function.comp_apply,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true,
    digitKernel]

private theorem vector_apply {P B w : ℕ} (p : ℕ) (x : Field P B w) (j : Fin 4) (q : Fin (P*B)) :
    (fieldKernel P B *ᵥ (Grid.meaning p w ∘ recordAt x)) ((laneEquiv P 4 B).symm (j,q)) =
      ∑ a, (pairEntry (bits j) (bits a) : ℂ) * Grid.meaning p w (x q.divNat a q.modNat) := by
  rw [fieldKernel_apply]
  simp only [Equiv.apply_symm_apply,Function.comp_apply,inverse_record]

/-- One Euclidean norm test on the original row guarantees every two-bit
accumulation will fit when it is shifted back onto the tape. -/
theorem fitsField_of_norm {P B w : ℕ} (p : ℕ) (x : Field P B w) (M : ℝ)
    (hr : ‖(WithLp.toLp 2 (Grid.meaning p w ∘ recordAt x) : EuclideanSpace ℂ _)‖ ≤ M)
    (hw : M*2^p < 2^w) : ∀ g b, FitsGroup (fun j => x g j b) := by
  intro g b j
  let q : Fin (P*B) := finProdFinEquiv (g,b)
  have eqb : (q.divNat,q.modNat) = (g,b) := finProdFinEquiv.symm_apply_apply _
  let v : EuclideanSpace ℂ (Fin (P*4*B)) := WithLp.toLp 2 (Grid.meaning p w ∘ recordAt x)
  let T := matrixIsometry _ (field_unitary P B)
  have c := (PiLp.norm_apply_le (T v) ((laneEquiv P 4 B).symm (j,q))).trans ((T.norm_map v).le.trans hr)
  change ‖(fieldKernel P B *ᵥ (Grid.meaning p w ∘ recordAt x)) _‖ ≤ M at c
  have hqg : q.divNat = g := congrArg Prod.fst eqb
  have hqb : q.modNat = b := congrArg Prod.snd eqb
  rw [vector_apply,hqg,hqb] at c
  simp only [← coefficient_value] at c
  rw [← KernelPassMix.accum_meaning, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)] at c
  exact c.trans_lt hw

/-- Total physical row error. All `P*4*B` coordinates enter once. -/
theorem field_error {P B w : ℕ} (p : ℕ) (x : Field P B w) (fits : ∀ g b, FitsGroup (fun j => x g j b)) :
    ‖(WithLp.toLp 2 (Grid.meaning p w ∘ recordAt (applyField x)) : EuclideanSpace ℂ _) -
      matrixIsometry _ (field_unitary P B) (WithLp.toLp 2 (Grid.meaning p w ∘ recordAt x))‖ ≤
      Real.sqrt (Fintype.card (Fin (P*4*B))) * (2/(2:ℝ)^p) := by
  apply euclidean_norm_le_of_coordinates _ (by positivity)
  intro t
  obtain ⟨⟨j,q⟩,rfl⟩ := (laneEquiv P 4 B).symm.surjective t
  change ‖Grid.meaning p w (recordAt (applyField x) _) - (fieldKernel P B *ᵥ (Grid.meaning p w ∘ recordAt x)) _‖ ≤ _
  rw [inverse_record,vector_apply]
  exact entry_error p _ (fits _ _) _

end
end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling stream operations in the scope of a recursive Walsh call

The local scan constant can depend on the fixed instruction template. Each
execution of the recursive command is charged its supplied time exactly once.
The child arena has coefficient one even when several children are executed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

variable {U X Y : Type*} {m : Meter U} {n n' : ℕ} {u : X → U} {q r v : X → Tree}

namespace Runs

theorem closed {c : Cmd} (h : ClosedRuns c (m.scan ∘ u) (m.arena ∘ u) q r) : Runs c m 0 u q r := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun x env t s _ p b hp => ?_⟩
  exact (h x env p b hp).mono (by simp) (by dsimp only [Function.comp_apply]; omega)
    (by dsimp only [Function.comp_apply]; omega)

end Runs

namespace Runs

theorem seq {c d : Cmd} (h : Runs c m n u q r) (g : Runs d m n' u r v) :
    Runs (c.join d) m (n+n') u q v := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  refine ⟨C+D+2,fun x env t s ok p b hp => ?_⟩
  have h₁ := h x env t s ok p b hp
  have h₂ := g x env t s ok p b hp
  let peak := (C+D+2)*(m.arena (u x)+1)+s
  have ec : C*(m.arena (u x)+1)+s+1 ≤ peak := by dsimp only [peak]; simp only [Nat.add_mul]; omega
  have ed : D*(m.arena (u x)+1)+s ≤ peak := by dsimp only [peak]; simp only [Nat.add_mul]; omega
  exact ((h₁.mono le_rfl (Nat.add_le_add_left (by omega : _ ≤ peak) b) le_rfl).join
    (h₂.mono le_rfl (Nat.add_le_add_left ed b) ed) ec).mono
    (by simp only [Nat.add_mul]; omega) le_rfl le_rfl

/-- The left input field is at the stack head. A sibling bank remains parked
beneath it throughout a child invocation, costing only its resident volume. -/
theorem left {c : Cmd} (h : Runs c m n u q r) (spect : X → Tree) (D : ℕ)
    (hs : ∀ x, (spect x).count ≤ D*(m.arena (u x)+1)) :
    Runs (splitRoot 0 (fun _ => .pass) (c.join (pack 0))) m n u
      (fun x => .fork (q x) (spect x)) (fun x => .fork (r x) (spect x)) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C+D+8, fun x env t s ok p b hp => ?_⟩
  let cap := b + ((C+D+8)*(m.arena (u x)+1)+s)
  let dep := (C+D+8)*(m.arena (u x)+1)+s
  have sub := h x env t s ok (pile 0 (spect x) p) _ (hp.pile 0 _)
  have room : b+(spect x).count+(C*(m.arena (u x)+1)+s)+1 ≤ cap := by
    dsimp [cap]; simp only [Nat.add_mul]; have := hs x; omega
  have ret : C*(m.arena (u x)+1)+s+1 ≤ dep := by dsimp [dep]; simp only [Nat.add_mul]; omega
  have first := sub.mono le_rfl (by omega : _ ≤ cap) le_rfl
  obtain ⟨_,_,run⟩ := sub
  have fin := (show DeckCap _ (pile 0 (r x) (pile 0 (spect x) p)) from run.finish).coverFork.mono room
  have ini := (show DeckCap _ (pile 0 (q x) (pile 0 (spect x) p)) from run.start).coverFork.mono room
  have full := BoundedFits.pair (c := fun _ => .pass)
    (first.join (BoundedFits.pack _ _ _ _ env (depth := dep) fin) ret) ini (by omega)
  exact full.mono (by simp only [Nat.add_mul]; omega) le_rfl le_rfl

end Runs

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPlan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A space-aware compiler for the normalized stream grammar

The row type may carry width invariants. On the tape a bank is a shared header
followed by a list of complete serialized rows in order. Parallel composition
splits at a fixed row boundary, parks the sibling while executing each branch,
and joins both results. All of these operations are implemented P192 commands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space KernelPass

variable {U H R : Type} {A i j o : ℕ}

variable [Codec H] [Codec R] {l : Layout U H R} {m : Meter U}

theorem FitsLayout.packet (h : FitsLayout m l) {n : ℕ} (u : U) (x : Rows l u n) :
    size (packet l u x) ≤ (n+3)*(m.arena u+1) := by
  have hr := PhysicalWalshBank.size_rows_le (fun i => l.store u (x i)) (m.arena u) fun i => h.row u _
  have hh := h.header u
  simp only [PhysicalWalsh.packet, size_prod, Nat.add_mul]
  omega

theorem FitsLayout.both (h : FitsLayout m l) {n' : ℕ} (u : U) (x : Rows l u i) (y : Rows l u n') :
    size (PhysicalWalsh.packet l u x, PhysicalWalsh.packet l u y) ≤ (i+3+(n'+3)+1)*(m.arena u+1) := by
  have hx := h.packet u x
  have hy := h.packet u y
  rw [size_prod,Nat.add_mul,Nat.add_mul]; dsimp only; omega

omit [Codec H] [Codec R] in
private theorem store_append {i j : ℕ} {u : U} (x : Rows l u i) (y : Rows l u j) :
    (fun a => l.store u (Fin.append x y a)) = Fin.append (fun a => l.store u (x a)) (fun a => l.store u (y a)) := by
  funext a; exact Fin.addCases (fun _ => by simp) (fun _ => by simp) a

omit [Codec H] [Codec R] in
theorem split_packet {i j : ℕ} {u : U} (x : Rows l u (i+j)) :
    PhysicalWalshBank.split i (packet l u x) =
      (packet l u (fun a => x (a.castAdd j)), packet l u (fun b => x (b.natAdd i))) := by
  unfold packet
  let z (t : Fin (i+j)) := l.store u (x t)
  have e := PhysicalWalshBank.split_rows (l.header u) (fun a => z (a.castAdd j)) (fun b => z (b.natAdd i))
  rw [Fin.append_castAdd_natAdd (f := z)] at e
  exact e

omit [Codec H] [Codec R] in
theorem combine_packet {n' : ℕ} {u : U} (x : Rows l u i) (y : Rows l u n') :
    PhysicalWalshBank.combine (packet l u x, packet l u y) = packet l u (Fin.append x y) := by
  simp only [PhysicalWalshBank.combine, packet, store_append, List.ofFn_fin_append]

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effectively generated bank operations

The parallel cut is one fixed scan receiving a unary cut position. The
compiler emits a literal for the cut and places it before the runtime bank.
Thus a single finite set of commands suffices for every template width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh GeneratorSyntax

variable {S T D : Type} [Codec S] [Codec T] [Codec D]

/-- The literal's size is a constant for the chosen program. The input itself
is scanned with a coefficient independent of its length. -/
theorem Scans.withLiteral {c : Cmd} {f : D × S → T} (h : Scans c f) (z : D) :
    Scans (withLiteral (send z) c) (fun a : S => f (z,a)) := by
  obtain ⟨C,r⟩ := h
  let A := 5*size z+5
  let B := size z+3
  apply scans_of_fits (A+C*B)
  intro a env p b hbcap
  let put := (Task.fits_prepare 0 (send z) env (pile 0 (send a) p)).join
    (fits_pack (send z) (send a) p 0 env)
  have body : Fits env c (pile 0 (send (z,a)) p) (pile 0 (send (f (z,a))) p) (C*(size (z,a)+1)) :=
    (r (z,a) env p b hbcap).fits
  apply (put.join body).mono
  have ha : A ≤ A*(size a+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hb : size (z,a)+1 ≤ B*(size a+1) := by
    rw [size_prod]; dsimp only [B]; rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
  have hc := Nat.mul_le_mul_left C hb
  change 5*size z+1+2+C*(size (z,a)+1)+2 ≤ _
  rw [Nat.add_mul,Nat.mul_assoc]
  dsimp only [A] at ha ⊢
  omega

private theorem easy_dynamicCut {H R : Type} [Codec H] [Codec R] : Easy (dynamicCut (H := H) (R := R)) := by
  have cut : Easy (fun a : Tally × (H × List R) => cutLists (a.1,a.2.2)) := by apply easy_cut; fun_prop
  have header : Easy (fun a : Tally × (H × List R) => a.2.1) := by fun_prop
  exact (header.pair (cut.compose Easy.fst)).pair (header.pair (cut.compose Easy.snd))

/-- Every varying bank cut is emitted by one computable compiler, including
all its sites. Only the three fixed datatype operations are hardwired. -/
theorem effectiveBankRegisters [Fintype Ltr] (H R : Type) [Codec H] [Codec R] :
    ∃ bank : BankCode, BankOK bank H R ∧ Effective ltr bank.split ∧
      ∃ n, 0 < n ∧ (∀ i, CommonRegisters.Within n (bank.split i)) ∧
        CommonRegisters.Within n bank.swap ∧ CommonRegisters.Within n bank.finish := by
  obtain ⟨cut,hcut⟩ := exists_scanner (easy_dynamicCut (H := H) (R := R))
  obtain ⟨swap,hswap⟩ := exists_scanner (Easy.exchange (X := H × List R) (Y := H × List R))
  obtain ⟨finish,hfinish⟩ := exists_scanner <| (Easy.exchange (X := H × List R) (Y := H × List R)).compose PhysicalWalshBank.easy_combine
  refine ⟨⟨fun i => withLiteral (send (tally i)) cut,swap,finish⟩,⟨fun i => ?_,hswap,hfinish⟩,?_,?_⟩
  · simpa only [dynamicCut,tally_length] using hcut.withLiteral (tally i)
  · exact (effective_tally_prepare.join (effective_const ltr (pack 0))).join (effective_const ltr cut)

  · obtain ⟨n, hn, hc, hs, hf⟩ := ((Filter.eventually_gt_atTop 0).and
      ((RegisterSelect.within_eventually cut).and ((RegisterSelect.within_eventually swap).and
        (RegisterSelect.within_eventually finish)))).exists
    exact ⟨n,hn,fun _ => ⟨⟨(RegisterWitness.prepare_within _).mpr hn,hn⟩,hc⟩,hs,hf⟩

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableCheck _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.readRaw_encode _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_route _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_renumber _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.leaf_zeroOpcode _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the exact command emitted by the prefix compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh KernelPass KernelPass.ComputableSyntax

variable {X U H R : Type}
  {m : _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Meter U}
  [Codec H]
  [Codec R]
  {l : Layout U H R}
  {u : X → U}

private theorem Scans.atInput {S T : Type} [Codec S] [Codec T] {c : Cmd} {f : S → T}
    (h : Scans c f) (a : X → S) (D : ℕ) (hd : ∀ x, size (a x) ≤ D*(m.arena (u x)+1)) :
    Runs c m 0 u (fun x => send (a x)) (fun x => send (f (a x))) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C*(D+1),fun x env t s _ p b hp => ?_⟩
  have hr : size (a x)+1 ≤ (D+1)*(m.arena (u x)+1) := by rw [Nat.succ_mul]; have := hd x; omega
  have hw := Nat.mul_le_mul_left C hr
  rw [← Nat.mul_assoc] at hw
  have ht := hw.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (m.arena_le _)))
  exact (h (a x) env p b hp).mono (by simpa using ht) (by omega) (by omega)

private theorem runParallel {b : BankCode} (ok : BankOK b H R) (fit : FitsLayout m l)
    {i j o v n n' : ℕ} {c d : Cmd} (x : ∀ k, Rows l (u k) (i+j))
    (y : ∀ k, Rows l (u k) o) (z : ∀ k, Rows l (u k) v)
    (hl : Runs c m n u (fun k => send (packet l (u k) fun a => x k (a.castAdd j)))
      (fun k => send (packet l (u k) (y k))))
    (hr : Runs d m n' u (fun k => send (packet l (u k) fun a => x k (a.natAdd i)))
      (fun k => send (packet l (u k) (z k)))) :
    Runs (b.parallel i c d) m (n+n') u (fun k => send (packet l (u k) (x k)))
      (fun k => send (packet l (u k) (Fin.append (y k) (z k)))) := by
  let rightInput (t : X) : Rows l (u t) j := fun a => x t (a.natAdd i)
  have split := (ok.split i).atInput (fun k => packet l (u k) (x k)) _ (fun k => fit.packet _ _)
  simp only [split_packet,send_prod] at split
  have leftRun := hl.left (fun k => send (packet l (u k) (rightInput k))) _ (fun k => fit.packet _ _)
  have swap := ok.swap.atInput (fun k => (packet l (u k) (y k),packet l (u k) (rightInput k))) _
    (fun k => fit.both _ _ _)
  have rightRun := hr.left (fun k => send (packet l (u k) (y k))) _ (fun k => fit.packet _ _)
  have finish := ok.finish.atInput (fun k => (packet l (u k) (z k),packet l (u k) (y k))) _
    (fun k => fit.both _ _ _)
  simp only [Prod.swap_prod_mk,combine_packet,send_prod] at swap finish
  simpa only [Nat.zero_add,Nat.add_zero,send_prod,BankCode.parallel,left] using
    (((split.seq leftRun).seq swap).seq (rightRun.seq finish))

/-- Empty and malformed serial plans operate on an empty bank. -/
theorem empty_sound {A : ℕ} (f : Ops A l) (G : Guards A l) (u : X → U) (fit : FitsLayout m l) :
    Implements f G m u (Packed.empty A) .pass := by
  intro x _
  refine ⟨3,fun t env c s _ parked base hp => ?_⟩
  have he : f.applyPlan (Packed.empty A).plan (u t) (x t) = x t := by
    funext k
    exact Fin.elim0 k
  dsimp only
  rw [he]
  have bound := fit.packet (u t) (x t)
  change (send (packet l (u t) (x t))).count ≤ 3*(m.arena (u t)+1) at bound
  apply (BoundedFits.pass (env := env) ((hp.pile 0 (send (packet l (u t) (x t)))).mono
    (by omega : base + _ ≤ base + (3*(m.arena (u t)+1)+s)))).mono _ le_rfl le_rfl
  change 1 ≤ 3*(m.scan (u t)+1)+0*c
  omega

/-- The very command returned by `command` realizes the certified typed
decoding for every raw input, including programs with invalid widths. -/
theorem command_sound {A : ℕ} (f : Ops A l) (G : Guards A l) (u : X → U) (fit : FitsLayout m l)
    (b : BankCode) (ok : BankOK b H R) (zero : Cmd) (leaf : ℕ → Op → Cmd)
    (emptyOK : Implements f G m u (Packed.empty A) zero)
    (leafOK : ∀ op, Implements f G m u (Packed.leaf A op) (leaf A op)) (ops : List Op) :
    Implements f G m u (Packed.decode A ops) (command b zero leaf A ops) := by
  let Rel (p : Packed A) (v : Shape × Cmd) := p.shape = v.1 ∧ Implements f G m u p v.2
  apply (Algebra.parse_rel (a := Packed.algebra A) (b := algebra A zero (leaf A) Prog.join b.parallel) Rel
    ⟨rfl,emptyOK⟩ (fun op => ⟨Packed.leaf_shape A op,leafOK op⟩) ?_ ?_ ops).2
  · rintro ⟨i,o,p⟩ ⟨k,j,q⟩ ⟨sp,cp⟩ ⟨sq,cq⟩ ⟨rfl,hp⟩ ⟨rfl,hq⟩
    constructor
    · exact Packed.seq_shape _ _
    · by_cases h : j = i
      · subst i
        simp [algebra,Packed.algebra,Packed.seq,Packed.shape]
        intro x ready
        have first := hq x fun t => (ready t).1
        have second := hp (fun t => f.applyPlan q _ (x t)) fun t => (ready t).2
        simpa only [Plan.calls,Ops.applyPlan,Nat.add_comm p.calls q.calls] using first.seq second
      · simpa [algebra,Packed.algebra,Packed.seq,Packed.shape,h] using emptyOK
  · rintro ⟨i,o,p⟩ ⟨j,v,q⟩ ⟨sp,cp⟩ ⟨sq,cq⟩ ⟨rfl,hp⟩ ⟨rfl,hq⟩
    refine ⟨rfl,?_⟩
    intro x ready
    exact runParallel ok fit x _ _ (hp _ (fun t => (ready t).1)) (hq _ (fun t => (ready t).2))

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded grid primitives on a shared row-bank header

The packet carries the address-count and record-width rulers for mixing and the
three shape rulers for producing the scale table. A fixed rearrangement places
the required header at the head of the work stack and restores the full header
with the result. Every primitive works on arbitrary admissible intermediate rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

variable {a q i o : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

private theorem count_bounds (u : U) : L.prefixCount u ≤ (L.rows u).length ∧
    L.suffixCount u ≤ (L.rows u).length := by
  rw [KernelScaleBank.count_eq]
  have h := L.prefix_pos u
  have s := L.suffix_pos u
  have powpos : 0 < 2 ^ KernelScaleBank.width L u := pow_pos (by decide) _
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.mul_pos powpos s),
    (Nat.le_mul_of_pos_left _ powpos).trans (Nat.le_mul_of_pos_left _ h)⟩

theorem fitsLayout {m : Meter U} (hm : ∀ u, 20*(budget L w u+1) ≤ m.arena u) :
    FitsLayout m (layout L w) := by
  constructor
  · intro u
    apply le_trans _ (hm u)
    have hN : (L.rows u).length+1 ≤ budget L w u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hw : KernelScaleBank.width L u+w u+1 ≤ budget L w u := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hp := (count_bounds L u).1
    have hs := (count_bounds L u).2
    simp only [layout, header, KernelScaleBank.header, size_prod, size_tally,tally_length]
    omega
  · intro u x
    apply le_trans _ (hm u)
    have bound (l : List F) : size (l.map fun z => Dusk.mark (x z)) ≤ l.length*(4*(w u+1)+4)+1 := by
      induction l with
      | nil => simp
      | cons z l ih =>
        simp only [List.map_cons, List.length_cons, size_cons, Dusk.volume]
        rw [Nat.succ_mul l.length]; omega
    have V : (L.rows u).length*(w u+1) ≤ budget L w u := by
      apply Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have N : (L.rows u).length+1 ≤ budget L w u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change size ((L.rows u).map _) ≤ _
    have h := bound (L.rows u)
    rw [Nat.mul_add, Nat.mul_left_comm _ 4] at h
    omega

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshContext
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the recursion descriptor across the fixed-grid plan

The header on the tape consists of the arithmetic shape rulers and the current
node's descriptor. An arithmetic instruction consumes the same rulers as before
and restores the descriptor. Address instructions receive the entire header so
that a child entry point can construct its new shape from physical data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshContext

open IntegerMultiplication Code KernelPass Space PhysicalWalsh
open PhysicalWalshGrid (Header Row mix scale)

variable {a i o : ℕ} {U F X D : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)

variable (xor : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (child : Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (xorReady : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Prop)
  (childReady : Fin (a+1) → ∀ u, Row L w u → Prop)

/-- Both headers implement identical operations on the mathematical records. -/
theorem routeApply_eq (p : Plan (a+1) i o) (u : U) (x : Rows (PhysicalWalshGrid.layout L w) u i) :
    (routeOps L w desc xor child).applyPlan p u x = (PhysicalWalshGrid.ops L w xor child).applyPlan p u x := by
  induction p with
  | mix _ | xor _ | scale _ _ _ | child _ => rfl
  | seq p q hp hq => simp only [Ops.applyPlan, hq, hp]; rfl
  | parallel p q hp hq => simp only [Ops.applyPlan, hp, hq]; rfl

theorem routeReady_iff (p : Plan (a+1) i o) (u : U) (x : Rows (PhysicalWalshGrid.layout L w) u i) :
    Ready (routeOps L w desc xor child) (routeGuards L w desc xorReady childReady) p u x ↔
      Ready (PhysicalWalshGrid.ops L w xor child) (PhysicalWalshGrid.guards L w xorReady childReady) p u x := by
  induction p with
  | mix _ | xor _ | scale _ _ _ | child _ => rfl
  | seq p q hp hq => simp only [Ready,routeApply_eq, hp,hq]
  | parallel p q hp hq => simp only [Ready,hp,hq]

variable [Codec D]

variable {m : Meter U} (hm : ∀ u, routeArena L w desc u ≤ m.arena u)
include hm

theorem fitsLayout : FitsLayout m (routeLayout L w desc) := by
  let base : Meter U := {
    scan := fun u => 20*(PhysicalWalshGrid.budget L w u+1)
    arena := fun u => 20*(PhysicalWalshGrid.budget L w u+1)
    arena_le := fun _ => le_rfl
    permit := m.permit }
  have sizes : FitsLayout base (PhysicalWalshGrid.layout L w) := PhysicalWalshGrid.fitsLayout L w (fun _ => le_rfl)
  constructor
  · intro u
    apply le_trans _ (hm u)
    have hh := sizes.header u
    change size (PhysicalWalshGrid.header L w u) ≤ 20*(PhysicalWalshGrid.budget L w u+1) at hh
    change size (PhysicalWalshGrid.header L w u, desc u) ≤ _
    rw [size_prod]
    exact Nat.add_le_add_right (Nat.add_le_add_right hh _) _
  · intro u x
    apply (sizes.row u x).trans
    apply le_trans _ (hm u)
    dsimp only [base,routeArena]; omega

end PhysicalWalshContext

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rounded selected-piece transform on an ordered flat stream

A node has one contiguous active bit field, surrounded by arbitrary prefix
and suffix spectators. Only the quotient and remainder of the prefix by the
batch width are used when splitting and merging. Moving to a child merely
reclassifies the other slots as spectators of its active field.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

private theorem child_congr {a W i o : ℕ} (p : Plan (a+1) i o) (s : Shape)
    (b c : Fin (a+1) → (v : Shape) → Data v → Data v)
    (agree : ∀ axis x, b axis s x = c axis s x)
    (x : Rows (layout (coords a W) Shape.w) s i) :
    (ops (coords a W) Shape.w (xor a) b).applyPlan p s x =
      (ops (coords a W) Shape.w (xor a) c).applyPlan p s x := by
  induction p with
  | mix _ | xor _ | scale _ _ _ => rfl
  | child axis => exact funext fun _ => agree axis _
  | seq p q hp hq => simp only [Ops.applyPlan, hp, hq]
  | parallel p q hp hq => simp only [Ops.applyPlan, hp, hq]

theorem run_base {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) (s : Shape) (h : s.level=0) :
    run hW p s = base s := by simp [run, h, runWith]

theorem run_step {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) (s : Shape) (hl : 0 < s.level) (x : Data s) :
    run hW p s x = unlane (a+1) hW s ((nodeOps hW p).applyPlan p s (lane (a+1) W s x)) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [run, hj, runWith]
  apply congrArg (unlane (a+1) hW s)
  apply child_congr
  intro axis y
  simp only [run, descend, hj, Nat.succ_sub_one]

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective geometry of a recursive Walsh piece

A compact descriptor stores the level, active bit count, and word width in
unary, and both spectator lengths in binary. From this descriptor one fixed
tape program computes the new descriptor for a given child slot. Unary layout
rulers used by a bank pass can be expanded separately at their encoded size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Header

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh

variable (A W : ℕ)

/-- The active size of the physical grid at a nonbase node is exactly the
number of address bits written in its compact descriptor. -/
theorem grid_width (a : ℕ) (s : Shape) (hs : 0 < s.level) :
    KernelScaleBank.width (coords a W) s = grow (a+1) s.level := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  change (a+1)*(2*(a+1)^(s.level-1)) = 2*(a+1)^s.level
  rw [hj,Nat.succ_sub_one, pow_succ]; ring

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileRegisters
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableCheck _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The template compiler preserves fixed data-register bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code CommonRegisters KernelPass.ComputableSyntax

private theorem left_within {N : ℕ} (hN : 0 < N) {c : Cmd} (h : Within N c) :
    Within N (left c) := RegisterWitness.splitRoot_within.mpr ⟨hN,trivial,trivial,h,hN⟩

/-- The register count does not increase with plan size, bank width, or arity. -/
theorem command_within {N : ℕ} (hN : 0 < N) (b : BankCode) (zero : Cmd) (leaf : ℕ → Op → Cmd)
    (hs : ∀ i, Within N (b.split i)) (hw : Within N b.swap) (hf : Within N b.finish)
    (hz : Within N zero) (hl : ∀ A op, Within N (leaf A op)) (A : ℕ) (ops : List Op) :
    Within N (command b zero leaf A ops) := by
  let P (_ : Shape) (v : Shape × Cmd) := Within N v.2
  apply Algebra.parse_rel (a := Shape.algebra A) (b := algebra A zero (leaf A) Prog.join b.parallel) P
    hz (hl A) ?_ ?_ ops
  · intro _ _ p q hp hq
    change Within N (if _ then q.2.join p.2 else zero)
    split
    · exact ⟨hq,hp⟩
    · exact hz
  · intro _ _ p q hp hq
    exact ⟨⟨⟨hs _,left_within hN hp⟩,hw⟩,left_within hN hq,hf⟩

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeGuard
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Range guards at the actual recursive Walsh inputs

For a terminal piece, each quadruple in each pair of spectator positions has
to fit the four accumulators. At a recursive node the mix and scale guards
apply only at instructions actually reached by the template; the child guard
recurses on the particular lane resulting from all preceding instructions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

variable {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W)

private theorem guard_congr {U H R : Type} {l : Layout U H R} {A i o : ℕ}
    (f : Ops A l) (G G' : Guards A l) (u : U)
    (agree : ∀ {i o} (p : Plan A i o) (x : Rows l u i), isLeaf p = true → (G p u x ↔ G' p u x))
    (q : Plan A i o) (x : Rows l u i) : Ready f G q u x ↔ Ready f G' q u x := by
  induction q with
  | mix c => exact agree (.mix c) x rfl
  | xor g => exact agree (.xor g) x rfl
  | scale n t c => exact agree (.scale n t c) x rfl
  | child axis => exact agree (.child axis) x rfl
  | seq p q hp hq => exact and_congr (hq _) (hp _)
  | parallel p q hp hq => exact and_congr (hp _) (hq _)

theorem good_step {s : Shape} {x : Data s} (hs : 0 < s.level) (hg : Good hW p s x) :
    Ready (nodeOps hW p) (nodeGuards hW p) p s (lane (a+1) W s x) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Good, hj, goodWith] at hg
  apply (guard_congr _ _ _ s _ p _).mp hg
  intro i o t y leaf
  cases t with
  | mix _ | xor _ | scale _ _ _ => rfl
  | child axis => simp only [nodeGuards, guards, Good, descend, hj, Nat.succ_sub_one]
  | seq _ _ | parallel _ _ => cases leaf

theorem good_of_step {s : Shape} {x : Data s} (hs : 0 < s.level)
    (ready : Ready (nodeOps hW p) (nodeGuards hW p) p s (lane (a+1) W s x)) : Good hW p s x := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Good, hj, goodWith]
  apply (guard_congr _ _ _ s _ p _).mp ready
  intro i o t y leaf
  cases t with
  | mix _ | xor _ | scale _ _ _ => rfl
  | child axis => simp only [nodeGuards, guards, Good, descend, hj, Nat.succ_sub_one]
  | seq _ _ | parallel _ _ => cases leaf

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective list folds for parameterized P192 program generation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication

variable {X B S : Type} [Primcodable X] [Primcodable B] [Primcodable S]

/-- Right-fold a computably generated sequence, allowing the accumulator update
to depend on the family parameter and to perform an arbitrary total computation. -/
theorem computable_foldr {l : X → List B} {z : X → S} {f : X → B × S → S}
    (hl : Computable l) (hz : Computable z) (hf : Computable₂ f) :
    Computable fun x => (l x).foldr (fun b s => f x (b,s)) (z x) := by
  let step (x : X) (ns : ℕ × S) : S :=
    Option.casesOn ((l x)[(l x).length - (ns.1+1)]?) ns.2 (fun b => f x (b,ns.2))
  have len := Computable.list_length.comp hl
  have hs : Computable₂ step := by
    let j : X × ℕ × S → ℕ := fun v => (l v.1).length - (v.2.1+1)
    have hj : Computable j := Primrec.nat_sub.to_comp.comp (len.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
    apply Computable.option_casesOn (Computable.list_getElem?.comp (hl.comp Computable.fst) hj)
      (Computable.snd.comp Computable.snd)
    exact hf.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have run := Computable.nat_rec len hz hs
  apply run.of_eq
  intro x
  have partialRun (n : ℕ) (h : n ≤ (l x).length) :
      Nat.rec (z x) (fun j acc => step x (j,acc)) n =
        ((l x).drop ((l x).length-n)).foldr (fun b s => f x (b,s)) (z x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hj : (l x).length - (n+1) < (l x).length := by omega
      have eq : (l x).length - (n+1) + 1 = (l x).length - n := by omega
      rw [List.drop_eq_getElem_cons hj, eq]
      simp [step, List.getElem?_eq_getElem hj, ih (by omega)]
  simpa only [Nat.sub_self, List.drop_zero] using partialRun (l x).length le_rfl

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective interpretation of a prefix program with total computable leaves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open KernelPass.ComputableSyntax

/-- The instruction list, parameter, and emitted program for each raw leaf
may all vary computably. The parse includes the grammar's default cases. -/
theorem computable_parse {X σ : Type} [Primcodable X] [Primcodable σ]
    (a : X → Algebra σ) (z : σ) (hz : ∀ x, (a x).empty = z)
    (h₁ : Computable₂ fun x k => (a x).leaf k)
    (h₂ : Computable₂ fun x (p : σ × σ) => (a x).seq p.1 p.2)
    (h₃ : Computable₂ fun x (p : σ × σ) => (a x).parallel p.1 p.2)
    (ops : X → List Op) (ho : Computable ops) : Computable fun x => (a x).parse (ops x) := by
  let S := X × Op × List σ
  have k : Computable (fun v : S => v.2.1) := Computable.fst.comp Computable.snd
  have s : Computable (fun v : S => v.2.2) := Computable.snd.comp Computable.snd
  have tag := Computable.fst.comp k
  have args := ((Primrec.list_getD z).to_comp.comp s (Computable.const 0)).pair
    ((Primrec.list_getD z).to_comp.comp s (Computable.const 1))
  have drop := Primrec.list_drop.to_comp.comp (Computable.const 2) s
  have seq := Computable.list_cons.comp (h₂.comp Computable.fst args) drop
  have par := Computable.list_cons.comp (h₃.comp Computable.fst args) drop
  have leaf := Computable.list_cons.comp (h₁.comp Computable.fst k) s
  have h4 := Primrec.eq.decide.to_comp.comp tag (Computable.const 4)
  have h5 := Primrec.eq.decide.to_comp.comp tag (Computable.const 5)
  have step : Computable₂ (fun x (p : Op × List σ) => (a x).step p.1 p.2) := by
    simpa only [Algebra.step,hz,Bool.cond_decide] using
      (Computable.cond h4 seq (Computable.cond h5 par leaf)).to₂
  simpa only [Algebra.parse,hz] using (Primrec.list_getD z).to_comp.comp
    (GeneratorSyntax.computable_foldr ho (Computable.const []) step) (Computable.const 0)

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableCheck _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.readRaw_encode _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Total computability of the physical template's exact P192 program file

The numeric assembly carries every compiler site, including its enclosing
recursion scope. Its result is the file of the physical command itself.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code KernelPass.ComputableSyntax GeneratorSyntax

private theorem leftFile_file (c : Cmd) : leftFile (file ltr c) = file ltr (left c) := by
  unfold leftFile left splitRoot
  rw [← lookFile_file]
  congr 1
  apply List.map_congr_left
  intro a _
  cases a with
  | none => exact joinFile_file ..
  | some s => cases s <;> simp [joinFile_file]

private theorem computable_leftFile : Computable leftFile := by
  apply primrec_lookFile.to_comp.comp (Computable.const 0)
  apply computable_options_map
  intro a _
  apply primrec_joinFile.to_comp.comp (Computable.const _)
  cases a with
  | none => exact Computable.const _
  | some s => cases s <;> first | exact Computable.const _ | exact primrec_joinFile.to_comp.comp Computable.id (Computable.const _)

private theorem parallelFile_file (b : BankCode) (i : ℕ) (p q : Cmd) :
    parallelFile b i (file ltr p) (file ltr q) = file ltr (b.parallel i p q) := by
  simp [parallelFile,leftFile_file,joinFile_file,BankCode.parallel]

set_option maxHeartbeats 1800000 in
/-- The complete file of a varying command is computable jointly in the arity
and raw opcode list. The only program-family hypotheses are the leaf emitter
and the cut after a varying bank width. -/
theorem effective_family {X : Type} [Primcodable X] (b : BankCode) (zero : Cmd)
    (leaf : X → Op → Cmd) (A : X → ℕ) (ops : X → List Op) (hA : Computable A) (ho : Computable ops)
    (hs : Effective ltr b.split) (hl : Effective ltr (Function.uncurry leaf)) :
    Effective ltr (fun v => command b zero (fun _ => leaf v) (A v) (ops v)) := by
  let build (v : X) := algebra (A v) (file ltr zero) (fun op => file ltr (leaf v op)) joinFile (parallelFile b)
  let S := Shape × File
  have num : Computable (fun v : X => (build v).parse (ops v)) := by
    apply computable_parse build (Shape.empty,file ltr zero) (fun _ => rfl) ?_ ?_ ?_ ops ho
    · exact ((Shape.primrec_leaf.to_comp.comp (hA.comp Computable.fst) Computable.snd).pair hl).to₂
    · let Y := X × S × S
      have p : Computable (fun v : Y => v.2.1) := Computable.fst.comp Computable.snd
      have q : Computable (fun v : Y => v.2.2) := Computable.snd.comp Computable.snd
      have sp := Computable.fst.comp p
      have sq := Computable.fst.comp q
      have test := Primrec.eq.decide.to_comp.comp (Computable.snd.comp (Computable.fst.comp sq))
        (Computable.fst.comp (Computable.fst.comp sp))
      have emit := primrec_joinFile.to_comp.comp (Computable.snd.comp q) (Computable.snd.comp p)
      apply (Computable.to₂ (f := fun v : Y => (build v.1).seq v.2.1 v.2.2))
      apply ((Shape.primrec_seq.to_comp.comp sp sq).pair (Computable.cond test emit (Computable.const (file ltr zero)))).of_eq
      intro v
      simp only [build,algebra,Bool.cond_decide]
    · let Y := X × S × S
      have p : Computable (fun v : Y => v.2.1) := Computable.fst.comp Computable.snd
      have q : Computable (fun v : Y => v.2.2) := Computable.snd.comp Computable.snd
      have sp := Computable.fst.comp p
      have sq := Computable.fst.comp q
      have cut := hs.comp (Computable.fst.comp (Computable.fst.comp sp))
      have first := primrec_joinFile.to_comp.comp cut (computable_leftFile.comp (Computable.snd.comp p))
      have swapped := primrec_joinFile.to_comp.comp first (Computable.const (file ltr b.swap))
      have second := primrec_joinFile.to_comp.comp (computable_leftFile.comp (Computable.snd.comp q)) (Computable.const (file ltr b.finish))
      exact ((Shape.primrec_parallel.to_comp.comp sp sq).pair (primrec_joinFile.to_comp.comp swapped second)).to₂
  apply (Computable.snd.comp num).of_eq
  intro v
  let cv (p : Shape × Cmd) := (p.1,file ltr p.2)
  have same := parse_map (a := algebra (A v) zero (leaf v) Prog.join b.parallel) (b := build v) cv
    rfl (fun _ => rfl) (fun p q => by dsimp [cv,build,algebra]; split <;> simp [joinFile_file])
    (fun p q => by dsimp [cv,build,algebra]; rw [parallelFile_file]) (ops v)
  exact congrArg Prod.snd same.symm

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeIO
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address-ordered tape input and output of a recursive Walsh template

A nonterminal has complete batches of `W` spectator blocks. The split and
merge tape programs preserve the two layout rulers. Their returned records
are those at the parent ordinals given by `lane` and `unlane`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code PhysicalWalsh PhysicalWalsh.ChildLanes Space

/-- The grid-template header enumerates exactly `groups * inner` scalar
addresses on each lane of a nonterminal node. -/
theorem coords_range (a W : ℕ) (s : Shape) (hs : 0 < s.level) :
    (coords a W).rows s = List.range (groups W s * inner (a+1) s) := by
  have w := Header.grid_width W a s hs
  change (a+1)*(2*(a+1)^(s.level-1)) = grow (a+1) s.level at w
  change List.range (groups W s * (2^((a+1)*(2*(a+1)^(s.level-1)))*s.suff)) = _
  rw [w]
  rfl

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeRouteIO
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed column gate on a compact descriptor and one flat array

The permutation sees a single ordered list of complete records. The Walsh
caller retains its own header and restores the singleton bank on return.
When both column indices coincide the caller simply returns its input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open IntegerMultiplication Code Space PhysicalWalsh

private theorem prep_easy : Easy prep :=
  ((Easy.fst.compose Easy.snd).pair (Easy.snd.compose (Iter.leader []))).pair Easy.fst
private theorem done_easy : Easy done_ := by unfold done_; fun_prop

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the selected family to effective, register-bounded commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code PhysicalWalsh KernelPass KernelPass.ComputableSyntax
open GeneratorSyntax CommonRegisters

/-- An effective fixed-register emitter for the four primitive instructions
extends to an effective fixed-register family of complete physical templates.
Every output command is verified on the particular rows that reach it. -/
theorem compile_family {X : Type} [Primcodable X] (H R : Type) [Codec H] [Codec R]
    (raw : X → Raw) (hr : Computable raw) (leaf : X → Op → Cmd)
    (he : Effective ltr (Function.uncurry leaf)) (L : ℕ) (hl : ∀ x op, Within L (leaf x op)) :
    ∃ (c : X → Cmd) (N : ℕ), Effective ltr c ∧ 0 < N ∧ (∀ x, Within N (c x)) ∧
      ∀ x (I U : Type) (l : Layout U H R) (m : _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Meter U) (u : I → U)
        (f : Ops (raw x).1 l) (G : Guards (raw x).1 l), FitsLayout m l →
        (∀ op, Implements f G m u (Packed.leaf (raw x).1 op) (leaf x op)) →
        Implements f G m u (Packed.decode (raw x).1 (raw x).2) (c x) := by
  obtain ⟨b,ok,hs,n,hn,hcut,hswap,hfinish⟩ := effectiveBankRegisters H R
  let c x := command b .pass (fun _ => leaf x) (raw x).1 (raw x).2
  let N := max n L
  have nN : n ≤ N := le_max_left ..
  have lN : L ≤ N := le_max_right ..
  refine ⟨c,N,effective_family b .pass leaf _ _ (Computable.fst.comp hr) (Computable.snd.comp hr) hs he,
    hn.trans_le nN,fun x => ?_,?_⟩
  · exact command_within (hn.trans_le nN) b .pass (fun _ => leaf x)
      (fun i => RegisterSelect.within_mono nN _ (hcut i)) (RegisterSelect.within_mono nN _ hswap)
      (RegisterSelect.within_mono nN _ hfinish) trivial (fun _ op => RegisterSelect.within_mono lN _ (hl x op)) _ _
  · intro x I U l m u f G fit leaves
    exact command_sound f G u fit b ok .pass (fun _ => leaf x) (empty_sound f G u fit) leaves _

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.leaf_zeroOpcode _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling a named flat XOR command on one row of a routed node packet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorPacket

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile
open CommonRegisters GeneratorSyntax Filter

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (prep)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (done_)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (prep_easy)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (done_easy)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (Scans.atInput)

private theorem assemble {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
    (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) PhysicalWalshNode.Shape.w
      (Header.wire (a+1)) s ≤ arena s)
    (op : Op) (tag : op.1 = 1) (ha : arg op 0 < a+1) (hb : arg op 1 < a+1)
    {before body after : Cmd} (front : Scans before prep) (back : Scans after done_)
    (flatRun : FlatRuns (W := W) scan arena (⟨arg op 0,ha⟩,⟨arg op 1,hb⟩) body) :
    PhysicalWalshCompileChild.LeafRuns hw p scan arena cost op ((before.join (left body)).join after) := by
  let g : Fin (a+1) × Fin (a+1) := (⟨arg op 0,ha⟩,⟨arg op 1,hb⟩)
  dsimp only [PhysicalWalshCompileChild.LeafRuns]
  rw [show Packed.leaf (a+1) op = ⟨1,1,Plan.xor g⟩ by simp [Packed.leaf,tag,ha,hb,g]]
  intro x _
  let vm := spec hw p scan arena cost
  let u (t : vm.Step) := t.val.shape
  let L := work a W
  have room : FitsLayout vm.meter L := PhysicalWalshContext.fitsLayout _ _ _ fit
  let z (t : vm.Step) : XorInput W := ⟨u t,t.property,t.val.batches,x t 0⟩
  let y (t : vm.Step) := xor a g (u t) (x t 0)
  let hdr (t : vm.Step) := L.header (u t)
  let stream (t : vm.Step) (v : Data (u t)) := laneFlat (a+1) W (u t) v
  have storage (t : vm.Step) (v : Data (u t)) : L.store (u t) v = stream t v := by
    change ((coords a W).rows (u t)).map _ = _
    rw [coords_range a W (u t) t.property]; rfl
  have singleton (t : vm.Step) (r : Rows L (u t) 1) :
      packet L (u t) r = (hdr t,[stream t (r 0)]) := by
    rw [← storage t (r 0)]
    rfl
  have headSize (t : vm.Step) : size (hdr t) ≤ vm.meter.arena (u t) := room.header _
  have outSize (t : vm.Step) : size (stream t (y t)) ≤ vm.meter.arena (u t) := by
    rw [← storage]; exact room.row _ _
  have stage := Scans.atInput (m := vm.meter) (u := u) front (fun t => packet L (u t) (x t)) 4
    (fun t => room.packet _ _)
  have routed : Runs body vm.meter 0 u
      (fun t => .fork (send (Header.wire (a+1) (u t))) (send (stream t (x t 0))))
      (fun t => send (stream t (y t))) := Runs.closed (flatRun.on z)
  have parked := routed.left (fun t => send (hdr t)) 1 (fun t => by
    change size (hdr t) ≤ _; have := headSize t; omega)
  have unstage := Scans.atInput (m := vm.meter) (u := u) back (fun t => (stream t (y t),hdr t)) 3
    (fun t => by rw [size_prod]; dsimp only; have := outSize t; have := headSize t; omega)
  have s' : Runs before vm.meter 0 u (fun t => send (packet L (u t) (x t)))
      (fun t => .fork (.fork (send (Header.wire (a+1) (u t))) (send (stream t (x t 0)))) (send (hdr t))) := by
    convert stage using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    rw [singleton]
    rfl
  have e' : Runs after vm.meter 0 u (fun t => .fork (send (stream t (y t))) (send (hdr t)))
      (fun t => send (packet L (u t) (fun _ : Fin 1 => y t))) := by
    convert unstage using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    exact congrArg send (singleton t (fun _ : Fin 1 => y t))
  exact (s'.seq parked).seq e'

/-- The same two fixed scans wrap an entire uniformly generated family of
routers. They retain the routed grid header while the flat permutation runs. -/
theorem compileWith {Z : Type} [Primcodable Z] (c : Z × Raw → Op → Cmd) (he : Effective ltr (Function.uncurry c))
    (R : ℕ) (hr : ∀ raw op, Within R (c raw op)) :
    ∃ (wrap : Z × Raw → Op → Cmd) (M : ℕ), Effective ltr (Function.uncurry wrap) ∧
      (∀ raw op, Within M (wrap raw op)) ∧
      ∀ (z : Z) (a W : ℕ) (hw : 0 < W) (p : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
        (cost : ∀ s, arena s ≤ scan s),
        (∀ s, PhysicalWalshContext.routeArena (coords a W) PhysicalWalshNode.Shape.w
          (Header.wire (a+1)) s ≤ arena s) → ∀ (ops : List Op) (op : Op), op.1 = 1 →
        ∀ (ha : arg op 0 < a+1) (hb : arg op 1 < a+1),
        FlatRuns (W := W) scan arena (⟨_,ha⟩,⟨_,hb⟩) (c (z,a+1,ops) op) →
        PhysicalWalshCompileChild.LeafRuns hw p scan arena cost op (wrap (z,a+1,ops) op) := by
  obtain ⟨pre,front⟩ := exists_scanner prep_easy
  obtain ⟨post,back⟩ := exists_scanner done_easy
  obtain ⟨M,hm,hmR,hb,he'⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop R).and
    ((RegisterSelect.within_eventually pre).and (RegisterSelect.within_eventually post)))).exists
  refine ⟨fun raw op => (pre.join (left (c raw op))).join post,M,
    ((effective_const ltr pre).join (KernelEffectiveFamily.effective_left he)).join (effective_const ltr post),
    fun raw op => ⟨⟨hb,KernelEffectiveFamily.within_left hm (RegisterSelect.within_mono hmR _ (hr raw op))⟩,he'⟩,?_⟩
  intro z a W hw p scan arena cost fit ops op tag ha hb flatRun
  exact assemble hw p scan arena cost fit op tag ha hb front back flatRun

end PhysicalWalshCompileXorPacket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileDispatchPlans
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the normalized Walsh successor kernel on its reached lanes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext GeneratorSyntax CommonRegisters

/-- A total file generator compiles the entire raw prefix plan on a fixed
register bank. Its only realization premise is the named off-diagonal XOR
on the ordered flat stream returned by the address permutation. -/
theorem plansWith {Z : Type} [Primcodable Z] (flat : Z × Raw → Op → Cmd) (effective : Effective ltr (Function.uncurry flat))
    (N : ℕ) (within : ∀ r op, Within N (flat r op)) :
    ∃ (emit : Z × Raw → Cmd) (R d : ℕ), Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧
      (∀ raw, Within R (emit raw)) ∧
      ∀ (z : Z) (a W : ℕ) (ops : List Op) (hw : 0<W) (p : Plan (a+1) W W),
        Packed.decode (a+1) ops = ⟨W,W,p⟩ →
        ∀ (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
          (∀ s, allowance (a+1) d s ≤ arena s) →
          (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) s ≤ arena s) →
          XorRuns (fun r => flat (z,r)) a W ops scan arena → Body hw p scan arena cost (emit (z,a+1,ops)) := by
  obtain ⟨wrap,Rw,ew,rw,runWrap⟩ := PhysicalWalshCompileXorPacket.compileWith flat effective N within
  obtain ⟨leaf,Rl,d,el,hd,rl,runLeaf⟩ := compileWith_q684 wrap Rw ew rw
  obtain ⟨emit,R,ee,hR,reg,verified⟩ :=
    compile_family (PhysicalWalshGrid.Header × Header.Wire) (List Dusk.Pair)
      (Prod.snd : Z × Raw → Raw) Computable.snd leaf el Rl rl
  refine ⟨emit,R,d,ee,hR,hd,reg,?_⟩
  intro z a W ops hw p decode scan arena cost cap fit routes
  let vm := spec hw p scan arena cost
  let u (t : vm.Step) := t.val.shape
  let L := coords a W
  let w := PhysicalWalshNode.Shape.w
  let desc := Header.wire (a+1)
  let xc := PhysicalWalshNode.xor a
  let cc := fun axis s => run hw p (descend (a+1) W axis s)
  let xr := fun (_ : Fin (a+1) × Fin (a+1)) (s : PhysicalWalshNode.Shape) (_ : Data s) => True
  let cr := fun axis s => Good hw p (descend (a+1) W axis s)
  let f := routeOps L w desc xc cc
  let G : Guards (a+1) (work a W) := routeGuards L w desc xr cr
  let src (t : vm.Step) := lane (a+1) W (u t) t.val.row
  have leaves := runLeaf z a W ops (congrArg Packed.i decode) hw p scan arena cost cap fit
    (fun op tag ha hb ne => runWrap z a W hw p scan arena cost fit ops op tag ha hb
      (routes op tag ha hb ne))
  have body : Implements f G vm.meter u (Packed.decode (a+1) ops) (emit (z,a+1,ops)) :=
    verified (z,a+1,ops) vm.Step PhysicalWalshNode.Shape (work a W) vm.meter u f G
      (fitsLayout L w desc fit) leaves
  rw [decode] at body
  have eligible (t : vm.Step) : Ready f G p (u t) (src t) :=
    (routeReady_iff L w desc xc cc xr cr p (u t) (src t)).mpr
      (good_step hw p t.property t.val.representable)
  have result (t : vm.Step) : f.applyPlan p (u t) (src t) = (nodeOps hw p).applyPlan p (u t) (src t) :=
    routeApply_eq L w desc xc cc p (u t) (src t)
  have h := body src eligible
  change Runs (emit (z,a+1,ops)) vm.meter p.calls u
    (fun t => send (packet (work a W) (u t) (src t)))
    (fun t => send (packet (work a W) (u t) (f.applyPlan p (u t) (src t)))) at h
  change Runs (emit (z,a+1,ops)) vm.meter p.calls u
    (fun t => send (packet (work a W) (u t) (src t)))
    (fun t => send (packet (work a W) (u t) ((nodeOps hw p).applyPlan p (u t) (src t))))
  simpa only [result] using h

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterfly
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-precision direct Walsh butterfly

The odd selected address bit is treated by addition and subtraction on paired
records, followed by multiplication by a dyadic approximation to `1 / √2`.
The guard on the input is the full allowance at an internal layer boundary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

/-- Signed record addition agrees exactly with complex addition or subtraction
when the scaled exact answer lies strictly inside the signed representation. -/
theorem butterflySum_value {p w : ℕ} (negative : Bool) (x y : Dusk.Grain w)
    (h : ‖butterflySum negative (Grid.meaning p w x) (Grid.meaning p w y)‖ *
      (2 : ℝ)^p < 2^w) :
    Grid.meaning p w (butterflySum negative x y) =
      butterflySum negative (Grid.meaning p w x) (Grid.meaning p w y) := by
  let c := butterflySum negative (Grid.aspect x) (Grid.aspect y)
  have hval : Grid.toC c / (2 : ℂ)^p =
      butterflySum negative (Grid.meaning p w x) (Grid.meaning p w y) := by
    cases negative <;> simp [c, butterflySum, Grid.meaning, sub_div, add_div]
  have hrep : Grid.wrapMap w c = butterflySum negative x y := by
    cases negative <;> simp [c, butterflySum]
  rw [← hval, ← hrep, Grid.meaning, Grid.recovers c]
  apply Grid.short _ (Grid.into _)
  rw [← hval, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
    div_mul_cancel₀ _ (by positivity)] at h
  exact h

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridQuantization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantizing rational complex coefficients for the signed P192 record format

The source of a table entry is a pair of rationals, so component quantization is
executable even for a table prepared by a sequence approximation to a root of unity.
The separate comparison with the target coefficient accounts for that approximation.
For the final convolution scale, an encoded integer square-root program constructs
the signed record directly and incurs polynomial setup cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

theorem meaning_encodeNumerator {w a : ℕ} (p : ℕ) (ha : a < 2 ^ w) :
    Grid.meaning p w (encodeNumerator w a) = (a : ℂ) / 2 ^ p := by
  have hf : Grid.focus w (⟨a, 0⟩ : Grid.Cell) := by
    constructor
    · change |(a : ℤ)| < (2 : ℤ) ^ w
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast ha
    · change |(0 : ℤ)| < (2 : ℤ) ^ w
      rw [abs_zero]
      positivity
  rw [Grid.meaning, encodeNumerator, Grid.recovers _ hf]
  simp [Grid.toC]


open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionInvSqrtWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Downward-rounded reciprocal square roots on the integer multiplier's grid

For a positive axis length `a`, divide the integer square-root numerator at
fractional precision `p` by `a`. Both divisions round down, so the result is
exactly the floor of the target scaled by `2^p`. The setup program uses the
same binary words as the P192 square-root and Euclidean-division routines.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Absolute error below one unit in the last place on the reciprocal grid. -/
theorem invSqrtNumerator_error {a : ℕ} (ha : 0 < a) (p : ℕ) :
    |(invSqrtNumerator a p : ℝ) / (2 : ℝ)^p - (Real.sqrt a)⁻¹| < 1 / (2 : ℝ)^p := by
  have hp : 0 < (2 : ℝ)^p := by positivity
  obtain ⟨hl, hu⟩ := invSqrtNumerator_interval ha p
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).2 hl)), neg_sub, sub_lt_iff_lt_add,
    ← add_div, lt_div_iff₀ hp]
  linarith

theorem invSqrtRecord_error {a p w : ℕ} (ha : 0 < a) (hw : p + 1 ≤ w) :
    ‖Grid.meaning p w (invSqrtRecord p w a) - ((Real.sqrt a)⁻¹ : ℝ)‖ < 1 / (2 : ℝ)^p := by
  rw [invSqrtRecord, meaning_encodeNumerator p (invSqrtNumerator_fits a hw)]
  have hc : ((invSqrtNumerator a p : ℝ) / 2 ^ p : ℝ) =
      ((invSqrtNumerator a p : ℂ) / 2 ^ p : ℂ) := by push_cast; rfl
  rw [← hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact invSqrtNumerator_error ha p

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyLayer
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One normalized Walsh bit with a computed binary scaling constant -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

variable (ι : Type*) [Fintype ι]

theorem butterflyCoefficient_error (k : ℕ) :
    ‖value k (butterflyCoefficient k) - (SynchronizedPair.w : ℂ)‖ ≤ 1 / (2 : ℝ)^(70*k) := by
  have h := invSqrtRecord_error (p := fractionBits k) (w := componentBits k) (by decide : 0 < 2)
    (by unfold fractionBits componentBits; omega)
  apply h.le.trans
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by unfold fractionBits; omega)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIdeal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal action and Euclidean gain of a complete physical Walsh node

A node preserves both spectator fields. Its active field has even bit width
at every recursion level, including level zero. In packed physical order
the normalized matrix on that field is the rational paired-column kernel.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open Matrix Kronecker PhysicalWalshNode KernelPass SynchronizedPadding

noncomputable section

theorem activeRow_at (k suffix : ℕ) (hs : 0 < suffix) (x : ℕ → ℂ) (g : ℕ) (b : Fin suffix)
    (j : Fin (2^k)) :
    activeRow k suffix x ((g*2^k+j.val)*suffix+b.val) =
      ∑ i : Fin (2^k), BoxFin.flatWalsh Finset.univ j i * x ((g*2^k+i.val)*suffix+b.val) := by
  let m := 2^k
  have hpos : 0 < m := by unfold m; positivity
  let n := (g*m+j.val)*suffix+b.val
  have nd : n / suffix = g*m+j.val := by
    unfold n
    rw [Nat.mul_comm _ suffix,Nat.mul_add_div hs,Nat.div_eq_of_lt b.isLt,Nat.add_zero]
  have nr : n % suffix = b.val := by
    unfold n
    rw [Nat.mul_comm _ suffix,Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]
  have major : n/suffix/m = g := by
    rw [nd,Nat.mul_comm _ m,Nat.mul_add_div hpos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have minor : (⟨(n/suffix)%m,Nat.mod_lt _ hpos⟩ : Fin m) = j := Fin.ext (by
    change (n/suffix)%m = j.val
    rw [nd,Nat.mul_comm _ m,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt])
  change ∑ i : Fin (2^k), BoxFin.flatWalsh Finset.univ (⟨(n/suffix)%m,_⟩ : Fin m) i *
    x ((n/suffix/m*m+i.val)*suffix+n%suffix) = _
  rw [minor,major,nr]

theorem ordinalIdeal (A : ℕ) (s : Shape) (x : ℕ → ℂ) (g : Fin s.pref) (b : Fin s.suff)
    (j : Address A s) :
    idealRow A s x ((g.val*2^grow A s.level+j.val)*s.suff+b.val) =
      ∑ i : Address A s, BoxFin.flatWalsh Finset.univ j i *
        x ((g.val*2^grow A s.level+i.val)*s.suff+b.val) :=
  activeRow_at _ _ s.suff_pos x g.val b j

theorem idealRow_isometry (A : ℕ) (s : Shape) (x : ℕ → ℂ) :
    WithLp.toLp 2 (fun i : Fin (count A s) => idealRow A s x i.val) =
      nodeIsometry A s (WithLp.toLp 2 (fun i => x i.val)) := by
  ext i
  obtain ⟨⟨⟨g,b⟩,j⟩,rfl⟩ := (ordinal A s).surjective i
  have eval (j : Address A s) : ((ordinal A s) ((g,b),j)).val =
      (g.val*2^grow A s.level+j.val)*s.suff+b.val := by
    change (b.val + s.suff*j.val) + (2^grow A s.level*s.suff)*g.val = _
    ring
  change idealRow A s x _ = ((block A s).submatrix (ordinal A s).symm (ordinal A s).symm *ᵥ
    (fun i => x i.val)) _
  rw [eval, ordinalIdeal, submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm, block, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp [kroneckerMap_apply, one_apply, ite_mul, eval]

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates of a physical nonterminal Walsh node -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open KernelPass PhysicalWalshNode

theorem chart_symm_val (a W : ℕ) (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    ((chart a W s hl hd).symm ((g,b,t),u)).val = rowPos a s (g.val*W+b.val) u t := by
  change (t.val + s.suff * (KernelScaleLayout.rank u).val) +
    (axisSize a s*s.suff)*(b.val+W*g.val) = _
  unfold rowPos; ring

theorem laneChart_symm_val (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (g : Fin (groups W s)) (t : Fin s.suff) (u : NodeAddress a s) :
    ((laneChart a W s hl).symm ((g,t),u)).val = rowPos a s g u t := by
  change (t.val+s.suff*(KernelScaleLayout.rank u).val)+(axisSize a s*s.suff)*g.val = _
  unfold rowPos; ring

theorem rowPos_local_lt (a : ℕ) (s : Shape) (hl : 0 < s.level)
    (u : NodeAddress a s) (t : Fin s.suff) : rowPos a s 0 u t < PhysicalWalshNode.inner (a+1) s := by
  have h := (finProdFinEquiv ((KernelScaleLayout.rank u),t)).isLt
  change t.val+s.suff*(KernelScaleLayout.rank u).val < axisSize a s*s.suff at h
  rw [inner_eq a s hl]
  simpa [rowPos, Nat.add_comm, Nat.mul_comm] using h

theorem rowPos_block (a : ℕ) (s : Shape) (hl : 0 < s.level)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t = g*PhysicalWalshNode.inner (a+1) s + rowPos a s 0 u t := by
  rw [inner_eq a s hl]; unfold rowPos; ring

theorem rowPos_div (a : ℕ) (s : Shape) (hl : 0 < s.level)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t / PhysicalWalshNode.inner (a+1) s = g := by
  have p : 0 < PhysicalWalshNode.inner (a+1) s := Nat.mul_pos (by positivity) s.suff_pos
  rw [rowPos_block a s hl g, Nat.mul_comm g, Nat.mul_add_div p,
    Nat.div_eq_of_lt (rowPos_local_lt a s hl u t), Nat.add_zero]

theorem rowPos_mod (a : ℕ) (s : Shape) (hl : 0 < s.level)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t % PhysicalWalshNode.inner (a+1) s = rowPos a s 0 u t := by
  rw [rowPos_block a s hl g, Nat.mul_comm g, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (rowPos_local_lt a s hl u t)]

theorem unlane_chart (a W : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : Fin W → Data s)
    (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    unlane (a+1) hW s x ((chart a W s hl hd).symm ((g,b,t),u)) = x b (rowPos a s g u t) := by
  rw [unlane, chart_symm_val]
  apply congrArg₂ x
  · apply Fin.ext
    change (rowPos a s (g.val*W+b.val) u t / PhysicalWalshNode.inner (a+1) s) % W = b.val
    rw [rowPos_div a s hl, Nat.mul_comm g.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  · rw [rowPos_div a s hl, rowPos_mod a s hl, Nat.mul_comm g.val W, Nat.mul_add_div hW,
      Nat.div_eq_of_lt b.isLt, Nat.add_zero, rowPos_block a s hl g.val]

theorem rowPos_suffix (a : ℕ) (s : Shape) (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t % s.suff = t.val ∧
      rowPos a s g u t / s.suff = g*axisSize a s + (KernelScaleLayout.rank u).val := by
  unfold rowPos
  rw [Nat.mul_comm _ s.suff, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt, Nat.mul_add_div s.suff_pos,
    Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem coord_rowPos (a W : ℕ) (s : Shape) (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    (coords a W).coord s (rowPos a s g u t) = u := by
  change KernelScaleLayout.address a _ ((rowPos a s g u t / s.suff) % axisSize a s) = u
  rw [(rowPos_suffix a s g u t).2, Nat.mul_comm g, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (KernelScaleLayout.rank u).isLt, KernelScaleLayout.address_rank]

theorem xorIndex_rowPos (a : ℕ) (gate : Fin (a+1) × Fin (a+1)) (s : Shape)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    xorIndex a gate s (rowPos a s g u t) =
      rowPos a s g (xorColumn gate ∘ u) t := by
  have h := coord_rowPos a 1 s g u t
  change KernelScaleLayout.coord a _ _ _ = u at h
  have pos : 0 < axisSize a s := by unfold axisSize; positivity
  change ((rowPos a s g u t / s.suff / axisSize a s * axisSize a s +
      (KernelScaleLayout.rank (xorColumn gate ∘ _)).val)*s.suff+rowPos a s g u t % s.suff) = _
  rw [h, (rowPos_suffix a s g u t).1, (rowPos_suffix a s g u t).2, Nat.mul_comm g,
    Nat.mul_add_div pos, Nat.div_eq_of_lt (KernelScaleLayout.rank u).isLt, Nat.add_zero]
  rfl

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridMixNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accuracy and headroom of the physical mix on a finite row of records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication PhysicalWalsh KernelPass KernelPassMix Finset
open scoped BigOperators

variable {a i o : ℕ} {U F J : Type} [Fintype J]

theorem row_sums_le (c : Fin o → Fin i → Coefficient) (b : Fin o) :
    (∑ j, ‖(value (c b j) : ℂ)‖) ≤ (mixGain c : ℝ) := by
  calc
    _ ≤ ∑ j, ((c b j).1.natAbs : ℝ) := sum_le_sum fun j _ => by
      rw [value]
      push_cast
      simp only [norm_div, Complex.norm_intCast, norm_pow, Complex.norm_ofNat]
      rw [div_le_iff₀ (by positivity)]
      simpa using le_mul_of_one_le_right (abs_nonneg ((c b j).1 : ℝ))
        (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) : 1 ≤ (2:ℝ)^(c b j).2)
    _ ≤ _ := by
      exact_mod_cast (Finset.single_le_sum (f := fun b => ∑ j, (c b j).1.natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))

theorem idealMixRow_gain (c : Fin o → Fin i → Coefficient) (v : Fin i → EuclideanSpace ℂ J)
    (M : ℝ) (hM : 0 ≤ M) (hv : ∀ j, ‖v j‖ ≤ M) (b : Fin o) :
    ‖idealMixRow c v b‖ ≤ mixGain c * M := by
  calc
    _ ≤ ∑ j, ‖(value (c b j) : ℂ) • v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖(value (c b j) : ℂ)‖ * M := sum_le_sum fun j _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row_sums_le c b) hM

variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

private theorem entry_room (c : Fin o → Fin i → Coefficient) (p k : ℕ)
    (x : Fin i → Dusk.Grain k) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ j, ‖Grid.meaning p k (x j)‖ ≤ M) (hw : (mixGain c : ℝ)*M*2^p < 2^k) (b : Fin o) :
    ‖Grid.toC (accum (c b) (Grid.aspect ∘ x)) / (2 : ℂ)^denom (c b)‖ < (2:ℝ)^k := by
  have e := accum_meaning (c b) p k x
  have h : ‖∑ j, (value (c b j) : ℂ) * Grid.meaning p k (x j)‖ ≤ mixGain c*M := by
    calc
      _ ≤ ∑ j, ‖(value (c b j) : ℂ) * Grid.meaning p k (x j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖(value (c b j) : ℂ)‖ * M := sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row_sums_le c b) hM
  rw [← e, norm_div, norm_pow, Complex.norm_ofNat] at h
  exact ((div_le_iff₀ (by positivity)).mp h).trans_lt hw

/-- The decoded pointwise input bound enforces the actual compiler guard. -/
theorem mixFits_of_pointwise (c : Fin o → Fin i → Coefficient) (p : ℕ)
    (u : U) (x : Rows (layout L w) u i) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ z ∈ L.rows u, ∀ j, ‖Grid.meaning p (w u) (x j z)‖ ≤ M)
    (hw : (mixGain c : ℝ)*M*2^p < 2^(w u)) : mixFits L w c u x := by
  intro z hz b
  exact divA_fits _ _ _ (entry_room c p (w u) (fun j => x j z) M hM (hx z hz) hw b)

/-- A cover of the stored addresses transfers input row norms to the guard. -/
theorem mixFits_of_rows (c : Fin o → Fin i → Coefficient) (p : ℕ)
    (u : U) (select : J → F) (cover : ∀ z ∈ L.rows u, ∃ j, select j = z)
    (x : Rows (layout L w) u i) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ j, ‖decodeRow L w p u select (x j)‖ ≤ M)
    (hw : (mixGain c : ℝ)*M*2^p < 2^(w u)) : mixFits L w c u x := by
  apply mixFits_of_pointwise L w c p u x M hM _ hw
  intro z hz j
  obtain ⟨t,rfl⟩ := cover z hz
  exact (PiLp.norm_apply_le (decodeRow L w p u select (x j)) t).trans (hx j)

theorem mix_row_round (c : Fin o → Fin i → Coefficient) (p : ℕ)
    (u : U) (select : J → F) (x : Rows (layout L w) u i) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ j, ‖decodeRow L w p u select (x j)‖ ≤ M)
    (hw : (mixGain c : ℝ)*M*2^p < 2^(w u)) (b : Fin o) :
    ‖decodeRow L w p u select (mix L w c u x b) -
      idealMixRow c (fun j => decodeRow L w p u select (x j)) b‖ ≤
      Real.sqrt (Fintype.card J) * ((2:ℝ)/2^p) := by
  apply euclidean_norm_le_of_coordinates _ (by positivity)
  intro t
  have he := round_error p _ (w u) _ (entry_room c p (w u) (fun j => x j (select t)) M hM
    (fun j => (PiLp.norm_apply_le (decodeRow L w p u select (x j)) t).trans (hx j)) hw b)
  rw [accum_meaning] at he
  simpa [decodeRow, idealMixRow, mix, rounded, PiLp.sub_apply] using he

/-- One physical mix step propagates the maximal input lane error and adds
one complex fixed-point truncation per selected record. -/
theorem mix_row_error (c : Fin o → Fin i → Coefficient) (p : ℕ)
    (u : U) (select : J → F) (x : Rows (layout L w) u i) (v : Fin i → EuclideanSpace ℂ J)
    (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hx : ∀ j, ‖decodeRow L w p u select (x j)‖ ≤ M)
    (herr : ∀ j, ‖decodeRow L w p u select (x j) - v j‖ ≤ E)
    (hw : (mixGain c : ℝ)*M*2^p < 2^(w u)) (b : Fin o) :
    ‖decodeRow L w p u select (mix L w c u x b) - idealMixRow c v b‖ ≤
      Real.sqrt (Fintype.card J) * ((2:ℝ)/2^p) + mixGain c*E := by
  let z := fun j => decodeRow L w p u select (x j)
  have hs : idealMixRow c z b - idealMixRow c v b = idealMixRow c (fun j => z j-v j) b := by
    simp only [idealMixRow, smul_sub, sum_sub_distrib]
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (idealMixRow c z b) _
    _ ≤ _ := add_le_add (mix_row_round L w c p u select x M hM hx hw b)
      (hs ▸ idealMixRow_gain c _ E hE herr b)

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guarded forward-error propagation through an arbitrary physical plan

The two operations interpret exactly the same syntax on record rows and ideal
rows. Serial evaluation checks the next guard on the actual rounded bank.
Parallel evaluation splits and concatenates banks in the compiler's order.
The factor depends only on the frozen template and its primitive gains.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open KernelPass

variable {A : ℕ} {U H R H' R' : Type}
variable {l : Layout U H R} {v : Layout U H' R'}

theorem numericalFactor_pos (cost : LeafFactor A) {i o} (p : Plan A i o) :
    0 < numericalFactor cost p := by
  induction p with
  | mix | xor | scale | child => exact Nat.zero_lt_succ _
  | seq _ _ hp _ => exact Nat.mul_pos hp (Nat.zero_lt_succ _)
  | parallel _ _ hp _ => exact hp.trans_le (le_max_left _ _)

variable (f : Ops A l) (g : Ops A v) (guards : Guards A l) (u : U)
    (rowSize : v.Row u → ℝ) (gap : l.Row u → v.Row u → ℝ)

/-- Local bounds at the leaves suffice for every reached record bank and
every output lane of the physical plan, including nested parallel branches. -/
theorem planNumericalStep (cost : LeafFactor A) {cap δ : ℝ} (hδ : 0 ≤ δ)
    (leaves : ∀ {i o} (p : Plan A i o), isLeaf p = true →
      NumericalStep f g guards u rowSize gap p (numericalFactor cost p) cap δ)
    {i o} (p : Plan A i o) :
    NumericalStep f g guards u rowSize gap p (numericalFactor cost p) cap δ := by
  induction p with
  | mix c => exact leaves _ rfl
  | xor c => exact leaves _ rfl
  | scale q t c => exact leaves _ rfl
  | child a => exact leaves _ rfl
  | seq p q ihp ihq =>
    intro x y B e hB he capBound bank
    let P : ℝ := numericalFactor cost p
    let Q : ℝ := numericalFactor cost q
    have hp : 1 ≤ P := by
      dsimp only [P]
      exact_mod_cast (show 1 ≤ numericalFactor cost p from numericalFactor_pos cost p)
    have hq : 1 ≤ Q := by
      dsimp only [Q]
      exact_mod_cast (show 1 ≤ numericalFactor cost q from numericalFactor_pos cost q)
    have pf : (numericalFactor cost (.seq p q) : ℝ) = P*(Q+1) := by simp [P,Q,numericalFactor]
    rw [pf] at capBound ⊢
    have ht : 0 ≤ B + e + δ := by linarith
    have hfac : Q ≤ P*(Q+1) := by nlinarith
    obtain ⟨rq,bq⟩ := ihq x y B e hB he ((mul_le_mul_of_nonneg_right hfac ht).trans capBound) bank
    have hnew : P*(Q*B + Q*(e+δ) + δ) ≤ cap := by
      calc
        _ ≤ P*((Q+1)*(B+e+δ)) := by gcongr; nlinarith
        _ = _ := (mul_assoc ..).symm
        _ ≤ _ := capBound
    obtain ⟨rp,bp⟩ := ihp _ _ _ _ (mul_nonneg (by linarith : 0 ≤ Q) hB)
      (mul_nonneg (by linarith : 0 ≤ Q) (by linarith : 0 ≤ e+δ)) hnew bq
    refine ⟨⟨rq,rp⟩,fun j => ⟨(bp j).1.trans ?_,(bp j).2.trans ?_⟩⟩
    · change P*(Q*B) ≤ P*(Q+1)*B
      rw [mul_assoc]
      gcongr
      nlinarith
    · change P*(Q*(e+δ)+δ) ≤ P*(Q+1)*(e+δ)
      rw [mul_assoc]
      gcongr
      nlinarith
  | @parallel i j o b p q ihp ihq =>
    intro x y B e hB he capBound bank
    let K : ℝ := numericalFactor cost (.parallel p q)
    have hp : (numericalFactor cost p : ℝ) ≤ K := by
      dsimp only [K,numericalFactor]
      exact_mod_cast (le_max_left (numericalFactor cost p) (numericalFactor cost q))
    have hq : (numericalFactor cost q : ℝ) ≤ K := by
      dsimp only [K,numericalFactor]
      exact_mod_cast (le_max_right (numericalFactor cost p) (numericalFactor cost q))
    have ht : 0 ≤ B + e + δ := by linarith
    obtain ⟨rp,bp⟩ := ihp (fun t => x (t.castAdd j)) (fun t => y (t.castAdd j)) B e hB he
      ((mul_le_mul_of_nonneg_right hp ht).trans capBound) (fun t => bank _)
    obtain ⟨rq,bq⟩ := ihq (fun t => x (t.natAdd i)) (fun t => y (t.natAdd i)) B e hB he
      ((mul_le_mul_of_nonneg_right hq ht).trans capBound) (fun t => bank _)
    refine ⟨⟨rp,rq⟩,Fin.addCases (fun t => ?_) (fun t => ?_)⟩
    · simp only [Ops.applyPlan, Fin.append_left]
      exact ⟨(bp t).1.trans (mul_le_mul_of_nonneg_right hp hB),
        (bp t).2.trans (mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ e+δ))⟩
    · simp only [Ops.applyPlan, Fin.append_right]
      exact ⟨(bq t).1.trans (mul_le_mul_of_nonneg_right hq hB),
        (bq t).2.trans (mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ e+δ))⟩

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ideal row operations corresponding to the recursive evaluator

Each row is a physical ordinal function. Only its finite initial range belongs
to a packet. The numerical norm below reads exactly that range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

/-- The physical storage enumerates every finite ordinal of a lane exactly once. -/
theorem coords_rows {a W : ℕ} (s : Shape) (hl : 0 < s.level) :
    (coords a W).rows s = List.range (laneCount a W s) := by
  have he : (a+1)*(2*((a+1)^(s.level-1))) = grow (a+1) s.level := by
    rw [grow,Nat.mul_left_comm,← pow_succ',Nat.sub_add_cancel hl]
  change List.range (groups W s * (2^_ * s.suff)) = _
  rw [he]
  rfl

theorem atWidth_idealMix (a W : ℕ) (s : Shape) {i o}
    (child : Fin (a+1) → Shape → IdealRow → IdealRow)
    (c : Fin o → Fin i → Coefficient) (x : Rows idealLayout s i) (b : Fin o) :
    atWidth (laneCount a W s) ((idealOps a W child).mix c s x b) =
      idealMixRow c (fun j => atWidth (laneCount a W s) (x j)) b := by
  ext t
  simp [idealOps,atWidth,idealMixRow,smul_eq_mul]

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshUnlane
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reassembling exact Walsh row banks in physical tape order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open KernelPass PhysicalWalshNode
noncomputable section

theorem idealLane_chart (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (x : IdealRow) (g : ℕ) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    idealLane (a+1) W s x b (rowPos a s g u t) = x (rowPos a s (g*W+b.val) u t) := by
  rw [idealLane, rowPos_div a s hl, rowPos_mod a s hl, rowPos_block a s hl (g*W+b.val)]

theorem idealUnlane_chart (a W : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : Fin W → IdealRow)
    (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    idealUnlane (a+1) hW s x ((chart a W s hl hd).symm ((g,b,t),u)) = x b (rowPos a s g u t) := by
  rw [idealUnlane, chart_symm_val]
  apply congrArg₂ x
  · apply Fin.ext
    change (rowPos a s (g.val*W+b.val) u t / PhysicalWalshNode.inner (a+1) s) % W = b.val
    rw [rowPos_div a s hl, Nat.mul_comm g.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  · rw [rowPos_div a s hl, rowPos_mod a s hl, Nat.mul_comm g.val W, Nat.mul_add_div hW,
      Nat.div_eq_of_lt b.isLt, Nat.add_zero, rowPos_block a s hl g.val]

theorem idealRow_rowPos (a : ℕ) (s : Shape) (hl : 0 < s.level) (x : IdealRow)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    idealRow (a+1) s x (rowPos a s g z t) =
      ∑ u : NodeAddress a s, BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
        (KernelScaleLayout.rank u) * x (rowPos a s g u t) := by
  have width : grow (a+1) s.level = (a+1)*(2*(a+1)^(s.level-1)) := by
    unfold grow
    nth_rw 1 [← Nat.sub_add_cancel hl]
    rw [pow_succ]
    ring
  unfold idealRow
  rw [width]
  rw [rowPos, activeRow_at _ s.suff s.suff_pos]
  rw [← (KernelScaleLayout.addressEquiv a ((a+1)^(s.level-1))).symm.sum_comp]
  rfl

/-- A bank implementing the exact active-fiber Walsh matrix, once reassembled,
computes exactly the full node on every retained physical address. -/
theorem reassemble (a W : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : IdealRow) (bank : Fin W → IdealRow)
    (fiber : ∀ (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (z : NodeAddress a s),
      bank b (rowPos a s g.val z t) =
        ∑ u : NodeAddress a s, BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
          (KernelScaleLayout.rank u) * idealLane (a+1) W s x b (rowPos a s g.val u t)) :
    atWidth (count (a+1) s) (idealUnlane (a+1) hW s bank) =
      atWidth (count (a+1) s) (idealRow (a+1) s x) := by
  ext n
  obtain ⟨⟨⟨g,b,t⟩,z⟩,rfl⟩ := (chart a W s hl hd).symm.surjective n
  change idealUnlane (a+1) hW s bank ((chart a W s hl hd).symm ((g,b,t),z)) =
    idealRow (a+1) s x ((chart a W s hl hd).symm ((g,b,t),z))
  rw [idealUnlane_chart, fiber, chart_symm_val, idealRow_rowPos _ _ hl]
  simp only [idealLane_chart a W s hl]

/-- The complete ideal node propagates any finite-prefix input perturbation
with gain one in the decoded Euclidean norm. -/
theorem idealRow_distance (A : ℕ) (s : Shape) (x y : IdealRow) :
    ‖atWidth (count A s) (idealRow A s x) - atWidth (count A s) (idealRow A s y)‖ =
      ‖atWidth (count A s) x - atWidth (count A s) y‖ := by
  rw [show atWidth (count A s) (idealRow A s x) = nodeIsometry A s (atWidth (count A s) x)
    from idealRow_isometry A s x, show atWidth (count A s) (idealRow A s y) =
      nodeIsometry A s (atWidth (count A s) y) from idealRow_isometry A s y, ← map_sub]
  exact (nodeIsometry A s).norm_map _

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshLaneNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean norms of the physical split and reassembled Walsh banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open PhysicalWalshNode

private theorem regroup_pos {G B T U L : Type*} (e : L ≃ (G × T) × U) (g : G) (b : B) (t : T) (u : U) :
    (regroup e).symm (b,e.symm ((g,t),u)) = ((g,b,t),u) := by
  change (((e (e.symm ((g,t),u))).1.1,b,(e (e.symm ((g,t),u))).1.2),(e (e.symm ((g,t),u))).2) = _
  rw [e.apply_symm_apply]

private theorem bankChart_pos (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    (bankChart a W s hl hd).symm (b,(laneChart a W s hl).symm ((g,t),u)) =
      (chart a W s hl hd).symm ((g,b,t),u) := by
  exact congrArg (chart a W s hl hd).symm (regroup_pos (laneChart a W s hl) g b t u)

private theorem squared_lanes (a W : ℕ) (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (x : EuclideanSpace ℂ (Fin (count (a+1) s))) (y : Fin W → EuclideanSpace ℂ (Fin (laneCount a W s)))
    (eqn : ∀ b i, x ((bankChart a W s hl hd).symm (b,i)) = y b i) :
    ‖x‖^2 = ∑ b, ‖y b‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← (bankChart a W s hl hd).symm.sum_comp, Fintype.sum_prod_type]
  simp only [eqn]

/-- The Euclidean norm of any single physical lane is at most that of the
complete input row, for arbitrary complex values at the physical ordinals. -/
theorem idealLane_norm_le (a W : ℕ) (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (x : IdealRow) (b : Fin W) :
    ‖atWidth (laneCount a W s) (idealLane (a+1) W s x b)‖ ≤ ‖atWidth (count (a+1) s) x‖ := by
  let y (l : Fin W) := atWidth (laneCount a W s) (idealLane (a+1) W s x l)
  have cut := squared_lanes a W s hl hd (atWidth (count (a+1) s) x) y (by
    intro l i
    obtain ⟨⟨⟨g,t⟩,u⟩,rfl⟩ := (laneChart a W s hl).symm.surjective i
    rw [bankChart_pos]
    change x ((chart a W s hl hd).symm ((g,l,t),u)) =
      idealLane (a+1) W s x l ((laneChart a W s hl).symm ((g,t),u))
    rw [chart_symm_val, laneChart_symm_val, idealLane_chart a W s hl])
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [cut]
  exact Finset.single_le_sum (fun l _ => sq_nonneg ‖y l‖) (Finset.mem_univ b)

/-- The squared error after reassembly is exactly the sum of the squared
lane errors in the signed-record and ideal layouts. -/
theorem unlane_gap_sq (a W p : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : Fin W → Data s) (y : Fin W → IdealRow) :
    ‖atWidth (count (a+1) s) (meaningRow p (unlane (a+1) hW s x)) -
      atWidth (count (a+1) s) (idealUnlane (a+1) hW s y)‖^2 =
      ∑ b, (laneGap a W p s (x b) (y b))^2 := by
  apply squared_lanes a W s hl hd _ (fun b =>
    atWidth (laneCount a W s) (meaningRow p (x b)) - atWidth (laneCount a W s) (y b))
  intro b i
  obtain ⟨⟨⟨g,t⟩,u⟩,rfl⟩ := (laneChart a W s hl).symm.surjective i
  rw [bankChart_pos]
  let l := (laneChart a W s hl).symm ((g,t),u)
  let j := (chart a W s hl hd).symm ((g,b,t),u)
  change IntegerMultiplication.Grid.meaning p s.w (unlane (a+1) hW s x j) -
    idealUnlane (a+1) hW s y j = IntegerMultiplication.Grid.meaning p s.w (x b l) - y b l
  unfold j l
  rw [unlane_chart, idealUnlane_chart, laneChart_symm_val]

/-- A uniform error allowance for each physical lane transfers to the
reassembled row. -/
theorem unlane_gap_le (a W p : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : Fin W → Data s) (y : Fin W → IdealRow)
    (e : ℝ) (hgap : ∀ b, laneGap a W p s (x b) (y b) ≤ e) :
    ‖atWidth (count (a+1) s) (meaningRow p (unlane (a+1) hW s x)) -
      atWidth (count (a+1) s) (idealUnlane (a+1) hW s y)‖ ≤ (W:ℝ)*e := by
  let f (b : Fin W) := laneGap a W p s (x b) (y b)
  have hf (b : Fin W) : 0 ≤ f b := norm_nonneg _
  calc
    _ ≤ ∑ b, f b := by
      apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun b _ => hf b)).mp
      rw [unlane_gap_sq a W p hW s hl hd]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hf b)
    _ ≤ ∑ _ : Fin W, e := Finset.sum_le_sum fun b _ => hgap b
    _ = _ := by simp

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshChildKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed selected addresses of a recursive Walsh child

A child transforms the two bits of its chosen lane in each column. All
other lanes are spectator coordinates shared by the input and output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshKernel

open Finset Matrix KernelPass KernelScaleLayout

theorem laneBits_card (a h : ℕ) (j : Fin (a+1)) : (laneBits a h j).card = 2*h := by
  simp [laneBits, Nat.mul_comm]

private theorem slot_mem {a h : ℕ} (j l : Fin (a+1)) (v : Fin h × Fin 2) :
    slots a h (l,v) ∈ laneBits a h j ↔ l = j := by
  rw [laneBits, mem_map]
  constructor
  · rintro ⟨r,_,e⟩
    exact (congrArg Prod.fst ((slots a h).injective e)).symm
  · rintro rfl
    exact ⟨v, mem_univ _, rfl⟩

private theorem digit_eq (x y : ZMod 2) :
    decide (y = 1) = decide (x = 1) ↔ x = y := by
  have h : ∀ i j : Fin 2, decide (j = 1) = decide (i = 1) ↔ i = j := by decide
  exact h x y

private theorem off_lane {a h : ℕ} (j : Fin (a+1)) (y x : Addr (a+1) h) :
    BoxFin.offBits (laneBits a h j) (rank y) (rank x) ↔
      ∀ t l, l ≠ j → x t l = y t l := by
  constructor
  · intro hf t l hne
    funext b
    have hd := hf (slots a h (l,t,b)) (fun hm => hne ((slot_mem ..).mp hm))
    rw [testBit_rank, testBit_rank] at hd
    exact (digit_eq ..).mp hd
  · intro hf p hn
    obtain ⟨⟨l,t,b⟩,rfl⟩ := (slots a h).surjective p
    have hne := mt (slot_mem j l (t,b)).mpr hn
    rw [testBit_rank, testBit_rank, hf t l hne]

private theorem flat_on_fiber {n : ℕ} {s : Finset (Fin n)} (y x : Fin (2^n))
    (hs : BoxFin.offBits s y x) :
    BoxFin.flatWalsh s y x = ∏ b ∈ s, bitFactor (y.val.testBit b.val) (x.val.testBit b.val) := by
  classical
  simp only [BoxFin.flatWalsh, Matrix.of_apply, ite_eq_left hs, bitFactor, prod_mul_distrib,
    prod_const, Bool.and_eq_true]
  congr 1
  rw [← prod_filter]
  simp [BoxFin.physicalOverlap]

/-- Every dyadic entry of the child matrix is its selected Walsh entry at
the physically stored packed ordinals. -/
theorem packed_child_entry {a h : ℕ} (j : Fin (a+1)) (y x : Addr (a+1) h) :
    (∏ t, (childEntry j (y t) (x t) : ℂ)) =
      BoxFin.flatWalsh (laneBits a h j) (rank y) (rank x) := by
  classical
  by_cases hf : ∀ t l, l ≠ j → x t l = y t l
  · have off := (off_lane j y x).mpr hf
    rw [flat_on_fiber _ _ off, laneBits, prod_map, Fintype.prod_prod_type]
    apply prod_congr rfl
    intro t _
    rw [childEntry, ite_eq_left (hf t), bitPair]
    apply prod_congr rfl
    intro b _
    change _ = bitFactor ((KernelScaleLayout.rank y).val.testBit (slots a h (j,t,b)).val)
      ((KernelScaleLayout.rank x).val.testBit (slots a h (j,t,b)).val)
    rw [testBit_rank, testBit_rank]
  · have off := mt (off_lane j y x).mp hf
    simp only [BoxFin.flatWalsh, Matrix.of_apply, ite_eq_right off]
    push Not at hf
    obtain ⟨t,l,hl,hne⟩ := hf
    apply prod_eq_zero (mem_univ t)
    simp [childEntry, show ¬ ∀ b ≠ j, x t b = y t b from fun g => hne (g l hl)]

/-- The bit order inside an MSF lane is reversed in the packed ordinal's
ordinary low-to-high bit numbering. -/
theorem slots_val (a h : ℕ) (j : Fin (a+1)) (t : Fin h) (b : Fin 2) :
    (slots a h (j,t,b)).val = (a+1)*(2*h)-1-(j.val*(2*h)+(2*t.val+b.val)) := by
  simp [slots, Fin.rev, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]
  omega

/-- Any embedding of the contiguous bit window with the lane's offset has
exactly the child mask as its image. -/
theorem laneBits_eq_window (a h : ℕ) (j : Fin (a+1))
    (e : Fin (2*h) ↪ Fin ((a+1)*(2*h)))
    (he : ∀ p, (e p).val = (a-j.val)*(2*h) + p.val) : laneBits a h j = univ.map e := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨⟨t,b⟩,_,rfl⟩ := mem_map.mp hp
    change slots a h (j,t,b) ∈ univ.map e
    have hi : 2*t.val+b.val < 2*h := by omega
    let q : Fin (2*h) := ⟨2*h-1-(2*t.val+b.val), by omega⟩
    refine mem_map.mpr ⟨q, mem_univ _, Fin.ext ?_⟩
    rw [he, slots_val, Nat.succ_mul a (2*h)]
    have hs : (a-j.val)*(2*h) + j.val*(2*h) = a*(2*h) := by
      rw [← Nat.add_mul, show a-j.val+j.val = a by omega]
    dsimp only [q]
    omega
  · simp [laneBits_card]

/-- Spectator tests can recognize the child by one range comparison, for
both the empty lane and nonempty lanes. -/
theorem mem_laneBits_iff {a h : ℕ} (j : Fin (a+1)) (p : Fin ((a+1)*(2*h))) :
    p ∈ laneBits a h j ↔ (a-j.val)*(2*h) ≤ p.val ∧ p.val < (a-j.val)*(2*h) + 2*h := by
  let d := (a-j.val)*(2*h)
  have bound : d+2*h ≤ (a+1)*(2*h) := by
    rw [Nat.succ_mul a (2*h)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
  let e : Fin (2*h) ↪ Fin ((a+1)*(2*h)) :=
    ⟨fun q => ⟨d+q.val, by omega⟩, fun q r he => Fin.ext (by simpa using congrArg Fin.val he)⟩
  rw [laneBits_eq_window a h j e (fun _ => rfl), mem_map]
  change _ ↔ d ≤ p.val ∧ p.val < d+2*h
  constructor
  · rintro ⟨q,_,rfl⟩
    change d ≤ d+q.val ∧ d+q.val < d+2*h
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨⟨p.val-d, by omega⟩, mem_univ _, Fin.ext ?_⟩
    change d+(p.val-d) = p.val
    omega

end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshWindowMatrix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Walsh matrix on a contiguous address window

Selecting the bits from `d` through `d+L-1` leaves the high quotient and
the low remainder fixed. On each such fiber the matrix entry is the
ordinary Walsh entry on the intervening `L` bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshWindow

open Finset

theorem mem_bits {n L d : ℕ} (h : d + L ≤ n) (p : Fin n) :
    p ∈ bits n L d h ↔ d ≤ p.val ∧ p.val < d + L := by
  constructor
  · intro hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    change d ≤ q.val + d ∧ q.val + d < d + L
    omega
  · rintro ⟨hlo, hhi⟩
    refine mem_image.mpr ⟨⟨p.val - d, by omega⟩, mem_univ _, Fin.ext ?_⟩
    exact Nat.sub_add_cancel hlo

theorem middle_testBit {n L d : ℕ} (h : d + L ≤ n) (x : Fin (2^n)) (q : Fin L) :
    (middle L d x).val.testBit q.val = x.val.testBit (embed n L d h q).val := by
  simp only [middle, Nat.testBit_mod_two_pow, decide_eq_true q.isLt, Bool.true_and,
    Nat.testBit_div_two_pow]
  rfl

theorem offBits_window {n L d : ℕ} (h : d + L ≤ n) (x y : Fin (2^n)) :
    BoxFin.offBits (bits n L d h) x y ↔
      x.val / 2^(d+L) = y.val / 2^(d+L) ∧ x.val % 2^d = y.val % 2^d := by
  constructor
  · intro he
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : i + (d+L) < n
      · exact he ⟨_, hi⟩ (by rw [mem_bits]; change ¬ (d ≤ i+(d+L) ∧ i+(d+L) < d+L); omega)
      · have hp : 2^n ≤ 2^(i+(d+L)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hp), Nat.testBit_eq_false_of_lt (y.isLt.trans_le hp)]
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < d
      · simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
        exact he ⟨i, by omega⟩ (by rw [mem_bits]; change ¬ (d ≤ i ∧ i < d+L); omega)
      · simp [Nat.testBit_mod_two_pow, hi]
  · rintro ⟨hh, hl⟩ p hp
    rw [mem_bits] at hp
    by_cases hlo : p.val < d
    · simpa only [Nat.testBit_mod_two_pow, decide_eq_true hlo, Bool.true_and] using
        congrArg (fun t : ℕ => t.testBit p.val) hl
    · have hhi : d+L ≤ p.val := by omega
      simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hhi] using
        congrArg (fun t : ℕ => t.testBit (p.val - (d+L))) hh

theorem overlap_window {n L d : ℕ} (h : d + L ≤ n) (x y : Fin (2^n)) :
    BoxFin.physicalOverlap (bits n L d h) x y =
      BoxFin.physicalOverlap univ (middle L d x) (middle L d y) := by
  unfold BoxFin.physicalOverlap bits
  rw [filter_image, card_image_of_injective _ (embed n L d h).injective]
  congr 1
  apply filter_congr
  intro i _
  rw [middle_testBit h, middle_testBit h]

/-- Extracting the active field identifies every nonzero entry with its
full Walsh matrix entry. This also covers empty and full-width windows. -/
theorem flatWalsh_window (n L d : ℕ) (h : d + L ≤ n) (x y : Fin (2^n)) :
    BoxFin.flatWalsh (bits n L d h) x y =
      if x.val / 2^(d+L) = y.val / 2^(d+L) ∧ x.val % 2^d = y.val % 2^d then
        BoxFin.flatWalsh univ (middle L d x) (middle L d y) else 0 := by
  classical
  have hu : BoxFin.offBits univ (middle L d x) (middle L d y) := fun p hp => (hp (mem_univ p)).elim
  simp only [BoxFin.flatWalsh, Matrix.of_apply, offBits_window, overlap_window, hu, ite_true, if_true]
  rw [bits, card_image_of_injective _ (embed n L d h).injective]

end FlatWalshWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshWindowRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinal rows of an embedded binary Walsh window -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshWindow

open Matrix FlatWalshNode

theorem pack_val (P L d n : ℕ) (width : P+L+d=n) (p : Fin (2^P)) (b : Fin (2^d)) (y : Fin (2^L)) :
    (pack P L d n width ((p,b),y)).val = (p.val*2^L + y.val)*2^d+b.val := by
  change b.val + 2^d*y.val + (2^L*2^d)*p.val = _
  ring

theorem pack_split (P L d n : ℕ) (width : P+L+d=n) (p : Fin (2^P)) (b : Fin (2^d)) (y : Fin (2^L)) :
    (pack P L d n width ((p,b),y)).val%(2^d) = b.val ∧
      (pack P L d n width ((p,b),y)).val/(2^d)%(2^L) = y.val ∧
      (pack P L d n width ((p,b),y)).val/(2^(d+L)) = p.val := by
  rw [pack_val, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ (2^d), Nat.mul_add_mod,
    Nat.mod_eq_of_lt b.isLt, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt b.isLt, Nat.add_zero,
    Nat.mul_comm p.val (2^L), Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt,
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt y.isLt, Nat.add_zero]
  exact ⟨rfl,rfl,rfl⟩

/-- Applying a selected-window matrix to an input with arbitrary external
spectator fields equals a contiguous physical child transform. -/
theorem activeRow_window (P L d n : ℕ) (width : P+L+d=n) (suffix : ℕ) (hs : 0 < suffix)
    (g : ℕ) (t : Fin suffix) (v : ℕ → ℂ) (z : Fin (2^n))
    (K : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)
    (entry : ∀ p b y q c x, K (pack P L d n width ((p,b),y)) (pack P L d n width ((q,c),x)) =
      if p=q ∧ b=c then BoxFin.flatWalsh Finset.univ y x else 0) :
    activeRow L (2^d*suffix) v ((g*2^n+z.val)*suffix+t.val) =
      ∑ u : Fin (2^n), K z u * v ((g*2^n+u.val)*suffix+t.val) := by
  classical
  obtain ⟨⟨⟨p,b⟩,y⟩,rfl⟩ := (pack P L d n width).surjective z
  let b' := finProdFinEquiv (b,t)
  have low : b'.val = b.val*suffix+t.val := by
    change t.val+suffix*b.val = _; ring
  have pos (q : Fin (2^L)) :
      (g*2^n + (pack P L d n width ((p,b),q)).val)*suffix+t.val =
        ((g*2^P+p.val)*2^L+q.val)*(2^d*suffix)+b'.val := by
    rw [pack_val, low, ← width, pow_add, pow_add]; ring
  rw [pos, activeRow_at L _ (Nat.mul_pos (Nat.two_pow_pos _) hs)]
  rw [← (pack P L d n width).sum_comp]
  simp only [Fintype.sum_prod_type, entry, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single b]
    · simp only [and_self, ite_true, if_true, pos]
    · intro b₁ _ h
      simp [Ne.symm h]
    · simp
  · intro p₁ _ h
    simp [Ne.symm h]
  · simp

end FlatWalshWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeChild
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected-lane matrix executed by a contiguous recursive child -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open PhysicalWalshNode FlatWalshKernel FlatWalshWindow KernelScaleLayout

/-- Descending to one slot leaves its prefix and suffix spectators fixed.
The child in the physical ordinal layout therefore applies precisely the
selected-lane Walsh matrix in the full paired-column address space. -/
theorem idealRow_descend (a W : ℕ) (s : Shape) (j : Fin (a+1)) (g : ℕ) (t : Fin s.suff)
    (z : NodeAddress a s) (v : ℕ → ℂ) :
    idealRow (a+1) (descend (a+1) W j s) v (rowPos a s g z t) =
      ∑ u : NodeAddress a s, BoxFin.flatWalsh (laneBits a ((a+1)^(s.level-1)) j) (rank z) (rank u) *
        v (rowPos a s g u t) := by
  classical
  let h := (a+1)^(s.level-1)
  let L := 2*h
  let n := (a+1)*L
  let P := j.val*L
  let d := (a-j.val)*L
  have width : P+L+d=n := by
    change j.val*L+L+(a-j.val)*L=(a+1)*L
    rw [← Nat.succ_mul, ← Nat.add_mul]
    congr 1; omega
  have fit : d+L ≤ n := by omega
  have eqBits : laneBits a h j = bits n L d fit := by
    ext p
    rw [mem_laneBits_iff, mem_bits]
  let K := BoxFin.flatWalsh (laneBits a h j)
  have ent p b y q c x : K (pack P L d n width ((p,b),y)) (pack P L d n width ((q,c),x)) =
      if p=q ∧ b=c then BoxFin.flatWalsh Finset.univ y x else 0 := by
    dsimp only [K]
    rw [eqBits, flatWalsh_window]
    have hy := pack_split P L d n width p b y
    have hx := pack_split P L d n width q c x
    have ey : middle L d (pack P L d n width ((p,b),y)) = y := Fin.ext hy.2.1
    have ex : middle L d (pack P L d n width ((q,c),x)) = x := Fin.ext hx.2.1
    simp only [hy.2.2, hx.2.2, hy.1, hx.1, ey, ex, Fin.val_inj]
  have run := activeRow_window P L d n width s.suff s.suff_pos g t v (rank z) K ent
  change activeRow L (2^(((a+1)-1-j.val)*L)*s.suff) v ((g*2^n+(rank z).val)*s.suff+t.val) = _
  rw [Nat.add_sub_cancel, run]
  exact ((addressEquiv a h).symm.sum_comp (fun u : Fin (2^n) =>
    K (rank z) u * v ((g*2^n+u.val)*s.suff+t.val))).symm

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodePlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting a physical row plan to a kernel address fiber

The output at fixed spectator coordinates is the complex extension of
the plan's rational matrix. Sequential and parallel composition use
the same row ordering as the physical interpreter.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace FlatWalshNode

open IntegerMultiplication Matrix Finset PhysicalWalsh PhysicalWalshNode KernelPass

private theorem seqAt {A i j o h : ℕ} (p : Plan A j o) (q : Plan A i j) (x : Fin i → Addr A h → ℂ) :
    complexAt (p.seq q) h x = complexAt p h (complexAt q h x) := by
  simp [complexAt, Plan.eval, Matrix.map_mul, Matrix.mulVec_mulVec]

private theorem parallelAt {A i j o v h : ℕ} (p : Plan A i o) (q : Plan A j v)
    (x : Fin i → Addr A h → ℂ) (y : Fin j → Addr A h → ℂ) :
    complexAt (p.parallel q) h (Fin.append x y) = Fin.append (complexAt p h x) (complexAt q h y) := by
  classical
  funext b z
  refine Fin.addCases (fun left => ?_) (fun right => ?_) b <;>
    simp only [complexAt, Plan.eval, directSum, Function.curry_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Fintype.sum_prod_type, Function.uncurry, Fin.append_left, Fin.append_right,
      Fin.addCases_left, Fin.addCases_right] <;>
    rw [Fin.sum_univ_add] <;> simp

private theorem xorTwice {A h : ℕ} (gate : Fin A × Fin A) (x : Addr A h) :
    xorColumn gate ∘ (xorColumn gate ∘ x) = x := by
  funext t i b
  by_cases hgate : gate.1 ≠ gate.2
  · by_cases htarget : i = gate.1
    · subst i
      have he (v : ZMod 2) : v+v = 0 := by fin_cases v <;> decide
      simp [Function.comp_def, xorColumn, hgate, hgate.symm, add_assoc, he]
    · simp [xorColumn, htarget]
  · simp [xorColumn,hgate]

private theorem xorAt {A h : ℕ} (gate : Fin A × Fin A) (x : Fin 1 → Addr A h → ℂ)
    (b : Fin 1) (y : Addr A h) :
    complexAt (.xor gate) h x b y = x 0 (xorColumn gate ∘ y) := by
  have eqv (v : Addr A h) : y = xorColumn gate ∘ v ↔ v = xorColumn gate ∘ y := by
    constructor <;> rintro rfl <;> exact (xorTwice gate _).symm
  classical
  simp [complexAt,Plan.eval,Matrix.map,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,eqv,apply_ite,ite_mul]

/-- A family of address locations for which physical lookup, routing, and
the recursive child preserve the fixed spectators. -/
theorem idealPlanFiber {a W : ℕ} (s : Shape) (h : ℕ)
    (loc : Addr (a+1) h → ℕ) (child : Fin (a+1) → Shape → IdealRow → IdealRow)
    (route : ∀ gate z, xorIndex a gate s (loc z) = loc (xorColumn gate ∘ z))
    (lookup : ∀ {q} (test : Column (a+1) → Fin q → ZMod 2) z,
      KernelScaleBank.signature (coords a W) test s (loc z) = ∑ t, test (z t))
    (rec : ∀ j (v : IdealRow) z, child j s v (loc z) =
      ∑ t : Addr (a+1) h, (↑(∏ n, childEntry j (z n) (t n)) : ℂ) * v (loc t))
    {i o : ℕ} (p : Plan (a+1) i o) (x : Fin i → IdealRow) :
    (fun j z => (idealOps a W child).applyPlan p s x j (loc z)) =
      complexAt p h (fun j z => x j (loc z)) := by
  classical
  induction p with
  | mix c =>
    funext b y
    simp [Ops.applyPlan,idealOps,complexAt,Plan.eval,Matrix.map,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,apply_ite,ite_mul]
  | xor g =>
    funext b y
    simp [Ops.applyPlan,idealOps,route,xorAt]
  | scale q test table =>
    funext b y
    simp [Ops.applyPlan,idealOps,lookup,complexAt,Plan.eval,Matrix.map,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,apply_ite,ite_mul]
  | child j =>
    funext b y
    simp [Ops.applyPlan,idealOps,rec,complexAt,Plan.eval,Matrix.map,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  | seq p q ihp ihq =>
    rw [seqAt, ← ihq]
    exact ihp _
  | @parallel i j o v p q ihp ihq =>
    let u := fun b z => x b (loc z)
    let xl := fun b : Fin i => x (b.castAdd j)
    let xr := fun b : Fin j => x (b.natAdd i)
    have hs : Fin.append (fun b z => xl b (loc z)) (fun b z => xr b (loc z)) = u :=
      Fin.append_castAdd_natAdd (f := u)
    change _ = complexAt (p.parallel q) h u
    rw [← hs, parallelAt]
    funext b z
    refine Fin.addCases (fun left => ?_) (fun right => ?_) b <;>
      simp only [Ops.applyPlan, Fin.append_left, Fin.append_right]
    · exact congrFun (congrFun (ihp xl) left) z
    · exact congrFun (congrFun (ihq xr) right) z

/-- At a physical lane ordinal the scale signature and XOR routing already
preserve the spectators. Only the recursive child's local equation is needed. -/
theorem plan_on_rowPos {a W : ℕ} (s : Shape) (g : ℕ) (t : Fin s.suff)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow)
    (rec : ∀ axis v z, child axis s v (rowPos a s g z t) =
      ∑ u : NodeAddress a s, (↑(∏ n, childEntry axis (z n) (u n)) : ℂ) * v (rowPos a s g u t))
    {i o : ℕ} (p : Plan (a+1) i o) (x : Fin i → IdealRow) :
    (fun j z => (idealOps a W child).applyPlan p s x j (rowPos a s g z t)) =
      complexAt p ((a+1)^(s.level-1)) (fun j z => x j (rowPos a s g z t)) :=
  idealPlanFiber s _ _ child (fun gate u => xorIndex_rowPos a gate s g u t)
    (fun test z => by simp only [KernelScaleBank.signature, coord_rowPos]; rfl) rec p x

/-- A certified plan performs an independent full active Walsh transform
in each physical lane and spectator fiber. -/
theorem correct_on_rowPos {a W : ℕ} (s : Shape) (g : ℕ) (t : Fin s.suff)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow)
    (rec : ∀ axis v z, child axis s v (rowPos a s g z t) =
      ∑ u : NodeAddress a s, (↑(∏ n, childEntry axis (z n) (u n)) : ℂ) * v (rowPos a s g u t))
    (p : Plan (a+1) W W) (hp : Correct p) (x : Fin W → IdealRow) (j : Fin W) (z : NodeAddress a s) :
    (idealOps a W child).applyPlan p s x j (rowPos a s g z t) =
      ∑ u : NodeAddress a s, BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) *
        x j (rowPos a s g u t) := by
  classical
  have hr := congrFun (congrFun (plan_on_rowPos (W := W) s g t child rec p x) j) z
  change _ = complexAt p _ _ _ _ at hr
  rw [hr]
  rw [complexAt, hp _]
  simp [target, Matrix.map, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    apply_ite, ite_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  apply Finset.sum_congr rfl
  intro u _
  rw [← FlatWalshKernel.packed_entry]
  push_cast
  rfl

end FlatWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeExact
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact semantics of an internal node of the recursive Walsh tape program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open KernelPass PhysicalWalshNode

/-- Splitting the ordinal data into physical lanes, executing the ideal leaf
operations of the certified plan, and joining the lanes realizes one unitary
Walsh on precisely the active field, with its spectators in place. -/
theorem completeIdeal {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) (hp : Correct p)
    (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref) (x : IdealRow) :
    atWidth (count (a+1) s) (idealUnlane (a+1) hW s
      ((idealOps a W (fun axis t => idealRow (a+1) (descend (a+1) W axis t))).applyPlan p s
        (idealLane (a+1) W s x))) = atWidth (count (a+1) s) (idealRow (a+1) s x) := by
  apply reassemble _ _ hW s hl hd
  intro g b t z
  apply correct_on_rowPos s g.val t _ _ p hp
  intro axis v u
  rw [idealRow_descend]
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg (fun c : ℂ => c * v (rowPos a s g.val z t))
    (by simpa only [Rat.cast_prod] using (FlatWalshKernel.packed_child_entry axis u z).symm)

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeAllowance
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guarded budgets down the logarithmic recursive depth -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open Filter FixedPoint

theorem gridRoom (k : ℕ) : (2:ℝ)^(20*k)*2^fractionBits k < 2^componentBits k := by
  rw [← pow_add]
  exact (pow_lt_pow_right₀ (by norm_num : 1 < (2:ℝ))) (by unfold fractionBits componentBits; omega)

/-- The child headroom cannot exceed the global storage cap. -/
theorem nextCap_le {T R : ℝ} (hT : 0 ≤ T) (hR : 1 ≤ R) : T/R-1 ≤ T := by
  have h := div_le_self hT hR
  linarith

theorem nextCap_child {T R M : ℝ} (hR : 0 < R) (h : M ≤ T/R-1) : R*(M+1) ≤ T := by
  rw [mul_comm, ← le_div_iff₀ hR]
  linarith

/-- Budgeting a complete template leaves one additional unit for its child's
own guard; this keeps the headroom recurrence multiplicative in the depth. -/
theorem nextCap_plan {T R C F M δ : ℝ} (hR : 0 < R) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (hδ : δ ≤ 1) (hC : F+1 ≤ C) (h : R*C*(M+1) ≤ T) :
    F*(M+δ) ≤ T/R-1 := by
  have h1 : F*(M+δ)+1 ≤ C*(M+1) := by
    nlinarith [mul_nonneg hF (sub_nonneg.mpr hδ), mul_nonneg (sub_nonneg.mpr hC) hM]
  have h2 : C*(M+1) ≤ T/R := (le_div_iff₀ hR).mpr (by linarith only [h])
  linarith

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeChild
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transferring the recursive numerical guarantee to a child instruction

The exact transform on the child's selected coordinates is an isometry. Its
error on its own decoded input is charged once. Previously accumulated input
error passes through with gain one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh PhysicalWalshGrid FlatWalshNode

theorem child_numericalStep {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (s : Shape)
    (hs : 0 < s.level) (frac : ℕ) (axis : Fin (a+1)) {R T δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ)
    (child : NodeAccurate hW plan frac (descend (a+1) W axis s) R T δ) :
    NumericalStep (nodeOps hW plan) (idealOps a W (childIdeal a W)) (nodeGuards hW plan) s
      (laneSize a W s) (laneGap a W frac s) (.child axis) 1 (T/R-1) δ := by
  intro x y B e _hB _he head ball
  let s' := descend (a+1) W axis s
  let x₀ : Data s' := x 0
  let y₀ : IdealRow := y 0
  have hn : count (a+1) s' = laneCount a W s := child_count s axis hs
  have size y' : ‖atWidth (count (a+1) s') y'‖ = ‖atWidth (laneCount a W s) y'‖ := by rw [hn]
  have dist x' y' : ‖atWidth (count (a+1) s') x' - atWidth (count (a+1) s') y'‖ =
      ‖atWidth (laneCount a W s) x' - atWidth (laneCount a W s) y'‖ := by rw [hn]
  have hm : ‖nodeValues (a+1) frac s' x₀‖ ≤ B+e := calc
    _ = ‖atWidth (laneCount a W s) (meaningRow frac x₀)‖ := size _
    _ ≤ _ := (norm_le_norm_sub_add _ (atWidth _ y₀)).trans <|
      (add_le_add (ball 0).2 (ball 0).1).trans_eq (add_comm ..)
  obtain ⟨good,rounding⟩ := child x₀ (B+e) hm (nextCap_child hR (by linarith))
  refine ⟨good,fun _ => ⟨?_,?_⟩⟩
  · change ‖atWidth (laneCount a W s) (idealRow (a+1) s' y₀)‖ ≤ 1*B
    calc
      _ = ‖atWidth (count (a+1) s') (idealRow (a+1) s' y₀)‖ := (size _).symm
      _ = ‖atWidth (count (a+1) s') y₀‖ :=
        (congrArg norm (idealRow_isometry (a+1) s' y₀)).trans ((nodeIsometry (a+1) s').norm_map _)
      _ ≤ 1*B := (size y₀).le.trans ((ball 0).1.trans_eq (one_mul B).symm)
  · change ‖atWidth (laneCount a W s) (meaningRow frac (run hW plan s' x₀)) -
      atWidth (laneCount a W s) (idealRow (a+1) s' y₀)‖ ≤ 1*(e+δ)
    apply (dist _ _).ge.trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ (nodeTarget (a+1) frac s' x₀) _).trans
    have contract : ‖nodeTarget (a+1) frac s' x₀ -
        atWidth (count (a+1) s') (idealRow (a+1) s' y₀)‖ ≤ e :=
      (idealRow_distance (a+1) s' (meaningRow frac x₀) y₀).le.trans
        ((dist _ _).le.trans (ball 0).2)
    simpa only [s',nodeValues,one_mul,add_comm e δ] using add_le_add rounding contract

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh PhysicalWalshGrid

/-- A physical fixed-template mix checks its actual row accumulator guards
and propagates the errors of all lanes through the dyadic row sum. -/
theorem mix_numericalStep {a W i o : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (s : Shape) (hs : 0 < s.level) (frac : ℕ)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow) (c : Fin o → Fin i → Coefficient)
    {cap δ : ℝ} (hδ : 0 ≤ δ) (hcap : cap*2^frac < 2^s.w)
    (hround : Real.sqrt (laneCount a W s) * (2/2^frac) ≤ δ) :
    NumericalStep (nodeOps hW plan) (idealOps a W child) (nodeGuards hW plan) s
      (laneSize a W s) (laneGap a W frac s) (.mix c) ((mixGain c : ℝ)+1) cap δ := by
  intro x y B e hB he head ball
  let n := laneCount a W s
  let v := fun j => atWidth n (y j)
  let select := fun j : Fin n => j.val
  have cover : ∀ z ∈ (coords a W).rows s, ∃ j, select j=z := by
    rw [coords_rows s hs]
    exact fun z hz => ⟨⟨z,List.mem_range.mp hz⟩,rfl⟩
  have hM : 0 ≤ B+e := add_nonneg hB he
  have hm j : ‖decodeRow (coords a W) Shape.w frac s select (x j)‖ ≤ B+e := by
    exact (norm_le_norm_sub_add _ (v j)).trans ((add_le_add (ball j).2 (ball j).1).trans_eq (add_comm ..))
  have hgain : 0 ≤ (mixGain c : ℝ) := Nat.cast_nonneg _
  have room : (mixGain c : ℝ)*(B+e)*2^frac < 2^s.w := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) hcap
    exact le_trans (by nlinarith : (mixGain c:ℝ)*(B+e) ≤ (mixGain c+1)*(B+e+δ)) head
  constructor
  · exact mixFits_of_rows (coords a W) Shape.w c frac s select cover x (B+e) hM hm room
  · intro b
    have hn := idealMixRow_gain c v B hB (fun j => (ball j).1) b
    have er := mix_row_error (coords a W) Shape.w c frac s select x v (B+e) e hM he hm
      (fun j => (ball j).2) room b
    change laneSize a W s ((idealOps a W child).mix c s y b) ≤ _ ∧ _
    unfold laneSize
    rw [atWidth_idealMix]
    constructor
    · exact hn.trans (by nlinarith)
    · change ‖decodeRow (coords a W) Shape.w frac s select (mix (coords a W) Shape.w c s x b) -
          atWidth (laneCount a W s) ((idealOps a W child).mix c s y b)‖ ≤ _
      rw [atWidth_idealMix]
      rw [Fintype.card_fin] at er
      apply er.trans
      change Real.sqrt (laneCount a W s) * (2 / 2^frac) + (mixGain c : ℝ)*e ≤
        (mixGain c + 1)*(e+δ)
      nlinarith [mul_nonneg hgain hδ]

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridScaleNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Headroom and error for a physical dyadic scaling pass

Every selected entry uses the dyadic coefficient at its physical address signature.
The operator gain depends only on the finite coefficient table. The local error
accounts for one fixed-point rounding per selected complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication PhysicalWalsh KernelPass

variable {a q : ℕ} {U F J : Type} [Fintype J]
variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

theorem idealScaleRow_gain (test : Column (a+1) → Fin q → ZMod 2)
    (table : (Fin q → ZMod 2) → Coefficient) (u : U) (select : J → F)
    (v : EuclideanSpace ℂ J) :
    ‖idealScaleRow L test table u select v‖ ≤ KernelScaleNorm.gain table * ‖v‖ :=
  KernelScaleNorm.gain_bound ..

/-- The norm of the decoded row bounds the accumulator for each stored address.
The selector may repeat addresses. -/
theorem scaleFits_of_row (test : Column (a+1) → Fin q → ZMod 2)
    (table : (Fin q → ZMod 2) → Coefficient) (p : ℕ) (u : U) (select : J → F)
    (cover : ∀ z ∈ L.rows u, ∃ j, select j = z) (x : (layout L w).Row u) (M : ℝ)
    (hx : ‖decodeRow L w p u select x‖ ≤ M)
    (hw : (KernelScaleNorm.gain table : ℝ)*M*2^p < 2^(w u)) :
    scaleFits L w test table u x := by
  intro z hz
  obtain ⟨j, rfl⟩ := cover z hz
  exact KernelScaleNorm.fits_of_norm p (w u) table (KernelScaleBank.signature L test u ∘ select)
    (x ∘ select) M hx hw j

/-- One truncation on each selected complex record and linear propagation of
the incoming row perturbation through the fixed diagonal map. -/
theorem scale_row_error (test : Column (a+1) → Fin q → ZMod 2)
    (table : (Fin q → ZMod 2) → Coefficient) (p : ℕ) (u : U) (select : J → F)
    (x : (layout L w).Row u) (v : EuclideanSpace ℂ J) (M E : ℝ)
    (hx : ‖decodeRow L w p u select x‖ ≤ M)
    (herr : ‖decodeRow L w p u select x - v‖ ≤ E)
    (hw : (KernelScaleNorm.gain table : ℝ)*M*2^p < 2^(w u)) :
    ‖decodeRow L w p u select (scale L w test table u x) - idealScaleRow L test table u select v‖ ≤
      Real.sqrt (Fintype.card J) * ((2:ℝ)/2^p) + KernelScaleNorm.gain table*E := by
  have h := KernelScaleNorm.round_scale_perturbed p (w u) table
    (KernelScaleBank.signature L test u ∘ select) (x ∘ select) v M hx hw
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)) _)

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanScale
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical safety of the recursive plan's dyadic scale instruction

The positive-level header enumerates exactly the physical lane. Its decoded
norm controls every accumulator reaching the scale instruction. The same gain
bounds the ideal output and the propagated input error.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh PhysicalWalshGrid

theorem scale_numericalStep {a W q : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow) (s : Shape) (hl : 0 < s.level)
    (frac : ℕ) (cap δ : ℝ) (hδ : 0 ≤ δ) (room : cap*2^frac < 2^s.w)
    (fault : Real.sqrt (laneCount a W s) * ((2:ℝ)/2^frac) ≤ δ)
    (test : Column (a+1) → Fin q → ZMod 2) (table : (Fin q → ZMod 2) → Coefficient) :
    NumericalStep (nodeOps hW plan) (idealOps a W child) (nodeGuards hW plan) s
      (laneSize a W s) (laneGap a W frac s) (.scale q test table)
      ((KernelScaleNorm.gain table : ℝ) + 1) cap δ := by
  intro x y B e hB he hcap bank
  let slot : Fin (laneCount a W s) → ℕ := Fin.val
  let v := atWidth (laneCount a W s) (y 0)
  let g : ℝ := KernelScaleNorm.gain table
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have cover : ∀ z ∈ (coords a W).rows s, ∃ j, slot j = z := by
    intro z hz
    rw [coords_rows s hl] at hz
    exact ⟨⟨z, List.mem_range.mp hz⟩, rfl⟩
  have hy : ‖v‖ ≤ B := (bank 0).1
  have hdiff : ‖decodeRow (coords a W) Shape.w frac s slot (x 0) - v‖ ≤ e := (bank 0).2
  have hx : ‖decodeRow (coords a W) Shape.w frac s slot (x 0)‖ ≤ B + e := by
    have h := norm_le_norm_sub_add (decodeRow (coords a W) Shape.w frac s slot (x 0)) v
    linarith
  change (g+1) * (B+e+δ) ≤ cap at hcap
  have fit : g*(B+e)*2^frac < 2^s.w := by
    have hgcap : g*(B+e) ≤ cap := by nlinarith [mul_nonneg hg hδ]
    exact (mul_le_mul_of_nonneg_right hgcap (by positivity)).trans_lt room
  refine ⟨scaleFits_of_row (coords a W) Shape.w test table frac s slot cover (x 0) (B+e) hx fit,
    fun j => ⟨?_, ?_⟩⟩
  · change ‖idealScaleRow (coords a W) test table s slot v‖ ≤ (g+1)*B
    exact (idealScaleRow_gain (coords a W) test table s slot v).trans
      ((mul_le_mul_of_nonneg_left hy hg).trans (by linarith))
  · change ‖decodeRow (coords a W) Shape.w frac s slot
        (scale (coords a W) Shape.w test table s (x 0)) -
      idealScaleRow (coords a W) test table s slot v‖ ≤ (g+1)*(e+δ)
    have step := scale_row_error (coords a W) Shape.w test table frac s slot
      (x 0) v (B+e) e hx hdiff fit
    simp only [Fintype.card_fin] at step
    apply step.trans
    change _ + g*e ≤ _
    nlinarith [mul_nonneg hg hδ]

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanXor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-lane isometry for the physical XOR instruction

The physical ordinal permutation fixes the spectator fields and changes the
active paired columns by an involution. Reindexing the finite row therefore
preserves its Euclidean norm and the error from an ideal row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open KernelPass PhysicalWalsh FlatWalshNode
noncomputable section

theorem xorLanePerm_val (a W : ℕ) (s : Shape) (hl : 0 < s.level) (gate : Fin (a+1) × Fin (a+1))
    (j : Fin (laneCount a W s)) : (xorLanePerm a W s hl gate j).val = xorIndex a gate s j.val := by
  obtain ⟨⟨⟨g,t⟩,u⟩,rfl⟩ := (laneChart a W s hl).symm.surjective j
  let chart := laneChart a W s hl
  have he : xorLanePerm a W s hl gate (chart.symm ((g,t),u)) =
      chart.symm ((g,t),xorColumn gate ∘ u) := by
    change chart.symm ((Equiv.prodCongr (Equiv.refl _) (xorAddress a s gate))
      (chart (chart.symm ((g,t), u)))) = _
    rw [chart.apply_symm_apply]
    rfl
  calc
    _ = (chart.symm ((g,t),xorColumn gate ∘ u)).val := congrArg Fin.val he
    _ = rowPos a s g (xorColumn gate ∘ u) t :=
      laneChart_symm_val a W s hl g t _
    _ = _ := (xorIndex_rowPos a gate s g u t).symm.trans
      (congrArg (xorIndex a gate s) (laneChart_symm_val a W s hl g t u).symm)

private theorem atWidth_xorIndex (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (gate : Fin (a+1) × Fin (a+1)) (y : IdealRow) :
    atWidth (laneCount a W s) (y ∘ xorIndex a gate s) =
      xorLaneIsometry a W s hl gate (atWidth (laneCount a W s) y) := by
  ext j
  change y (xorIndex a gate s j.val) = y (xorLanePerm a W s hl gate j).val
  rw [xorLanePerm_val]

theorem laneSize_xor (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (gate : Fin (a+1) × Fin (a+1)) (y : IdealRow) :
    laneSize a W s (y ∘ xorIndex a gate s) = laneSize a W s y := by
  simp only [laneSize, atWidth_xorIndex a W s hl, LinearIsometryEquiv.norm_map]

theorem laneGap_xor (a W p : ℕ) (s : Shape) (hl : 0 < s.level)
    (gate : Fin (a+1) × Fin (a+1)) (x : Data s) (y : IdealRow) :
    laneGap a W p s (xor a gate s x) (y ∘ xorIndex a gate s) = laneGap a W p s x y := by
  change ‖atWidth _ (meaningRow p x ∘ xorIndex a gate s) -
    atWidth _ (y ∘ xorIndex a gate s)‖ = _
  rw [atWidth_xorIndex a W s hl, atWidth_xorIndex a W s hl, ← map_sub, LinearIsometryEquiv.norm_map]
  rfl

theorem xor_numericalStep {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow) (s : Shape) (hl : 0 < s.level)
    (p : ℕ) (cap δ : ℝ) (hδ : 0 ≤ δ) (gate : Fin (a+1) × Fin (a+1)) :
    NumericalStep (nodeOps hW plan) (idealOps a W child) (nodeGuards hW plan)
      s (laneSize a W s) (laneGap a W p s) (.xor gate) 1 cap δ := by
  intro x y B e _ _ _ bank
  refine ⟨True.intro, fun _ => ?_⟩
  let yn : IdealRow := y 0
  let xn : Data s := x 0
  have b : laneSize a W s yn ≤ B ∧ laneGap a W p s xn yn ≤ e := bank 0
  constructor
  · exact ((laneSize_xor a W s hl gate yn).le.trans b.1).trans (by rw [one_mul])
  · exact ((laneGap_xor a W p s hl gate xn yn).le.trans b.2).trans
      (by rw [one_mul]; exact le_add_of_nonneg_right hδ)

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodePlanStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One recursive template with all of its actual guarded leaves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open KernelPass PhysicalWalsh PhysicalWalshGrid

theorem nodePlan_numericalStep {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (s : Shape) (hs : 0 < s.level) (frac : ℕ) {T R δ : ℝ}
    (hT : 0 ≤ T) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (room : T*2^frac < 2^s.w)
    (fault : Real.sqrt (laneCount a W s) * ((2:ℝ)/2^frac) ≤ δ)
    (children : ∀ axis, NodeAccurate hW plan frac (descend (a+1) W axis s) R T δ) :
    NumericalStep (nodeOps hW plan) (idealOps a W (childIdeal a W)) (nodeGuards hW plan) s
      (laneSize a W s) (laneGap a W frac s) plan (templateFactor plan) (T/R-1) δ := by
  have hroom : (T/R-1)*2^frac < 2^s.w :=
    (mul_le_mul_of_nonneg_right (nextCap_le hT hR) (by positivity)).trans_lt room
  apply planNumericalStep _ _ _ _ _ _ coefficientFactor hδ
  intro i o t ht
  cases t with
  | mix c =>
    simpa only [numericalFactor,coefficientFactor,Nat.cast_add,Nat.cast_one] using
      mix_numericalStep hW plan s hs frac (childIdeal a W) c hδ hroom fault
  | xor g =>
    simpa only [numericalFactor,coefficientFactor,Nat.zero_add,Nat.cast_one] using
      xor_numericalStep hW plan (childIdeal a W) s hs frac (T/R-1) δ hδ g
  | scale q test table =>
    simpa only [numericalFactor,coefficientFactor,Nat.cast_add,Nat.cast_one] using
      scale_numericalStep hW plan (childIdeal a W) s hs frac (T/R-1) δ hδ hroom fault test table
  | child g =>
    simpa only [numericalFactor,coefficientFactor,Nat.zero_add,Nat.cast_one] using
      child_numericalStep hW plan s hs frac g (lt_of_lt_of_le zero_lt_one hR) hδ (children g)
  | seq _ _ | parallel _ _ => cases ht

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeBaseNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical stability at a terminal recursive Walsh node

The prefix and suffix fields select the physical records in the two-bit leaf.
All spectator copies contribute to the Euclidean norm. A headroom bound on
this finite row establishes the actual recursive guard and identifies the
stored tape records with the rounded arithmetic used by the recursion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication PhysicalWalshBase SynchronizedPadding KernelPass
noncomputable section

/-- At a terminal node the two active bits leave exactly four slots between
the prefix and suffix spectators. -/
theorem count_base (A : ℕ) (s : Shape) (hl : s.level = 0) : count A s = baseSize s := by
  simp [count, inner, grow, hl, baseSize, Nat.mul_assoc]

private theorem fromOrdinal_at (s : Shape) (x : Data s) (t : Fin (baseSize s)) :
    recordAt (fromOrdinal (P := s.pref) (B := s.suff) x) t = x t.val := by
  change x ((t.val/s.suff/4*4+t.val/s.suff%4)*s.suff+t.val%s.suff) = x t.val
  rw [Nat.div_add_mod', Nat.div_add_mod']

private theorem field_base_at (s : Shape) (x : Data s) (t : Fin (baseSize s)) :
    recordAt (applyField (fromOrdinal (P := s.pref) (B := s.suff) x)) t = base s x t.val := rfl

/-- The headroom test controls the four accumulators of every spectator pair. -/
theorem baseGuard_of_norm (p : ℕ) (s : Shape) (x : Data s) (M : ℝ)
    (bound : ‖baseValues p s x‖ ≤ M) (room : M*2^p < 2^s.w) : baseGuard s x := by
  apply fitsField_of_norm p (fromOrdinal (P := s.pref) (B := s.suff) x) M _ room
  simpa only [Function.comp_def, fromOrdinal_at, baseValues] using bound

/-- The local roundoff is charged once per actual tape record, with unitary
propagation of the incoming perturbation. -/
theorem base_error (p : ℕ) (s : Shape) (x : Data s) (ideal : EuclideanSpace ℂ (Fin (baseSize s)))
    (fit : baseGuard s x) :
    ‖baseValues p s (base s x) - baseIsometry s ideal‖ ≤
      Real.sqrt (baseSize s) * (2/(2:ℝ)^p) + ‖baseValues p s x - ideal‖ := by
  have h := field_error p (fromOrdinal (P := s.pref) (B := s.suff) x) fit
  have localBound : ‖baseValues p s (base s x) - baseIsometry s (baseValues p s x)‖ ≤
      Real.sqrt (baseSize s) * (2/(2:ℝ)^p) := by
    simpa only [Function.comp_def, fromOrdinal_at, field_base_at, Fintype.card_fin, baseValues,
      baseIsometry] using h
  have stable : ‖baseIsometry s (baseValues p s x) - baseIsometry s ideal‖ = ‖baseValues p s x - ideal‖ := by
    rw [← map_sub, (baseIsometry s).norm_map]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (baseIsometry s (baseValues p s x)) _).trans
    (add_le_add localBound stable.le)

/-- This establishes `Good` and the Euclidean row error for the actual recursive
entry point when it reaches its two-bit base. -/
theorem run_base_stable {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (p : ℕ)
    (s : Shape) (hl : s.level = 0) (x : Data s) (ideal : EuclideanSpace ℂ (Fin (baseSize s)))
    (M : ℝ) (bound : ‖baseValues p s x‖ ≤ M) (room : M*2^p < 2^s.w) :
    Good hW plan s x ∧
      ‖baseValues p s (run hW plan s x) - baseIsometry s ideal‖ ≤
        Real.sqrt (baseSize s) * (2/(2:ℝ)^p) + ‖baseValues p s x - ideal‖ := by
  have fit := baseGuard_of_norm p s x M bound room
  constructor
  · simpa only [Good, hl, goodWith] using fit
  · rw [run_base hW plan s hl]
    exact base_error p s x ideal fit

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact flat Walsh target of a terminal node

The two-bit ordinal kernel has the standard normalized Walsh entries in its
little-endian digit order. Every spectator coordinate is preserved. Thus
the unitary used in the terminal roundoff proof is precisely the ideal row
operation used throughout the recursion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open Matrix KernelPass FlatWalshNode PhysicalWalshBase PhysicalWalsh.ChildLanes
noncomputable section

private theorem bits_testBit : ∀ (u : Fin 4) (j : Fin 2),
    decide (bits u j = 1) = u.val.testBit j.val := by decide

private theorem digitKernel_flat (u v : Fin 4) :
    (pairEntry (bits u) (bits v) : ℂ) =
      BoxFin.flatWalsh (Finset.univ : Finset (Fin 2)) u v := by
  rw [FlatWalshKernel.bitPair, FlatWalshKernel.fullFlat]
  simp only [bits_testBit]

private theorem baseInputPos (s : Shape) (t : Fin (baseSize s)) (j : Fin 4) :
    ((laneEquiv s.pref 4 s.suff).symm (j, (laneEquiv s.pref 4 s.suff t).2)).val =
      (t.val/s.suff/4*4+j.val)*s.suff+t.val%s.suff := by
  have e := finProdFinEquiv.symm_apply_apply (t.divNat.divNat, t.modNat)
  have d : (finProdFinEquiv (t.divNat.divNat,t.modNat)).divNat = t.divNat.divNat := congrArg Prod.fst e
  have r : (finProdFinEquiv (t.divNat.divNat,t.modNat)).modNat = t.modNat := congrArg Prod.snd e
  simp only [laneEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, d, r]
  change t.val%s.suff + s.suff*(j.val + 4*(t.val/s.suff/4)) = _
  ring

/-- The four-point base is the flat normalized Walsh map on the precise
physical ordinal interval, with both spectator fields intact. -/
theorem baseIsometry_idealRow (A : ℕ) (s : Shape) (hl : s.level = 0) (x : IdealRow) :
    baseIsometry s (atWidth (baseSize s) x) =
      atWidth (baseSize s) (idealRow A s x) := by
  apply WithLp.ofLp_injective
  funext t
  change (fieldKernel s.pref s.suff *ᵥ (fun j => x j.val)) t = activeRow (grow A s.level) s.suff x t.val
  rw [fieldKernel_apply, show grow A s.level = 2 by simp [grow,hl]]
  unfold activeRow
  apply Finset.sum_congr rfl
  intro j _
  rw [digitKernel_flat, baseInputPos]
  rfl

/-- At depth zero the actual recursive node satisfies its range guard and
approximates the recursion's global ideal row on all of its stored cells. -/
theorem run_base_ideal_error {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (frac : ℕ)
    (s : Shape) (hl : s.level = 0) (x : Data s) (M : ℝ)
    (bounded : ‖atWidth (count (a+1) s) (meaningRow frac x)‖ ≤ M)
    (room : M * 2^frac < 2^s.w) :
    Good hW plan s x ∧
      ‖atWidth (count (a+1) s) (meaningRow frac (run hW plan s x)) -
        atWidth (count (a+1) s) (idealRow (a+1) s (meaningRow frac x))‖ ≤
      Real.sqrt (count (a+1) s) * (2/(2:ℝ)^frac) := by
  rw [count_base _ _ hl] at bounded ⊢
  have h := run_base_stable hW plan frac s hl x (baseValues frac s x) M bounded room
  refine ⟨h.1, ?_⟩
  rw [← baseIsometry_idealRow _ _ hl]
  simpa only [atWidth, meaningRow, baseValues, sub_self, norm_zero, add_zero] using h.2

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual recursive node is ready and computes the normalized Walsh map

Induction is on the exponent of the selected piece. The template works on
the actual rounded banks produced by its preceding instructions. Its children
are complete normalized transforms, so earlier perturbations enter their
error budgets with coefficient one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh FlatWalshNode

theorem run_accurate {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (hp : Correct plan)
    (N frac : ℕ) (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (fault : Real.sqrt (N:ℝ)*((2:ℝ)/2^frac) ≤ δ) (s : Shape)
    (hd : W^s.level ∣ s.pref) (hN : count (a+1) s ≤ N) (room : T*2^frac < 2^s.w)
    (small : (recursionFactor plan:ℝ)^(s.level+1)*δ ≤ 1) :
    NodeAccurate hW plan frac s ((recursionFactor plan:ℝ)^(s.level+1))
      T ((recursionFactor plan:ℝ)^(s.level+1)*δ) := by
  let C : ℝ := recursionFactor plan
  let F : ℝ := templateFactor plan
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hCF : F+1 ≤ C := by
    change (templateFactor plan:ℝ)+1 ≤ (recursionFactor plan:ℝ)
    exact_mod_cast (show templateFactor plan+1 ≤ recursionFactor plan by unfold recursionFactor; nlinarith)
  have hC : 1 ≤ C := by linarith
  have hCW : (W:ℝ)*F ≤ C := by
    change (W:ℝ)*(templateFactor plan:ℝ) ≤ (recursionFactor plan:ℝ)
    exact_mod_cast (show W*templateFactor plan ≤ recursionFactor plan by unfold recursionFactor; nlinarith)
  generalize heq : s.level = h at *
  induction h generalizing s with
  | zero =>
    intro x M hm bound
    have hM : 0 ≤ M := (norm_nonneg _).trans hm
    have hmt : M ≤ T := by
      change C^(0+1)*(M+1) ≤ T at bound
      rw [pow_one] at bound
      nlinarith [mul_nonneg (sub_nonneg.mpr hC) hM]
    obtain ⟨good,err⟩ := run_base_ideal_error hW plan frac s heq x M hm
      ((mul_le_mul_of_nonneg_right hmt (by positivity)).trans_lt room)
    refine ⟨good,err.trans ?_⟩
    change Real.sqrt (count (a+1) s) * _ ≤ C ^ (0+1) * δ
    have hsize := Real.sqrt_le_sqrt (show (count (a+1) s:ℝ) ≤ N by exact_mod_cast hN)
    exact ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans fault).trans
      (by rw [pow_one]; exact le_mul_of_one_le_left hδ hC)
  | succ h ih =>
    let R := C^(h+1)
    have hR : 1 ≤ R := one_le_pow₀ hC
    have pos : 0 < s.level := by omega
    have hscale : R*C = C^(h+1+1) := (pow_succ ..).symm
    have hRC : R ≤ R*C := le_mul_of_one_le_right (by linarith) hC
    have hdiv : W^s.level ∣ s.pref := by simpa [heq] using hd
    have subsmall : R*δ ≤ 1 := by
      apply (mul_le_mul_of_nonneg_right hRC hδ).trans
      simpa only [hscale] using small
    have hface := fun (axis : Fin (a+1)) => volume_split (W := W) s axis pos hdiv
    have hsub (axis : Fin (a+1)) : count (a+1) (descend (a+1) W axis s) ≤ count (a+1) s := by
      rw [← hface axis]
      exact Nat.le_mul_of_pos_left _ hW
    have hLane : laneCount a W s ≤ N := by
      let axis : Fin (a+1) := 0
      exact (child_count s axis pos ▸ hsub axis).trans hN
    have hflt : Real.sqrt (laneCount a W s)*((2:ℝ)/2^frac) ≤ R*δ := by
      apply (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show (laneCount a W s:ℝ) ≤ (N:ℝ) by exact_mod_cast hLane)) (by positivity)).trans
      exact fault.trans (le_mul_of_one_le_left hδ hR)
    have children axis : NodeAccurate hW plan frac (descend (a+1) W axis s) R T (R*δ) := by
      have depth : (descend (a+1) W axis s).level = h := by simp [descend,heq]
      have hcd := child_divisible s axis pos hdiv
      rw [depth] at hcd
      exact ih _ ((hsub axis).trans hN) room depth hcd subsmall
    have P := nodePlan_numericalStep hW plan s pos frac hT hR (mul_nonneg (by linarith) hδ) room hflt children
    intro x M hm bound
    have bound' : R*C*(M+1) ≤ T := by simpa only [hscale] using bound
    have hM : 0 ≤ M := (norm_nonneg _).trans hm
    let xs := lane (a+1) W s x
    let y := meaningRow frac x
    let ys := idealLane (a+1) W s y
    have bank : BankBall (l := PhysicalWalshGrid.layout (coords a W) Shape.w) (v := idealLayout) s (laneSize a W s) (laneGap a W frac s) xs ys M 0 := by
      intro b
      exact ⟨(idealLane_norm_le a W s pos hdiv y b).trans hm, by simp [xs,ys,y,laneGap,
        atWidth,meaningRow,lane,idealLane]⟩
    obtain ⟨ready,compare⟩ := P xs ys M 0 hM le_rfl (by
      simpa using nextCap_plan (lt_of_lt_of_le zero_lt_one hR) hF hM subsmall hCF bound') bank
    refine ⟨good_of_step hW plan pos ready, ?_⟩
    let recorded := (nodeOps hW plan).applyPlan plan s xs
    let ideal := (idealOps a W (childIdeal a W)).applyPlan plan s ys
    have gap b : laneGap a W frac s (recorded b) (ideal b) ≤ F*(R*δ) := by
      simpa using (compare b).2
    have output := unlane_gap_le a W frac hW s pos hdiv recorded ideal (F*(R*δ)) gap
    have eq := completeIdeal hW plan hp s pos hdiv y
    change atWidth _ (idealUnlane _ _ s ideal) = atWidth _ (idealRow _ s y) at eq
    rw [eq] at output
    rw [run_step hW plan s pos]
    apply output.trans
    change (W:ℝ)*(F*(R*δ)) ≤ C^(h+1+1)*δ
    rw [← hscale]
    nlinarith only [mul_le_mul_of_nonneg_right hCW (mul_nonneg (by linarith : 0 ≤ R) hδ)]

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecursiveWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accuracy of the executed recursive Walsh stages at the multiplication grid

A node may contain more than one padded input array. The bound permits up to
`2^(2*k)` entries. The initial transform norm bound is `2^(13*k)` while a
later node may receive norm up to `2^(17*k)`. The depth threshold depends
only on the fixed Walsh template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open Filter FixedPoint KernelPass PhysicalWalsh

private theorem paddedFault (k : ℕ) {D : ℝ} (hD : D ≤ (2:ℝ)^k) :
    D*((2:ℝ)^k * (2/2^fractionBits k)) ≤ 1/(2:ℝ)^(68*k) := by
  have he : fractionBits k = 68*k+k+k+1 := by unfold fractionBits; omega
  calc
    _ ≤ (2:ℝ)^k * ((2:ℝ)^k * (2/2^fractionBits k)) := by gcongr
    _ = _ := by rw [he,pow_succ,pow_add,pow_add]; field_simp

private theorem paddedRoom {k : ℕ} {D M : ℝ} (hk : 1 ≤ k) (hD : D ≤ (2:ℝ)^k)
    (hM : 0 ≤ M) (h : M ≤ (2:ℝ)^(17*k)) : D * (M+1) ≤ (2:ℝ)^(20*k) := by
  calc
    _ ≤ (2:ℝ)^k * ((2:ℝ)^(17*k)+1) := by gcongr
    _ ≤ (2:ℝ)^k * ((2:ℝ)^(17*k)*2) := by
      gcongr
      linarith [one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n := 17*k)]
    _ = (2:ℝ)^(k+17*k+1) := by rw [pow_succ,pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem run_good_of_allowance {a W k : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (hp : Correct plan) (hk : 1 ≤ k)
    (allowance : ∀ j, 2^j ≤ k → (recursionFactor plan : ℝ)^(j+1) ≤ 2^k) :
    RunAccurateAt hW plan k := by
  intro s hw hd hdepth hvol x hx
  let δ := (2:ℝ)^k * (2/2^fractionBits k)
  have hD := allowance s.level hdepth
  have err := paddedFault k hD
  have small : (recursionFactor plan:ℝ)^(s.level+1)*δ ≤ 1 :=
    err.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have fault : Real.sqrt ((2^(2*k):ℕ):ℝ) * ((2:ℝ)/2^fractionBits k) ≤ δ := by
    dsimp only [δ]
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 2 k, pow_mul, Real.sqrt_sq (by positivity)]
  have step := run_accurate hW plan hp (2^(2*k)) (fractionBits k) (2^(20*k)) δ
    (by positivity) (by dsimp [δ] <;> positivity) fault s hd hvol (hw ▸ gridRoom k) small
  obtain ⟨good,close⟩ := step x _ le_rfl (paddedRoom hk hD (norm_nonneg _) hx)
  exact ⟨good,close.trans err⟩

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable working-range threshold for a recursive Walsh template

The input is a natural upper bound on the template's one-level growth factor.
Above the threshold every level reached at address width `k` has enough
rounding precision and the fanout padding exponent fits in half of `k`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

theorem precisionCutoff_primrec : Primrec precisionCutoff :=
  KernelComputableAddress.primrec_pow (.const 2)
    (Primrec.nat_mul.comp (.const 4) (Primrec.nat_add.comp .id (.const 1)))

private theorem square_le_pow {q : ℕ} (hq : 4 ≤ q) : q*q ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    calc
      (q+1)*(q+1) ≤ 2*(q*q) := by nlinarith
      _ ≤ 2^q*2 := by omega

theorem precisionCutoff_pos (M : ℕ) : 0 < precisionCutoff M := Nat.pow_pos (by decide)

theorem half_budget_of_cutoff {M k : ℕ} (h : precisionCutoff M ≤ k) :
    (Nat.log 2 k+1)*M ≤ k/2 := by
  let q := Nat.log 2 k
  have hq : 4*(M+1) ≤ q := Nat.le_log_of_pow_le (by decide : 1<2) h
  have h4 : 4 ≤ q := by omega
  have hb : 2*((q+1)*M) ≤ q*q := by nlinarith [Nat.mul_le_mul_left q hq]
  have hk := (square_le_pow h4).trans (Nat.pow_log_le_self 2 (ne_of_gt ((precisionCutoff_pos M).trans_le h)))
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by dsimp only [q] at *; omega)

theorem depth_allowance_of_cutoff {C M k : ℕ} (hC : C ≤ M) (hk : precisionCutoff M ≤ k)
    (j : ℕ) (hj : 2^j ≤ k) : (C:ℝ)^(j+1) ≤ (2:ℝ)^k := by
  have hl := Nat.le_log_of_pow_le (by decide : 1<2) hj
  have hc : C ≤ 2^M := hC.trans (Nat.lt_two_pow_self (n:=M)).le
  have hExp : M*(j+1) ≤ k := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right M (Nat.succ_le_succ hl)).trans
      ((half_budget_of_cutoff hk).trans (Nat.div_le_self k 2))
  exact_mod_cast (calc
    C^(j+1) ≤ (2^M)^(j+1) := Nat.pow_le_pow_left hc _
    _ ≤ 2^k := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hExp)

theorem width_le_recursionFactor {a W : ℕ} (p : KernelPass.Plan (a+1) W W) :
    W ≤ recursionFactor p :=
  (Nat.le_add_right W 2).trans
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ (templateFactor p+1)))

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPaddingSetup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical padded spectator array from compact width parameters

The machine is given two short unary bit counts and the marked data records.
It computes its extra-record count and produces the entire padded array with
one saved tally for the final truncation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Padding

open IntegerMultiplication Code Space
open PaddingHeader (extra)

/-- Every added cell belongs to a complete spectator row. -/
theorem total (A : ℕ) {W k s : ℕ} (hW : 0 < W) (hs : s ≤ k) :
    2^k + extra A W k s = WalshPadding.paddedRows (2^(k-s)) W (WalshPadding.depth A s)*2^s := by
  have original : 2^k = 2^(k-s)*2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  rw [extra, original, ← Nat.add_mul, Nat.add_sub_of_le (WalshPadding.rows_le_paddedRows hW)]

end PhysicalWalsh.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered headers for the even Walsh pieces

At digit position `j`, the lower digits occupy twice the remainder modulo
`A^j` selected bits. Each of the next pieces consumes another `2*A^j` bits.
Both spectator counts in the resulting header refer to the same padded array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open PhysicalWalshNode

theorem digit_eq_get {A : ℕ} (hA : 1 < A) (s : ℕ) (j : Fin (walshPieceDigits A s).length) :
    digit A s j = (walshPieceDigits A s).get j := by
  rw [digit, ← Nat.getD_digits _ _ hA]
  change (walshPieceDigits A s).getD _ _ = _
  exact List.getD_eq_get _ _ j

theorem offset_succ (A s j t : ℕ) :
    offset A s j (t+1) = offset A s j t + grow A j := by
  unfold offset grow
  ring

theorem offset_next (A s j : ℕ) :
    offset A s j (digit A s j) = offset A s (j+1) 0 := by
  simp only [offset, digit, pow_succ, Nat.mod_mul, zero_mul, add_zero]
  ring

theorem offset_end {A : ℕ} (hA : 1 < A) (s : ℕ) :
    offset A s (walshPieceDigits A s).length 0 = 2*(s/2) := by
  have h : s/2 < A^(walshPieceDigits A s).length := Nat.lt_base_pow_length_digits hA
  simp [offset, Nat.mod_eq_of_lt h]

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceExecution
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded even-piece execution on the padded record stream

The semantic trajectory calls the recursive rounded program at every active
piece of the generated schedule. A representation guard is required at these
actual calls. The geometry supplies every fanout divisibility witness and
keeps the padded record count fixed across the whole sequence.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

theorem trajectory_succ {w : ℕ} (l : List Shape) (j : Fin l.length) (h : (l.get j).w=w)
    (x : ℕ → Dusk.Grain w) :
    trajectory hw p l x (j.val+1) = castRow h (run hw p (l.get j)
      (castRow h.symm (trajectory hw p l x j))) := by
  simp only [trajectory,j.isLt,↓reduceDIte,List.get_eq_getElem] at h ⊢
  simp only [h,↓reduceDIte]

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveExtent
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pointwise padding bounds from the selected and spectator bit counts -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace WalshPadding

theorem depth_le_log {A k s : ℕ} (hA : 2 ≤ A) (hk : 1 ≤ k) (hs : s ≤ k) :
    depth A s ≤ Nat.log 2 k := by
  have h : 2^(Nat.log A k) ≤ k :=
    (Nat.pow_le_pow_left hA _).trans (Nat.pow_log_le_self _ (by omega))
  exact (Nat.log_mono_right ((Nat.div_le_self s 2).trans hs)).trans (Nat.le_log_of_pow_le (by decide) h)

theorem batchModulus_le_pow_log {A k s : ℕ} (hA : 2 ≤ A) (hk : 1 ≤ k) (hs : s ≤ k) (W : ℕ) :
    W^(depth A s) ≤ 2^(Nat.log 2 k * W) := by
  calc
    W^(depth A s) ≤ (2^W)^(depth A s) := Nat.pow_le_pow_left W.lt_two_pow_self.le _
    _ = 2^(depth A s*W) := by rw [← pow_mul, mul_comm W]
    _ ≤ 2^(Nat.log 2 k*W) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right W (depth_le_log hA hk hs))

end WalshPadding

namespace PhysicalWalsh.Pieces

/-- A bound valid even with no spectator bits. The numerator may be padded
to a whole recursive batch, whose size is bounded separately. -/
theorem extent_le_of_log_budget {A W k s : ℕ} (hA : 2 ≤ A) (hW : 0 < W) (hk : 1 ≤ k)
    (hs : s ≤ k) (budget : Nat.log 2 k * W ≤ k) : extent A W k s ≤ 2^(2*k) := by
  let q := 2^(k-s)
  let M := W^WalshPadding.depth A s
  have hp : 0 < M := Nat.pow_pos hW
  have hm : M ≤ 2^k := (WalshPadding.batchModulus_le_pow_log hA hk hs W).trans
    (Nat.pow_le_pow_right (by decide) budget)
  have hceil : q ⌈/⌉ M ≤ q := (ceilDiv_le_iff_le_mul hp).mpr (Nat.le_mul_of_pos_left _ hp)
  calc
    extent A W k s ≤ (M*q)*2^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hceil)
    _ = M*2^k := by rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
    _ ≤ 2^k*2^k := Nat.mul_le_mul_right _ hm
    _ = 2^(2*k) := by rw [← pow_add,two_mul]

theorem extent_le_of_half_budget {A W k s : ℕ} (hA : 2 ≤ A) (hW : 0 < W) (hk : 1 ≤ k)
    (hs : s ≤ k) (budget : (Nat.log 2 k+1)*W ≤ k/2) : extent A W k s ≤ 2^(2*k) := by
  apply extent_le_of_log_budget hA hW hk hs
  rw [Nat.add_mul, one_mul] at budget
  omega

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPadProjection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates and Euclidean error for padded spectator rows

Padding appends entire zero rows to the original prefix. Truncation reads the
same low ordinals after the computation. Each spectator transform acts within
one row, so the original result survives projection even if rounded operations
introduced error on the extra rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Padding

open IntegerMultiplication
open scoped BigOperators

variable {n m e R : ℕ}

theorem extend_append {α : Type*} [Zero α] (x : Fin n → α) (e : ℕ) :
    extend (n+e) x = Fin.append x (fun _ : Fin e => 0) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [extend, j.isLt]
  · rw [Fin.append_right]; simp [extend, Fin.natAdd]

theorem meaning_zero (p w : ℕ) : Grid.meaning p w (0 : Dusk.Grain w) = 0 := by
  have f : Grid.focus w (0 : Grid.Cell) := by
    simp [Grid.focus, Grid.tiny]
  have e : Grid.aspect (0 : Dusk.Grain w) = 0 := by simpa using Grid.recovers _ f
  simp [Grid.meaning, e]

theorem norm_extend (n e : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    ‖(WithLp.toLp 2 (extend (n+e) (fun i => x i)) : EuclideanSpace ℂ _)‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]
  simp [extend_append]

/-- Arbitrary prefix lengths contract the Euclidean norm, including the
case in which the prefix is empty. -/
theorem norm_project (h : n ≤ m) (y : EuclideanSpace ℂ (Fin m)) :
    ‖(WithLp.toLp 2 (project h (fun i => y i)) : EuclideanSpace ℂ _)‖ ≤ ‖y‖ := by
  classical
  let inc : Fin n ↪ Fin m := ⟨Fin.castLE h, fun a b hab => Fin.ext (congrArg (fun z : Fin m => z.val) hab)⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  change (∑ i, ‖y (inc i)‖^2) ≤ ∑ i, ‖y i‖^2
  rw [← Finset.sum_map (Finset.univ : Finset (Fin n)) inc (fun j => ‖y j‖^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

theorem project_error (h : n ≤ m) (x y : EuclideanSpace ℂ (Fin m)) :
    ‖(WithLp.toLp 2 (project h (fun i => x i)) : EuclideanSpace ℂ _) -
      WithLp.toLp 2 (project h (fun i => y i))‖ ≤ ‖x-y‖ :=
  norm_project h (x-y)

end PhysicalWalsh.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRowFusion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fusion of adjacent Walsh fields in packed order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open Matrix Finset FlatWalshKernel
noncomputable section

private theorem join_val {hi lo : ℕ} (i : Fin (2^hi)) (j : Fin (2^lo)) :
    (joinBits hi lo (i,j)).val = 2^lo*i.val+j.val := by
  change j.val+2^lo*i.val = _
  omega

private theorem splitKernel {hi lo : ℕ} (u i : Fin (2^hi)) (v j : Fin (2^lo)) :
    BoxFin.flatWalsh univ (joinBits hi lo (u,v)) (joinBits hi lo (i,j)) =
      BoxFin.flatWalsh univ v j * BoxFin.flatWalsh univ u i := by
  rw [fullFlat, fullFlat, fullFlat, Fin.prod_univ_add]
  simp only [join_val, Fin.val_castAdd, Fin.val_natAdd,
    Nat.testBit_two_pow_mul_add _ v.isLt, Nat.testBit_two_pow_mul_add _ j.isLt]
  congr 1
  · apply prod_congr rfl
    intro p _
    simp [p.isLt]
  · apply prod_congr rfl
    intro p _
    simp

/-- A high field followed by its adjacent low field is exactly the Walsh
transform on their concatenation, for every positive trailing stride. -/
theorem activeRow_fuse (hi lo suffix : ℕ) (hs : 0 < suffix) (x : ℕ → ℂ) :
    activeRow lo suffix (activeRow hi (2^lo*suffix) x) =
      activeRow (lo+hi) suffix x := by
  funext n
  let m := 2^(lo+hi)
  let b : Fin suffix := ⟨n%suffix, Nat.mod_lt _ hs⟩
  let r : Fin m := ⟨n/suffix%m, Nat.mod_lt _ (by dsimp [m] <;> positivity)⟩
  let g := n/suffix/m
  obtain ⟨⟨u,v⟩,hu⟩ := (joinBits hi lo).surjective r
  have hn : n = (g*2^(lo+hi)+(joinBits hi lo (u,v)).val)*suffix+b.val := by
    rw [hu]
    change n = (n/suffix/m*m + n/suffix%m)*suffix + n%suffix
    rw [Nat.div_add_mod' _ _, Nat.div_add_mod' _ _]
  have joinForm (i : Fin (2^hi)) (j : Fin (2^lo)) :
      (g*2^(lo+hi)+(joinBits hi lo (i,j)).val)*suffix+b.val =
        ((g*2^hi+i.val)*2^lo+j.val)*suffix+b.val := by rw [join_val,pow_add]; ring
  have regroup (i : Fin (2^hi)) (j : Fin (2^lo)) :
      ((g*2^hi+i.val)*2^lo+j.val)*suffix+b.val =
        (g*2^hi+i.val)*(2^lo*suffix)+(j.val*suffix+b.val) := by ring
  have tail (j : Fin (2^lo)) : j.val*suffix+b.val < 2^lo*suffix := by
    have h := Nat.mul_le_mul_right suffix j.isLt
    calc
      _ < j.val*suffix+suffix := Nat.add_lt_add_left b.isLt _
      _ = (j.val+1)*suffix := by rw [Nat.add_mul, one_mul]
      _ ≤ _ := h
  conv_lhs => arg 4; rw [hn, joinForm]
  conv_rhs => arg 4; rw [hn]
  rw [activeRow_at _ _ hs, activeRow_at _ _ hs]
  rw [← (joinBits hi lo).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [regroup]
  change _ * activeRow hi (2^lo*suffix) x
    ((g*2^hi+u.val)*(2^lo*suffix)+(⟨j.val*suffix+b.val,tail j⟩ : Fin (2^lo*suffix)).val) = _
  rw [activeRow_at _ _ (Nat.mul_pos (Nat.two_pow_pos _) hs), Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [splitKernel, joinForm,regroup,mul_assoc]

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceIdeal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact action of the full Walsh piece schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open PhysicalWalshNode FlatWalshNode
noncomputable section

private theorem fold_chain {α β : Type*} (f : β → α → β) (y : ℕ → β) {m : ℕ}
    (xs : Fin m → α) (h : ∀ j : Fin m, f (y j) (xs j) = y (j.val+1)) :
    (List.ofFn xs).foldl f (y 0) = y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (fun i => xs i.castSucc) (fun i => h i.castSucc)]
    exact h (Fin.last m)

/-- Exact transform after all even pieces have acted, in their physical order.
The unresolved low bit, if present, is still a spectator. -/
theorem ideal_even (A W : ℕ) (hA : 1 < A) (hW : 0 < W) (k s w : ℕ) (x : ℕ → ℂ) :
    (schedule A W hW k s w).foldl (fun y p => idealRow A p y) x =
      activeRow (2*(s/2)) (2^(s%2)) x := by
  let partialRow (n : ℕ) := activeRow n (2^(s-n)) x
  have hstep (j t : ℕ) (ht : t < digit A s j) :
      idealRow A (shape A W hW k s w j t) (partialRow (offset A s j t)) =
        partialRow (offset A s j (t+1)) := by
    have hb := offset_add_grow_le ht
    let o := offset A s j t
    let L := grow A j
    have hpow : 2^(s-o) = 2^L*2^(s-o-L) := by
      rw [← pow_add]
      congr 1
      change s-offset A s j t = grow A j + (s-offset A s j t-grow A j)
      omega
    rw [offset_succ]
    change activeRow L (2^(s-o-L)) (activeRow o (2^(s-o)) x) =
      activeRow (o+L) (2^(s-(o+L))) x
    rw [hpow, activeRow_fuse _ _ _ (by positivity), Nat.add_comm L o, Nat.sub_add_eq]
  have hpart (j : ℕ) :
      (List.ofFn (fun t : Fin (digit A s j) => shape A W hW k s w j t)).foldl
        (fun y p => idealRow A p y) (partialRow (offset A s j 0)) =
          partialRow (offset A s (j+1) 0) := by
    rw [← offset_next]
    exact fold_chain _ (fun t => partialRow (offset A s j t)) _ (fun t => hstep j t t.isLt)
  have hstart : partialRow (offset A s 0 0) = x := by simp [partialRow]
  rw [← hstart] at ⊢
  conv_rhs => rw [hstart]
  rw [schedule, List.foldl_flatten, fold_chain _ (fun j => partialRow (offset A s j 0)) _ (fun j => hpart j)]
  rw [offset_end hA, show s%2 = s-2*(s/2) by omega]

/-- The final zero- or one-bit transform closes the selected field. The
identity case and the direct normalized butterfly are both included. -/
theorem ideal_complete (A W : ℕ) (hA : 1 < A) (hW : 0 < W) (k s w : ℕ) (x : ℕ → ℂ) :
    activeRow (s%2) 1 ((schedule A W hW k s w).foldl (fun y p => idealRow A p y) x) =
      activeRow s 1 x := by
  rw [ideal_even A W hA hW]
  simpa only [mul_one, show s%2 + 2*(s/2) = s by omega] using
    activeRow_fuse (2*(s/2)) (s%2) 1 Nat.one_pos x

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSelectedMeaning
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected Walsh matrix realized by the complete contiguous schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open Matrix FlatWalshNode FlatWalshWindow PhysicalWalshNode
noncomputable section

/-- The ideal terminal one-bit pass is the same normalized pair operation
used by the rounded physical butterfly. -/
theorem odd_butterfly (x : ℕ → ℂ) (g : ℕ) (b : Bool) :
    activeRow 1 1 x (2*g + (if b then 1 else 0)) =
      (SynchronizedPair.w : ℂ)*FixedPoint.butterflySum b (x (2*g)) (x (2*g+1)) := by
  let j : Fin (2^1) := if b then 1 else 0
  have eq := activeRow_at 1 1 Nat.one_pos x g (0 : Fin 1) j
  simp_rw [FlatWalshKernel.fullFlat, Fin.prod_univ_one] at eq
  simp only [pow_one] at eq
  cases b <;>
    simp [j, FlatWalshKernel.bitFactor, FixedPoint.butterflySum, Nat.mul_comm g] at eq ⊢ <;>
    rw [eq] <;> ring

/-- On original packed addresses the completed action is the normalized
selected-bit matrix for the low contiguous field, including empty fields. -/
theorem activeRow_low (k s : ℕ) (hs : s ≤ k) (x : ℕ → ℂ) :
    (fun i : Fin (2^k) => activeRow s 1 x i.val) =
      BoxFin.flatWalsh (bits k s 0 (by omega)) *ᵥ (fun i => x i.val) := by
  funext z
  let P := k-s
  have width : P+s+0=k := by dsimp [P]; omega
  let K := BoxFin.flatWalsh (bits k s 0 (by omega))
  have ent p b y q c u : K (pack P s 0 k width ((p,b),y)) (pack P s 0 k width ((q,c),u)) =
      if p=q ∧ b=c then BoxFin.flatWalsh Finset.univ y u else 0 := by
    dsimp only [K]
    rw [flatWalsh_window]
    have hy := pack_split P s 0 k width p b y
    have hu := pack_split P s 0 k width q c u
    have ey : middle s 0 (pack P s 0 k width ((p,b),y)) = y := Fin.ext hy.2.1
    have eu : middle s 0 (pack P s 0 k width ((q,c),u)) = u := Fin.ext hu.2.1
    simp only [hy.2.2, hu.2.2, hy.1, hu.1, ey, eu, Fin.val_inj]
  have H := activeRow_window P s 0 k width 1 Nat.one_pos 0 0 x z K ent
  simpa only [pow_zero, one_mul, Fin.val_zero, zero_mul, zero_add, mul_one, add_zero,
    Matrix.mulVec, dotProduct] using H

/-- Matrix specification of the complete ordered traversal, on the
original array after discarding any extra spectator rows. -/
theorem ideal_selected (A W : ℕ) (hA : 1 < A) (hW : 0 < W) (k s w : ℕ) (hs : s ≤ k)
    (x : ℕ → ℂ) :
    (fun z : Fin (2^k) => activeRow (s%2) 1
      ((schedule A W hW k s w).foldl (fun y p => idealRow A p y) x) z.val) =
      BoxFin.flatWalsh (bits k s 0 (by omega)) *ᵥ (fun i => x i.val) := by
  rw [ideal_complete A W hA hW]
  exact activeRow_low k s hs x

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyStrong
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Error of the final odd butterfly on a perturbed even-layer output -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem roundBranch14 {k : ℕ} (sign : Bool) (x y c : Record k)
    (hx : ‖value k x‖ ≤ (2:ℝ)^(14*k)) (hy : ‖value k y‖ ≤ (2:ℝ)^(14*k))
    (hc : ‖value k c‖ ≤ 2) :
    ‖value k (normalizedBranch k sign x y c) -
      value k c * butterflySum sign (value k x) (value k y)‖ ≤ 1/(2:ℝ)^(70*k) := by
  let b := butterflySum sign (value k x) (value k y)
  have hb : ‖b‖ ≤ 2*(2:ℝ)^(14*k) := by
    have hs : ‖b‖ ≤ ‖value k x‖+‖value k y‖ := by
      cases sign
      · exact norm_add_le ..
      · exact norm_sub_le ..
    linarith
  have room : 4*(2:ℝ)^(14*k)*2^fractionBits k+2 < 2^componentBits k := by
    rw [fractionBits,componentBits,pow_succ,pow_add (2:ℝ) (96*k) 4]
    have mul : (2:ℝ)^(14*k)*2^(70*k)=2^(84*k) := by rw [←pow_add]; congr 1; omega
    have range : (2:ℝ)^(84*k)≤2^(96*k) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [mul,range,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := 96*k)]
  have hv : value k (butterflySum sign x y) = b := by
    apply butterflySum_value
    have := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2^fractionBits k)
    nlinarith only [this,room,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (14*k))
      (pow_nonneg (by norm_num : (0:ℝ)≤2) (fractionBits k))]
  have fit : ‖value k (butterflySum sign x y)*value k c‖ * (2:ℝ)^fractionBits k + 2 <
      2^componentBits k := by
    rw [norm_mul,hv]
    apply lt_of_le_of_lt _ room
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [mul_right_comm _ _ (2:ℝ), show (2:ℝ)*2=4 by norm_num] using
      mul_le_mul hb hc (norm_nonneg _) (by positivity)
  have e := Grid.confident (fractionBits k) (butterflySum sign x y) c fit
  change ‖value k (normalizedBranch k sign x y c) - value k (butterflySum sign x y)*value k c‖ ≤ _ at e
  rw [hv, mul_comm b] at e
  apply e.trans_eq
  rw [fractionBits, pow_succ]
  field_simp

/-- The shared scalar error is relative to the total norm of the exact
sum/difference array. Only fixed-point multiplication errors accumulate with
the square root of the number of output records. -/
theorem directWalshLayer_error55 {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1≤k)
    (hcard : Fintype.card (ι × Bool) ≤ 2^k) (x : ι × Bool → Record k) (c : Record k)
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(14*k))
    (hc : ‖value k c - (SynchronizedPair.w:ℂ)‖ ≤ 1/(2:ℝ)^(70*k)) :
    ‖recordArray (fun j : ι × Bool => normalizedBranch k j.2 (x (j.1,false)) (x (j.1,true)) c) -
      (WithLp.toLp 2 (fun j : ι × Bool => (SynchronizedPair.w:ℂ) *
        butterflySum j.2 (value k (x (j.1,false))) (value k (x (j.1,true)))) :
          EuclideanSpace ℂ (ι × Bool))‖ ≤ 1/(2:ℝ)^(55*k) := by
  let b : EuclideanSpace ℂ (ι × Bool) := WithLp.toLp 2 (fun j =>
    butterflySum j.2 (value k (x (j.1,false))) (value k (x (j.1,true))))
  have root : 0 < Real.sqrt 2 := by positivity
  have inv : (Real.sqrt 2:ℂ)*(SynchronizedPair.w:ℂ)=1 := by
    unfold SynchronizedPair.w
    norm_cast
    exact mul_inv_cancel₀ root.ne'
  have eqb : b = (Real.sqrt 2:ℂ) • directWalsh ι (recordArray x) := by
    ext j
    change _ = (Real.sqrt 2:ℂ)*((SynchronizedPair.w:ℂ)*_)
    rw [← mul_assoc, inv, one_mul]
    rfl
  have bn : ‖b‖ ≤ (3/2)*(2:ℝ)^(14*k) := by
    rw [eqb, norm_smul, LinearIsometry.norm_map, Complex.norm_real, Real.norm_eq_abs, abs_of_pos root]
    apply mul_le_mul _ hx (norm_nonneg _) (by norm_num)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have cs : ‖value k c‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (value k c) (SynchronizedPair.w:ℂ)
    have hs : SynchronizedPair.w ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold SynchronizedPair.w; positivity)] at h
    linarith [(div_le_one (by positivity : (0:ℝ)<2^(70*k))).mpr (one_le_pow₀ (by norm_num))]
  have entry (j : ι × Bool) : ‖value k (x j)‖ ≤ (2:ℝ)^(14*k) :=
    (PiLp.norm_apply_le (recordArray x) j).trans hx
  apply (phaseLayer_error_le (fun _ : ι × Bool => (SynchronizedPair.w:ℂ)) (fun _ => value k c) b _
    (by positivity) bn (fun _ => hc) (fun j => roundBranch14 j.2 _ _ c (entry _) (entry _) cs)).trans
  have hd : Real.sqrt (Fintype.card (ι × Bool)) ≤ (2:ℝ)^k := by
    have hN : (Fintype.card (ι × Bool):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hcard
    exact (Real.sqrt_le_sqrt hN).trans (Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ (by norm_num))))
  have dim : (2:ℝ)^k*2 ≤ 2^(14*k) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have margin : (3/2)*(2:ℝ)^(14*k) + Real.sqrt (Fintype.card (ι × Bool)) ≤ 2^(15*k) := by
    apply le_trans _ (pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (show 14*k+1≤15*k by omega))
    rw [pow_succ]
    linarith
  apply (mul_le_mul_of_nonneg_left margin (by positivity)).trans_eq
  rw [show 70*k = 55*k+15*k by omega, pow_add]
  field_simp

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOddCoordinates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinal coordinates of the physical odd Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication FixedPoint ButterflyTask FlatWalshNode
variable {k : ℕ}

noncomputable section


theorem ideal_at (hk : 1 ≤ k) (v : ℕ → ℂ) (j : Fin (2^k)) :
    ideal hk (WithLp.toLp 2 (fun i => v i.val)) j = activeRow 1 1 v j.val := by
  obtain ⟨⟨g,b⟩,rfl⟩ := (pack hk).surjective j
  change (SynchronizedPair.w : ℂ) * butterflySum ((pack hk).symm (pack hk (g,b))).2
    (v ((pack hk (((pack hk).symm (pack hk (g,b))).1,false))).val)
    (v ((pack hk (((pack hk).symm (pack hk (g,b))).1,true))).val) = _
  simp only [Equiv.symm_apply_apply, pack_val, Bool.false_eq_true, ite_false, if_false, add_zero, ite_true, if_true]
  exact (Pieces.odd_butterfly v g b).symm

theorem group_norm (hk : 1 ≤ k) (x : Fin (2^k) → Record k) :
    ‖recordArray (x ∘ pack hk)‖ = ‖recordArray x‖ := (ProductRecovery.pull (pack hk)).norm_map (recordArray x)

/-- A pair-coordinate error certificate with any threshold becomes an
identical error bound on increasing tape ordinals. -/
theorem output_error_of_direct (hk : 1 ≤ k) (x : Fin (2^k) → Record k) {ε : ℝ}
    (he : ‖recordArray (arrayOutput (x ∘ pack hk)) - directWalsh _
      (recordArray (x ∘ pack hk))‖ ≤ ε) :
    ‖recordArray (output hk x) - ideal hk (recordArray x)‖ ≤ ε := by
  rw [← (ProductRecovery.pull (pack hk).symm).norm_map] at he
  rwa [map_sub] at he

/-- Headroom for applying the terminal pair pass after an already-rounded
even traversal. -/
theorem output_error55 (hk : 1 ≤ k) (x : Fin (2^k) → Record k)
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(14*k)) :
    ‖recordArray (output hk x) - ideal hk (recordArray x)‖ ≤ 1/(2:ℝ)^(55*k) := by
  apply output_error_of_direct
  have card : Fintype.card (Fin (2^(k-1)) × Bool) ≤ 2^k := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using (span hk).le
  exact directWalshLayer_error55 hk card (x ∘ pack hk) _ ((group_norm hk x).trans_le hx)
    (butterflyCoefficient_error k)

end
end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOdd
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditional normalized butterfly on the terminal selected bit

After truncating the padded spectator rows, the last selected bit is the
low bit of the ordered record stream. The controller reads the parity of
the selected width from its unary tally and forwards the precision ruler to
the normalized butterfly precisely on the odd branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication Code Space FixedPoint Matrix

variable {I : Type} (k s : I → ℕ) (sel : ∀ i, s i ≤ k i)
  (x y : (i : I) → Fin (2^k i) → Record (k i))

noncomputable section

theorem finishIdeal_at {k s : ℕ} (hs : s ≤ k) (v : ℕ → ℂ) (j : Fin (2^k)) :
    finishIdeal k s (WithLp.toLp 2 (fun i => v i.val)) j =
      FlatWalshNode.activeRow (s%2) 1 v j.val := by
  by_cases h : s%2 = 1
  · have h1 : 1 ≤ k := by omega
    simpa [finishIdeal,h1,h] using ideal_at h1 v j
  · have h0 : s%2 = 0 := by omega
    simp [finishIdeal,h0]

/-- Arithmetic headroom and error for the terminal pass on an array that
already contains rounding error from the even sweep. -/
theorem finish_error55 {k : ℕ} (s : ℕ) (x : Fin (2^k) → Record k)
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(14*k)) :
    ‖recordArray (finish s x) - finishIdeal k s (recordArray x)‖ ≤ 1/(2:ℝ)^(55*k) := by
  by_cases h : 1 ≤ k ∧ s%2 = 1
  · simpa only [finish,finishIdeal,dite_eq_left h] using output_error55 h.1 x hx
  · simp [finish,finishIdeal,h]

/-- Carry the accumulated error from the even agenda through the final
isometry and identify the exact target as the selected Walsh matrix. -/
theorem complete_error (A W : ℕ) (hA : 1 < A) (hW : 0 < W) {k s : ℕ} (hs : s ≤ k)
    (w : ℕ) (u : ℕ → ℂ) (z : Fin (2^k) → Record k) (guard : ‖recordArray z‖ ≤ (2:ℝ)^(14*k))
    {e : ℝ} (prior : ‖recordArray z - WithLp.toLp 2 (fun j : Fin (2^k) =>
      ((Pieces.schedule A W hW k s w).foldl (fun y p => FlatWalshNode.idealRow A p y) u) j.val)‖ ≤ e) :
    ‖recordArray (finish s z) - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k s 0 (by omega)) *ᵥ (fun i => u i.val))‖ ≤
        1/(2:ℝ)^(55*k)+e := by
  let v := (Pieces.schedule A W hW k s w).foldl (fun y p => FlatWalshNode.idealRow A p y) u
  let a : EuclideanSpace ℂ (Fin (2^k)) := WithLp.toLp 2 (fun j : Fin (2^k) => v j.val)
  have exactTarget : finishIdeal k s a = WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k s 0 (by omega)) *ᵥ (fun i => u i.val)) := by
    apply PiLp.ext
    intro j
    exact (finishIdeal_at hs v j).trans
      (congrFun (Pieces.ideal_selected A W hA hW k s w hs u) j)
  rw [← exactTarget]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (finishIdeal k s (recordArray z)) _).trans
  apply add_le_add (finish_error55 s z guard)
  rwa [← map_sub,(finishIdeal k s).norm_map]

end
end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceSize
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform size bounds for the rounded Walsh-piece trajectory

The degrees and fanout are fixed independently of the address width.
Every selected width up to the address width is admitted, including zero
and the choice in which every address bit is selected.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open Filter Finset PhysicalWalshNode

/-- At most one even piece per pair of selected bits. -/
theorem schedule_length_le_half {A W : ℕ} (ha : 1 < A) (hw : 0 < W) (k s w : ℕ) :
    (schedule A W hw k s w).length ≤ s / 2 := by
  have h := Nat.ofDigits_digits A (s / 2)
  rw [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn] at h
  change (∑ j : Fin (walshPieceDigits A s).length, (walshPieceDigits A s).get j * A^j.val) = s/2 at h
  rw [← h]
  simp only [schedule, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    List.length_ofFn, digit_eq_get ha]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem schedule_length_le {A W : ℕ} (ha : 1 < A) (hw : 0 < W) (k s w : ℕ) :
    (schedule A W hw k s w).length ≤ s :=
  (schedule_length_le_half ha hw k s w).trans (Nat.div_le_self ..)

/-- Every reached level has at most the selected width available for its
binary recursion. -/
theorem level_pow_le {A W : ℕ} (ha : 1 < A) (hw : 0 < W) {k s w : ℕ} {u : Shape}
    (hu : u ∈ schedule A W hw k s w) : 2^u.level ≤ s := by
  obtain ⟨j, t, rfl⟩ := (mem_schedule hw k s w u).mp hu
  have h := offset_add_grow_le t.isLt
  change _ + 2*A^j.val ≤ s at h
  exact (Nat.pow_le_pow_left (show 2 ≤ A from ha) j.val).trans (by omega)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounding along the generated list of even Walsh pieces

The numerical trajectory here is the same trajectory used by the physical
sweep. The prefix bound supplies each invocation's range hypothesis at its
actual rounded input and hence proves every reached representation guard.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode

noncomputable section

private theorem resize_at (A N : ℕ) (s : Shape) (hc : count A s = N) (x : IdealRow) :
    resizeIso A N s hc (atWidth N x) = atWidth N (idealRow A s x) := by
  subst N
  exact (idealRow_isometry A s x).symm

private theorem gap_transport {A p N w : ℕ} (s : Shape) (hw : s.w = w) (hn : count A s = N)
    (x : ℕ → Dusk.Grain w) (z : Data s) :
    ‖atWidth N (decoded p (castRow hw z)) -
        atWidth N (idealRow A s (decoded p x))‖ =
      ‖nodeValues A p s z - nodeTarget A p s (castRow hw.symm x)‖ := by
  subst w N
  rfl

private theorem initial_transport {A p N w : ℕ} (s : Shape) (hw : s.w = w) (hn : count A s = N)
    (x : ℕ → Dusk.Grain w) :
    ‖atWidth N (decoded p x)‖ = ‖nodeValues A p s (castRow hw.symm x)‖ := by
  subst w N
  rfl

/-- Total rounded error and reachability of every scheduled piece, starting
with the represented padded stream in its original ordinal order. -/
theorem trajectory_bound {a W : ℕ} (ha : 1 < a+1) (hw : 0 < W) (plan : Plan (a+1) W W)
    (b : Root) (p : ℕ) {δ R : ℝ} (hd : 0 ≤ δ)
    (hR : ‖atWidth (b.size (a:=a) (W:=W)) (decoded p b.row)‖ +
      (b.pieces (a:=a) hw).length*δ ≤ R)
    (localStep : ∀ j : Fin (b.pieces (a:=a) hw).length,
      let u := (b.pieces hw).get j
      let x := b.reached hw plan ha j
      ‖nodeValues (a+1) p u x‖ ≤ R →
        Good hw plan u x ∧ ‖nodeValues (a+1) p u (run hw plan u x) - nodeTarget (a+1) p u x‖ ≤ δ) :
    b.Feasible hw plan ha ∧
      ‖atWidth (b.size (a:=a) (W:=W)) (activeRow (2*(b.s/2)) (2^(b.s%2)) (decoded p b.row))‖ =
        ‖atWidth (b.size (a:=a) (W:=W)) (decoded p b.row)‖ ∧
      ‖atWidth (b.size (a:=a) (W:=W)) (decoded p (b.stage hw plan (b.pieces (a:=a) hw).length)) -
        atWidth (b.size (a:=a) (W:=W)) (activeRow (2*(b.s/2)) (2^(b.s%2)) (decoded p b.row))‖ ≤
        (b.pieces (a:=a) hw).length*δ := by
  let A := a+1
  let N := b.size (a:=a) (W:=W)
  let l := b.pieces (a:=a) hw
  let v (j : ℕ) := atWidth N (decoded p (b.stage hw plan j))
  have geo (j : Fin l.length) := get_geometry hw ha b.k b.s b.w j
  let U (j : ℕ) : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
    if h : j < l.length then (resizeIso A N (l.get ⟨j,h⟩) (geo ⟨j,h⟩).2.1).toLinearIsometry
    else LinearIsometry.id
  have step (j : ℕ) (hj : j < l.length) (h : ‖v j‖ ≤ R) :
      Good hw plan (l.get ⟨j,hj⟩) (b.reached hw plan ha ⟨j,hj⟩) ∧
      ‖v (j+1) - U j (v j)‖ ≤ δ := by
    let ix : Fin l.length := ⟨j,hj⟩
    let u := l.get ix
    have w : u.w=b.w := (geo ix).1
    have n : count A u=N := (geo ix).2.1
    have ent := initial_transport (p:=p) u w n (b.stage hw plan j)
    obtain ⟨hg,he⟩ := localStep ix (ent ▸ h)
    refine ⟨hg,?_⟩
    change ‖atWidth N (decoded p (trajectory hw plan l b.row (j+1))) - U j (v j)‖ ≤ δ
    rw [trajectory_succ hw plan l ix w]
    simp only [U, hj, ↓reduceDIte, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [show v j = atWidth N (decoded p (b.stage hw plan j)) from rfl, resize_at]
    exact (gap_transport (p:=p) u w n _ _).trans_le he
  have bounds := fun j (hj : j ≤ l.length) =>
    roundedLayerPrefix_bound U v l.length hd hR (fun n hn h => (step n hn h).2) (j:=j) hj
  have target (j : ℕ) (hj : j ≤ l.length) :
      exactLayerPrefix U (v 0) j = atWidth N
        ((l.take j).foldl (fun y s => idealRow A s y) (decoded p b.row)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hl : j < l.length := by omega
      rw [exactLayerPrefix, ih (by omega), List.take_succ_eq_append_getElem hl,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [U, hl, ↓reduceDIte, LinearIsometryEquiv.coe_toLinearIsometry]
      exact resize_at ..
  refine ⟨fun j => (step j.val j.isLt (bounds j.val j.isLt.le).2).1, ?_, ?_⟩
  · have h := norm_exactLayerPrefix U (v 0) l.length
    rw [target _ le_rfl, List.take_length] at h
    simpa only [l,Root.pieces,A,ideal_even _ _ ha hw,v,Root.stage,trajectory] using h
  have h := (bounds l.length le_rfl).1
  rw [target _ le_rfl, List.take_length] at h
  simpa only [l, Root.pieces, A, ideal_even _ _ ha hw] using h

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceEstimate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Admissibility and error of the executed even Walsh schedule

The template and plan are fixed before the grid width is chosen. The uniform
threshold works for all selected widths and all represented padded inputs
in the multiplication transform's working range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces
open Filter IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode FixedPoint

noncomputable section

theorem even_accurate_of_bounds {a W k : ℕ} (ha : 1<a+1) (hw : 0<W) (plan : Plan (a+1) W W)
    (hk : 1 ≤ k)
    (node : RunAccurateAt hw plan k) (volume : ∀ s ≤ k, extent (a+1) W k s ≤ 2^(2*k)) :
    EvenAccurateAt ha hw plan k := by
  intro s hs x b N start hin
  let l := b.pieces (a:=a) hw
  have hl : l.length ≤ k := (schedule_length_le ha hw k s _).trans hs
  have small : (l.length:ℝ) * (1/(2:ℝ)^(68*k)) ≤ 1/(2:ℝ)^(67*k) := by
    have hn : l.length ≤ 2^k := hl.trans (Nat.lt_two_pow_self (n:=k)).le
    have hn' : (l.length:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hn
    calc
      _ ≤ (2:ℝ)^k * (1/2^(68*k)) := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by rw [show 68*k=67*k+k by omega,pow_add]; field_simp
  have hR : ‖atWidth N start‖ + (l.length:ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
    have unit : 1/(2:ℝ)^(67*k) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    calc
      _ ≤ (2:ℝ)^(13*k)+1 := add_le_add hin (small.trans unit)
      _ ≤ (2:ℝ)^(13*k+1) := by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n:=13*k)]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨fit,isom,gap⟩ := trajectory_bound ha hw plan b (fractionBits k) (by positivity) hR (by
    intro j u y ready
    have g := get_geometry hw ha k s (componentBits k) j
    exact node u g.1 g.2.2 ((level_pow_le ha hw (List.get_mem _ j)).trans hs)
      (g.2.1.trans_le (volume s hs)) y ready)
  exact ⟨fit,isom,gap.trans small⟩

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGroupedAccuracy
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical correctness of the physical grouped Walsh pass

The original records enter the same zero-padded root consumed by the
interpreter. Truncation is a contraction and the terminal pair pass is
unitary, so the two rounding budgets add in the original finite array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces
open Matrix Filter IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode FixedPoint

noncomputable section

private theorem pad_norm {k m : ℕ} (h : 2^k ≤ m) (x : ℕ → Record k) :
    ‖atWidth m (decoded (fractionBits k) (zeroAfter (2^k) x))‖ =
      ‖recordArray (fun j : Fin (2^k) => x j.val)‖ := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
  let v := recordArray (fun j : Fin (2^k) => x j.val)
  have eq : atWidth (2^k+e) (decoded (fractionBits k) (zeroAfter (2^k) x)) =
      WithLp.toLp 2 (Padding.extend (2^k+e) (fun j => v j)) := by
    apply PiLp.ext
    intro j
    change Grid.meaning _ _ (if j.val < 2^k then x j.val else 0) = _
    by_cases hj : j.val < 2^k
    · simp [Padding.extend,hj,v,recordArray,FixedPoint.value]
    · simp [Padding.extend,hj,Padding.meaning_zero]
  rw [eq]
  exact Padding.norm_extend _ _ v

private theorem budget {k : ℕ} (hk : 1 ≤ k) :
    1/(2:ℝ)^(55*k)+1/(2:ℝ)^(67*k) ≤ 1/(2:ℝ)^(50*k) := by
  have d (m : ℕ) (hm : 50*k+1 ≤ m) : 1/(2:ℝ)^m ≤ 1/(2:ℝ)^(50*k+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  refine (add_le_add (d _ (by omega)) (d _ (by omega))).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

theorem grouped_accurate_of_even {a W k : ℕ} (ha : 1<a+1) (hw : 0<W) (plan : Plan (a+1) W W)
    (hk : 1 ≤ k)
    (even : EvenAccurateAt ha hw plan k) :
    GroupedAccurateAt ha hw plan k := by
  intro s hs x hx
  let n := 2^k
  let m := extent (a+1) W k s
  have capacity : n ≤ m := by
    have h := Padding.total (a+1) hw hs
    exact (Nat.le_add_right _ _).trans_eq h
  let b := root k s x
  let u := decoded (fractionBits k) b.row
  let z := b.stage hw plan (b.pieces (a:=a) hw).length
  let zf := fun i : Fin n => z i.val
  let y := evenTarget s u
  have hn : ‖atWidth m u‖ = ‖recordArray (fun j : Fin n => x j.val)‖ := pad_norm capacity x
  obtain ⟨good,isom,err⟩ := even s hs b.row (hn.trans_le hx)
  have exactNorm : ‖atWidth n y‖ ≤ (2:ℝ)^(13*k) :=
    (Padding.norm_project capacity (atWidth m y)).trans ((isom.trans hn).trans_le hx)
  have prior : ‖recordArray zf - atWidth n y‖ ≤ 1/(2:ℝ)^(67*k) :=
    (Padding.project_error capacity (atWidth m (decoded (fractionBits k) z)) (atWidth m y)).trans err
  have guard : ‖recordArray zf‖ ≤ (2:ℝ)^(14*k) := by
    have unit : 1/(2:ℝ)^(67*k) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    calc
      _ ≤ ‖recordArray zf - atWidth n y‖ + ‖atWidth n y‖ := norm_le_norm_sub_add _ _
      _ ≤ 1+(2:ℝ)^(13*k) := add_le_add (prior.trans unit) exactNorm
      _ ≤ (2:ℝ)^(13*k+1) := by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n:=13*k)]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h := Odd.complete_error (a+1) W ha hw hs (componentBits k) u zf guard
    (e:=1/(2:ℝ)^(67*k)) (by rw [ideal_even _ _ ha hw]; exact prior)
  have onPrefix : (fun i : Fin n => u i.val) = (fun i => FixedPoint.value k (x i.val)) := by
    funext i
    change Grid.meaning _ _ (zeroAfter (2^k) x i.val) = _
    simp [zeroAfter,show i.val < 2^k from i.isLt]
  rw [onPrefix] at h
  exact ⟨good,h.trans (budget hk)⟩

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective admissibility and accuracy of the grouped Walsh transform

A single computable cutoff applies to every input, every selected width and
every node of the recursive computation using the specified template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open KernelPass PhysicalWalshNode

theorem grouped_accurate_of_cutoff {a W M k : ℕ} (ha : 1 < a+1) (hw : 0 < W)
    (plan : Plan (a+1) W W) (hp : Correct plan) (hC : recursionFactor plan ≤ M)
    (hk : precisionCutoff M ≤ k) : GroupedAccurateAt ha hw plan k := by
  have pos := (precisionCutoff_pos M).trans_le hk
  have hW := (width_le_recursionFactor plan).trans hC
  have budget := (Nat.mul_le_mul_left (Nat.log 2 k+1) hW).trans (half_budget_of_cutoff hk)
  exact grouped_accurate_of_even ha hw plan pos (even_accurate_of_bounds ha hw plan pos
    (run_good_of_allowance hw plan hp pos (depth_allowance_of_cutoff hC hk))
    (fun _ hs => extent_le_of_half_budget ha hw pos hs budget))

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveFactor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.leaf_zeroOpcode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable numerical error budget from the raw template

Each opcode receives an integer bound from its declared bank sizes and its
literal signed numerators. The product of these bounds controls the decoded
template, including malformed syntax and the parser's default zero bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open KernelPass KernelPass.ComputableSyntax KernelComputableDyadic PhysicalWalsh PhysicalWalshGrid

private theorem mass_lookup (l : List Code) (j : ℕ) :
    (coefficient (l.getD j zero)).1.natAbs ≤ mass l := by
  induction l generalizing j with
  | nil => simp [List.getD, coefficient, mass, zero]
  | cons c s ih =>
    cases j with
    | zero =>
      change ((c.1.1 : ℤ) - c.1.2).natAbs ≤ c.1.1 + c.1.2 + mass s
      exact (Int.natAbs_sub_le _ _).trans (Nat.le_add_right _ _)
    | succ j =>
      change (coefficient (s.getD j zero)).1.natAbs ≤ c.1.1+c.1.2+mass s
      exact (ih j).trans (Nat.le_add_left _ _)

private theorem mass_primrec : Primrec mass :=
  Primrec.list_foldr .id (.const 0)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))) (Primrec.snd.comp .snd)).to₂

private theorem budget_primrec : Primrec budget := by
  have a := primrec_arg.comp Primrec.id (.const 0)
  have b := primrec_arg.comp Primrec.id (.const 1)
  have v : Primrec (fun op : Op => mass op.2.2) := mass_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (.const 32) a)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp b (.const 1))
      (Primrec.nat_add.comp a (.const 1))) (Primrec.nat_add.comp v (.const 1)))

private theorem score_empty (a : ℕ) : score (Packed.empty (a+1)) = 5 := by
  simp [score,Packed.empty,templateFactor,numericalFactor,coefficientFactor,mixGain]

private theorem score_zero (a : ℕ) : score (Packed.zeroRow (a+1)) = 6 := by
  simp [score,Packed.zeroRow,templateFactor,numericalFactor,coefficientFactor,mixGain]

private theorem score_leaf (a : ℕ) (op : Op) : score (Packed.leaf (a+1) op) ≤ budget op := by
  have hM (j : ℕ) := mass_lookup op.2.2 j
  have limit (c : Fin (arg op 1) → Fin (arg op 0) → Coefficient)
      (hc : ∀ b i, (c b i).1.natAbs ≤ mass op.2.2) :
      mixGain c ≤ arg op 1 * arg op 0 * mass op.2.2 := by
    unfold mixGain
    calc
      _ ≤ ∑ _ : Fin (arg op 1), ∑ _ : Fin (arg op 0), mass op.2.2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => hc b i
      _ = _ := by simp [Nat.mul_assoc]
  have scale : KernelScaleNorm.gain (KernelComputableSelector.table (q := arg op 0) op.2.2) ≤ 1 + mass op.2.2 := by
    apply Nat.add_le_add_left
    exact Finset.sup_le fun s _ => hM _
  unfold Packed.leaf
  split
  · let c := fun (b : Fin (arg op 1)) (i : Fin (arg op 0)) => coefficient (op.2.2.getD (b.val*arg op 0+i.val) zero)
    have hc := limit c (fun b i => hM _)
    change arg op 0 + (mixGain c + 1) + 4 ≤ budget op
    unfold budget
    nlinarith
  · split
    · split
      · split
        · change 1 + (0+1) + 4 ≤ budget op
          unfold budget
          omega
        · rw [score_zero]; unfold budget; omega
      · rw [score_zero]; unfold budget; omega
    · split
      · change 1 + (KernelScaleNorm.gain (KernelComputableSelector.table (q := arg op 0) op.2.2) + 1) + 4 ≤ _
        have hmass : mass op.2.2 + 1 ≤ (arg op 1+1)*(arg op 0+1)*(mass op.2.2+1) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        unfold budget
        omega
      · split
        · split
          · change 1 + (0+1) + 4 ≤ budget op
            unfold budget
            omega
          · rw [score_zero]; unfold budget; omega
        · rw [score_empty]; unfold budget; omega

private theorem score_seq {a : ℕ} (p q : Packed (a+1)) : score (Packed.seq p q) ≤ score p * score q := by
  obtain ⟨i,o,p⟩ := p
  obtain ⟨j,k,q⟩ := q
  by_cases h : k = i
  · subst k
    simp only [Packed.seq]
    change j + (templateFactor p * (templateFactor q + 1)) + 4 ≤
      (i + templateFactor p + 4) * (j + templateFactor q + 4)
    nlinarith
  · rw [Packed.seq,dite_eq_right h,score_empty]
    unfold score
    nlinarith

private theorem score_parallel {a : ℕ} (p q : Packed (a+1)) :
    score (Packed.parallel p q) ≤ score p * score q := by
  change p.i+q.i+max (templateFactor p.plan) (templateFactor q.plan)+4 ≤
    (p.i + templateFactor p.plan + 4) * (q.i + templateFactor q.plan + 4)
  rw [Nat.max_def]
  split <;> nlinarith

private theorem step_le {a : ℕ} (op : Op) (s : List (Packed (a+1))) :
    stackWeight ((Packed.algebra (a+1)).step op s) ≤ budget op * stackWeight s := by
  have hb : 25 ≤ budget op := by unfold budget; omega
  have merge (f : Packed (a+1) → Packed (a+1) → Packed (a+1))
      (hf : ∀ p q, score (f p q) ≤ score p * score q) :
      stackWeight (f (s.getD 0 (Packed.empty _)) (s.getD 1 (Packed.empty _)) :: s.drop 2) ≤
        budget op * stackWeight s := by
    cases s with
    | nil =>
      simpa [stackWeight,score_empty] using
        (hf (Packed.empty _) (Packed.empty _)).trans (by simpa [score_empty] using hb : _ ≤ budget op)
    | cons p s =>
      cases s with
      | nil =>
        change score (f p (Packed.empty _)) * 1 ≤ budget op * (score p * 1)
        simp only [mul_one]
        calc
          _ ≤ score p * score (Packed.empty _) := hf p _
          _ = 5*score p := by rw [score_empty,mul_comm]
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      | cons q s =>
        change score (f p q) * stackWeight s ≤ budget op * (score p*(score q*stackWeight s))
        exact (Nat.mul_le_mul_right _ (hf _ _)).trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega))
  unfold Algebra.step
  split
  · exact merge Packed.seq score_seq
  · split
    · exact merge Packed.parallel score_parallel
    · exact Nat.mul_le_mul_right _ (score_leaf a op)

private theorem parse_score (a : ℕ) (ops : List Op) :
    score (Packed.decode (a+1) ops) ≤ 5 * wordWeight ops := by
  have run : stackWeight (ops.foldr (Packed.algebra (a+1)).step []) ≤ wordWeight ops := by
    induction ops with
    | nil => exact le_rfl
    | cons op w ih => exact (step_le op _).trans (Nat.mul_le_mul_left _ ih)
  have pos (s : List (Packed (a+1))) : 0 < stackWeight s := by
    induction s with
    | nil => exact Nat.zero_lt_one
    | cons p s ih => exact Nat.mul_pos (by unfold score; omega) ih
  generalize ht : ops.foldr (Packed.algebra (a+1)).step [] = s at run
  change score ((ops.foldr (Packed.algebra (a+1)).step []).getD 0 (Packed.empty _)) ≤ _
  rw [ht]
  cases s with
  | nil =>
    rw [List.getD_nil,score_empty]
    change 1 ≤ wordWeight ops at run
    omega
  | cons p ps =>
    change score p ≤ _
    change score p * stackWeight ps ≤ wordWeight ops at run
    exact ((Nat.le_mul_of_pos_right _ (pos _)).trans run).trans (by omega)

theorem rawFactor_primrec : Primrec rawFactor := by
  have word : Primrec wordWeight := Primrec.list_foldr .id (.const 1)
    (Primrec.nat_mul.comp (budget_primrec.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂
  exact Generator.primrecNatPow.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 5) (word.comp .snd)) (.const 2)) (.const 2)

/-- Every typed square plan decoded from the literal raw program has this
numerical amplification bound, including on recursively substituted children. -/
theorem recursionFactor_le_rawFactor {a W : ℕ} (ops : List Op) (p : Plan (a+1) W W)
    (h : Packed.decode (a+1) ops = ⟨W,W,p⟩) : recursionFactor p ≤ rawFactor (a+1,ops) := by
  have hle := parse_score a ops
  rw [h] at hle
  change W + templateFactor p + 4 ≤ _ at hle
  unfold recursionFactor rawFactor
  rw [pow_two]
  exact Nat.mul_le_mul (by dsimp; omega) (by dsimp; omega)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.leaf_zeroOpcode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Working precision for the actual templates selected by uniform search

The address width threshold is evaluated on the raw opcode list, including
its literal signed coefficients. It thereby supplies one computable function
of the scheduler index for the entire family of selected templates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open PhysicalWalshNode PhysicalWalsh.Pieces

theorem rawPrecisionCutoff_primrec : Primrec rawPrecisionCutoff :=
  precisionCutoff_primrec.comp rawFactor_primrec

theorem accurateTemplate_of_good {num den : ℕ} (r : Raw) (h : (interpreted r).Good num den) :
    AccurateTemplate num den (rawPrecisionCutoff r) r := by
  obtain ⟨A,ops⟩ := r
  cases A with
  | zero =>
    generalize hP : Packed.decode 0 ops = t
    obtain ⟨i,o,p⟩ := t
    by_cases he : o = i
    · subst o
      simp [interpreted,hP,Candidate.Good] at h
    · simp [interpreted,hP,packedCandidate,he,Candidate.Good] at h
  | succ a =>
    generalize hP : Packed.decode (a+1) ops = t
    obtain ⟨i,o,p⟩ := t
    by_cases he : o = i
    · subst o
      have hi : interpreted (a+1,ops) = ⟨a+1,i,p⟩ := by simp [interpreted,hP]
      rw [hi] at h
      obtain ⟨hA,hW,hp,hcalls⟩ := h
      change 5 ≤ a+1 at hA
      change 2 ≤ i at hW
      have ha : 1 < a+1 := by omega
      have hw : 0 < i := by omega
      refine ⟨a,i,ha,hw,p,rfl,hP,hi,hp,hcalls,?_⟩
      exact fun _ hk => grouped_accurate_of_cutoff ha hw p hp (recursionFactor_le_rawFactor ops p hP) hk
    · simp [interpreted,hP,packedCandidate,he,Candidate.Good] at h

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common effective selector for the physical and numerical Walsh kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax PhysicalWalshNode
open PhysicalWalsh PhysicalWalshContext Pieces GeneratorSyntax CommonRegisters

/-- Every accepted search record has the stated dimensions and *that same*
plan enjoys the strict recursive saving and the working precision certificate. -/
theorem selected_of_good {num den : ℕ} (r : Raw) (hg : (interpreted r).Good num den) :
    Nonempty (Selected num den r) := by
  obtain ⟨a,W,ha,hw,p,hA,hP,hI,hc,hs,hk⟩ := accurateTemplate_of_good r hg
  have dA : (dimensions r).1 = a := by simp [dimensions,hA]
  have dW : (dimensions r).2 = W := by
    change ((ComputableSyntax.Shape.algebra r.1).parse r.2).1.1 = W
    rw [hA,←Packed.decode_shape,hP]
    rfl
  have geA := hg.1
  have geW := hg.2.1
  rw [hI] at geA geW
  change 5 ≤ a+1 at geA
  change 2 ≤ W at geW
  have H : ∀ (b v : ℕ), b = a → v = W → ∃ (plan : Plan (b+1) v v) (lar : 5 ≤ b+1) (wid : 2 ≤ v),
      Packed.decode (b+1) r.2 = ⟨v,v,plan⟩ ∧ Correct plan ∧
      (plan.calls : ℝ)/v < ((b+1 : ℕ) : ℝ)^((num : ℝ)/den) ∧
      ∀ k ≥ rawPrecisionCutoff r, GroupedAccurateAt (a:=b) (by omega) (by omega) plan k := by
    rintro _ _ rfl rfl
    exact ⟨p,geA,geW,hP,hc,hs,hk⟩
  obtain ⟨plan,lar,wid,eqn,corr,save,acc⟩ := H _ _ dA dW
  exact ⟨⟨by simpa only [dA] using hA,lar,wid,plan,eqn,corr,save,acc⟩⟩

/-- Compile the actual raw templates supplied by a computable selector. Their
acceptance proofs also certify the rounded Walsh plans used in the traces. -/
theorem midpointWithFor_q684_oai {Z : Type} [Primcodable Z] (s : ℕ → Raw) (hs : Computable s)
    (good : ∀ j, (interpreted (s j)).Good (j+3) (2*(j+2)))
    (flat : Z × Raw → Op → Cmd) (effective : Effective ltr (Function.uncurry flat))
    (N : ℕ) (within : ∀ raw op, Within N (flat raw op)) :
    ∃ (emit : Z × ℕ → Cmd) (R d : ℕ), Computable (dimensions ∘ s) ∧ Computable (rawPrecisionCutoff ∘ s) ∧
      Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧ (∀ j, Within R (emit j)) ∧
      ∃ sel : (j : ℕ) → Selected (j+3) (2*(j+2)) (s j), ∀ (z : Z) (j : ℕ),
        let a := (dimensions (s j)).1
        let W := (dimensions (s j)).2
        ∀ (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ q, arena q ≤ scan q),
          (∀ q, allowance (a+1) d q ≤ arena q) →
          (∀ q, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) q ≤ arena q) →
          XorRuns (fun r => flat (z,r)) a W (s j).2 scan arena →
          Body (by have := (sel j).wide; change 0 < (dimensions (s j)).2; omega)
            (sel j).plan scan arena cost (emit (z,j)) := by
  obtain ⟨emit,R,d,ee,hR,hd,reg,run⟩ := plansWith flat effective N within
  let sel j := Classical.choice (selected_of_good (s j) (good j))
  refine ⟨fun k => emit (k.1,s k.2),R,d,primrec_dimensions_q684.to_comp.comp hs,rawPrecisionCutoff_primrec.to_comp.comp hs,
    ee.comp (Computable.fst.pair (hs.comp Computable.snd)),hR,hd,fun k => reg (k.1,s k.2),sel,?_⟩
  intro z j
  dsimp only
  intro scan arena cost cap fit route
  let t := sel j
  have key : ((dimensions (s j)).1+1,(s j).2) = s j := Prod.ext t.arity.symm rfl
  have exec := run z _ _ (s j).2 (show 0 < (dimensions (s j)).2 by have := t.wide; omega)
    t.plan t.decode scan arena cost cap fit route
  rw [key] at exec
  exact exec

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor_q684_oai := @OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor_q684_oai
