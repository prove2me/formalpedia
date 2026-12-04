-- Prove2me | solution 2 for OAI.Computability.NearSquareRoot.uniformIntegerMultiplication
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:56:41.854876+00:00
-- url     : https://prove2.me/submissions/7f1033b8-2bf4-4efb-89be-0ad092535f65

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
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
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
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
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
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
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
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_c1.hex_d1.Def_OAIQ684N029
import Theorems.hex_f2.hex_66.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_permutationProcedure_q684
import Theorems.hex_d0.hex_a8.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_uniform_of_procedures_q684
import Theorems.hex_ad.hex_e5.Thm_OAI_Computability_NearSquareRoot_FixedLayer_effectiveWalshProfile_q684
import Theorems.hex_f3.hex_06.Thm_OAI_Computability_NearSquareRoot_InterchangeROMFamily_exists_native_family_q684
import Theorems.hex_85.hex_a4.Thm_OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_midpointWithFor_q684
import Theorems.hex_27.hex_be.Thm_OAI_Computability_NearSquareRoot_PhysicalWalshEffectiveRoutes_profilesFromRectangle_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_Asymptotic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The exponent in the uniform multiplication bound

Here `T n` is a single worst-case step count. Constants and length thresholds
may depend on the accuracy requested for the exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter
open scoped Topology

theorem tendsto_logScale : Tendsto logScale atTop atTop :=
  tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Half the available excess exponent absorbs the multiplicative constant. -/
theorem AllEpsilonBounds.eventually_le {T : ℕ → ℕ} (h : AllEpsilonBounds T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (T n : ℝ) ≤ n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
  have hp : 0 < ε / 2 := half_pos hε
  obtain ⟨C, _, hC⟩ := h (ε / 2) hp
  have hpow : Tendsto (fun n => logScale n ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_logScale
  filter_upwards [hC, hpow.eventually_ge_atTop C,
    tendsto_logScale.eventually_gt_atTop 0] with n hn hCn hpos
  calc
    (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε / 2) := hn
    _ ≤ logScale n ^ (ε / 2) * n * logScale n ^ ((1 : ℝ) / 2 + ε / 2) := by
      gcongr
    _ = n * (logScale n ^ (ε / 2) * logScale n ^ ((1 : ℝ) / 2 + ε / 2)) := by ring
    _ = n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
      rw [← Real.rpow_add hpos]
      congr 2
      ring

theorem allEpsilonBounds_iff_vanishingExponentBound (T : ℕ → ℕ) :
    AllEpsilonBounds T ↔ VanishingExponentBound T := by
  constructor
  · intro h
    -- The positive part also works when the actual time is smaller than the
    -- leading square-root bound or even zero.
    let ratio (n : ℕ) : ℝ := max 1 ((T n : ℝ) / n)
    let δ (n : ℕ) : ℝ := max 0 (Real.logb (logScale n) (ratio n) - 1 / 2)
    have hratio (n : ℕ) : 0 < ratio n := zero_lt_one.trans_le (le_max_left ..)
    refine ⟨δ, tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      exact .of_forall fun n => ha.trans_le (le_max_left ..)
    · intro ε hε
      have hp := half_pos hε
      filter_upwards [h.eventually_le hp, tendsto_logScale.eventually_gt_atTop 1,
        eventually_gt_atTop (0 : ℕ)] with n hT hb hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog : Real.logb (logScale n) (ratio n) ≤ 1 / 2 + ε / 2 := by
        apply (Real.logb_le_iff_le_rpow hb (hratio n)).mpr
        refine max_le (Real.one_le_rpow hb.le (by linarith)) ?_
        exact (div_le_iff₀ hn').mpr (by simpa [mul_comm] using hT)
      change max 0 (Real.logb (logScale n) (ratio n) - 1 / 2) < ε
      exact max_lt hε (by linarith)
    · filter_upwards [tendsto_logScale.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℕ)]
        with n hb hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog : Real.logb (logScale n) (ratio n) ≤ 1 / 2 + δ n := by
        have := le_max_right 0 (Real.logb (logScale n) (ratio n) - 1 / 2)
        dsimp only [δ]
        linarith
      have hquot := (le_max_right 1 ((T n : ℝ) / n)).trans
        ((Real.logb_le_iff_le_rpow hb (hratio n)).mp hlog)
      simpa [mul_comm] using (div_le_iff₀ hn').mp hquot
  · rintro ⟨δ, hδ, hT⟩ ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hT, hδ.eventually_le_const hε, tendsto_logScale.eventually_ge_atTop 1]
      with n hn hδn hb
    rw [one_mul]
    exact hn.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (Nat.cast_nonneg _))

/-- At a fixed nonnegative exponent, one larger constant covers every positive
width. The original natural clock is kept for the finitely many short inputs. -/
theorem fixedExponentBound_forall_pos {T : ℕ → ℕ} {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 < C)
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ C * n * logScale n ^ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ K * n * logScale n ^ γ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hT
  let M : ℕ := ∑ i ∈ Finset.range N, T i
  refine ⟨max C M, hC.trans_le (le_max_left ..), ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ logScale n := by
    unfold logScale
    linarith [Real.log_nonneg hn']
  have hpow : 1 ≤ logScale n ^ γ :=
    Real.one_le_rpow hb hγ
  by_cases hl : N ≤ n
  · exact (hN n hl).trans (by gcongr; exact le_max_left ..)
  · have hm : T n ≤ M := Finset.single_le_sum (f := T)
        (fun i _ => Nat.zero_le (T i)) (Finset.mem_range.mpr (by omega : n < N))
    have hbound : (T n : ℝ) ≤ max C (M : ℝ) :=
      (show (T n : ℝ) ≤ M by exact_mod_cast hm).trans (le_max_right ..)
    calc
      (T n : ℝ) ≤ max C (M : ℝ) := hbound
      _ = max C (M : ℝ) * 1 * 1 := by ring
      _ ≤ max C (M : ℝ) * n * logScale n ^ γ := by gcongr

/-- For natural step counts, the constant can cover every positive input length. -/
theorem allEpsilonBounds_iff_forall_pos (T : ℕ → ℕ) :
    AllEpsilonBounds T ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hT⟩ := h ε hε
    exact fixedExponentBound_forall_pos (by linarith) hC hT
  · intro h ε hε
    obtain ⟨C, hC, hT⟩ := h ε hε
    exact ⟨C, hC, (eventually_gt_atTop 0).mono hT⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Orienting a row schedule for a physical address pullback -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
noncomputable section

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

theorem permuteNative_pullback {k : ℕ} (q : Equiv.Perm (Fin k)) :
    PositionProgram.permuteNative q = flatBitPullback q :=
  eq_flatBitPullback _ _ fun y j => congrFun (PositionProgram.permuteNative_bits q y) j

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_VisitedCells
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct physical cells visited by a deterministic multitape execution -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- Two halting traces from the same start must take the same time and have the same endpoint. -/
theorem halting_trace_unique {X : Type*} {step : X → Option X} {x y z : X}
    {n m : ℕ} (hy : Trace step x n y) (halt_y : step y = none)
    (hz : Trace step x m z) (halt_z : step z = none) : n = m ∧ y = z := by
  induction hy generalizing m z with
  | nil x =>
    cases hz with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ => rw [halt_y] at h; contradiction
  | @cons x a y n hxa _ ih =>
    cases hz with
    | nil => rw [halt_z] at hxa; contradiction
    | @cons _ b _ k hxb hb =>
      have hab : a = b := Option.some.inj (hxa.symm.trans hxb)
      subst b
      obtain ⟨rfl, rfl⟩ := ih halt_y hb halt_z
      exact ⟨rfl, rfl⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

namespace ClosedRuns

variable {c : Cmd} {time space : X → ℕ}

theorem mono {time' space' : X → ℕ} (h : ClosedRuns c time space q r)
    (ht : ∀ x, time x ≤ time' x) (hs : ∀ x, space x ≤ space' x) : ClosedRuns c time' space' q r := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun x env p b hb => ?_⟩
  have t := Nat.mul_le_mul_left C (Nat.succ_le_succ (ht x))
  have s := Nat.mul_le_mul_left C (Nat.succ_le_succ (hs x))
  exact (h x env p b hb).mono t (Nat.add_le_add_left s b) s

end ClosedRuns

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

end Runs

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRecursion
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing a finite Walsh program under a recursive call

Each recursive request consists of one tag followed by its serialized bank. The
fixed program reads the tag, executes the base or template command, and returns
to the caller. The environment supplied to the template certifies actual jumps
to this same program on strictly smaller widths. The template may issue any
fixed number of calls on data computed by earlier calls.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

namespace RecSpec
variable {X U : Type*} (d : RecSpec X U)

private theorem taggedCap {p : Deck} {cap : ℕ} {x : Tree} (bit : Bool)
    (h : DeckCap cap (pile 0 x p)) : DeckCap (cap+2) (pile 0 (.fork (.atom bit) x) p) := by
  intro j
  have hj := h j
  by_cases e : j = 0
  · subst j
    simp only [letters_here, List.length_append, Tree.spell_length, Tree.count] at *
    omega
  · simp only [pile_far _ _ (Ne.symm e)] at *
    omega

private theorem dispatch {p : Deck} {env : Env} {c e : Cmd} {q r : Tree} {b t s : ℕ} (bit : Bool)
    (h : BoundedFits env (bif bit then e else c) (pile 0 q p) (pile 0 r p) t (b+s) s) :
    BoundedFits env (Space.decodeBit c e) (pile 0 (.fork (.atom bit) q) p) (pile 0 r p)
      (t+8) (b+(s+2)) (s+2) := by
  have h' := h.mono le_rfl (by omega : b+s ≤ b+(s+2)) (by omega : s ≤ s+2)
  obtain ⟨_,_,run⟩ := h
  have hc : DeckCap (b+(s+2)) (pile 0 (.fork (.atom bit) q) p) := by
    simpa only [Nat.add_assoc] using taggedCap bit (show DeckCap (b+s) _ from run.start)
  exact BoundedFits.decodeBit h' hc (by omega)

/-- One fixed tied command works at every level. Its code and local constant
are selected before either resource recurrence is supplied. -/
theorem tieNamed {calls : ℕ} (baseCmd stepCmd : Cmd)
    (one : ClosedRuns baseCmd (fun x : d.Base => d.scan (d.world x.val))
      (fun x => d.arena (d.world x.val)) (fun x => d.payload x.val) (fun x => d.reply x.val))
    (step : Runs stepCmd d.meter calls (fun x : d.Step => d.world x.val)
      (fun x => d.payload x.val) (fun x => d.reply x.val)) :
    ∃ C : ℕ, ∀ T S : U → ℕ, d.Recurrence calls C T S →
      ∀ x env p b, DeckCap b p → BoundedFits env (.tie (Space.decodeBit baseCmd stepCmd)) (pile 0 (d.query x) p) (pile 0 (d.reply x) p)
        (T (d.world x)) (b + S (d.world x)) (S (d.world x)) := by
  obtain ⟨B,runBase⟩ := one
  obtain ⟨D,runStep⟩ := step
  let body := Space.decodeBit baseCmd stepCmd
  let C := B+D+10
  refine ⟨C,fun T S budget x env => ?_⟩
  have pos (v : U) : 1 ≤ T v := by
    by_cases isBase : d.level v = 0
    · have := budget.baseTime v isBase
      dsimp only [C] at this; rw [Nat.add_mul] at this; omega
    · have := budget.stepTime v (by omega)
      dsimp only [C] at this; rw [Nat.add_mul] at this; omega
  have run (x : X) : ∀ p b, DeckCap b p → BoundedFits (body :: env) body
      (pile 0 (d.query x) p) (pile 0 (d.reply x) p)
      (T (d.world x)-1) (b + S (d.world x)) (S (d.world x)) := by
    induction x using (measure (d.level ∘ d.world)).wf.induction with
    | h x ih =>
      intro p b hp
      by_cases isBase : d.level (d.world x) = 0
      · have baseRun := runBase ⟨x,isBase⟩ (body :: env) p b hp
        have branch := dispatch (c := baseCmd) (e := stepCmd) false baseRun
        dsimp only at branch
        have tm := budget.baseTime _ isBase
        have sp := budget.baseSpace _ isBase
        simp only [C, Nat.add_mul] at tm sp
        simpa only [query, isBase, Nat.lt_irrefl, decide_false, body] using
          branch.mono (time' := T (d.world x)-1) (by omega) (cap' := b + S (d.world x)) (by omega)
            (depth' := S (d.world x)) (by omega)
      · have greater : 0 < d.level (d.world x) := by omega
        have perm : d.meter.permit (body :: env) (d.world x) (budget.childTime (d.world x))
            (budget.childSpace (d.world x)) := by
          intro y hy p' b' hp'
          have childRun := ih y (d.decreases hy) p' b' hp'
          have ht := budget.boundsTime hy
          have hs := budget.boundsSpace hy
          have := pos (d.world y)
          exact childRun.again0.mono (by omega) (Nat.add_le_add_left hs _) hs
        have stepRun := runStep ⟨x,greater⟩ (body :: env) _ _ perm p b hp
        have branch := dispatch (c := baseCmd) (e := stepCmd) true stepRun
        have tm := budget.stepTime _ greater
        have sp := budget.stepSpace _ greater
        simp only [C, Nat.add_mul] at tm sp
        simp only [meter] at branch
        simpa only [query, greater, decide_true, body] using
          branch.mono (time' := T (d.world x)-1) (by omega) (cap' := b + S (d.world x)) (by omega)
            (depth' := S (d.world x)) (by omega)
  intro p b hp
  exact ((run x p b hp).tie).mono (by have := pos (d.world x); omega) le_rfl le_rfl

end RecSpec
end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedWalsh
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resource recurrences for a selected-bit Walsh piece

At level `j` the transform acts on `2 * A^j` bits. A recursive node makes
`σ` calls, each on one stream of volume `V/W`. Setup is charged at every
node. The time bound uses all the children, while the space bound accounts
for a single active path with parked parent streams.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter Finset

theorem walsh_piece_time_bound {A W σ : ℕ} {ρ C : ℝ}
    (hA : 1 ≤ A) (hW : 0 < W) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hsaving : (σ : ℝ) / W < (A : ℝ) ^ ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L P : ℝ), 0 ≤ L → 0 ≤ P → ∀ T : ℕ → ℝ → ℝ,
    WalshPieceRecurrence A W σ ρ C L P T →
    ∀ j V, 0 ≤ V →
      T j V ≤ B * L * V * ((2 : ℝ) * (A : ℝ)^j)^ρ + P * (σ + 1 : ℝ)^j := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  let r := (A : ℝ) ^ ρ
  let b := (σ : ℝ) / W
  have hr : 1 ≤ r := Real.one_le_rpow hA' hρ
  have hb : 0 ≤ b := by dsimp [b] <;> positivity
  have hgap : 0 < r - b := sub_pos.mpr hsaving
  let B := 2 * C * r / (r - b)
  have hB : 0 ≤ B := by dsimp only [B] <;> positivity
  have heq : B * (r - b) = 2 * C * r := (div_mul_cancel₀ _ hgap.ne')
  have hBlarge : 2 * C ≤ B := by nlinarith [mul_nonneg hB hb]
  refine ⟨B, hB, ?_⟩
  intro L P hL hP T hT j
  induction j with
  | zero =>
    intro V hV
    simp only [pow_zero, mul_one]
    have htwo : 1 ≤ (2 : ℝ)^ρ := Real.one_le_rpow (by norm_num) hρ
    calc
      T 0 V ≤ C * L * V * (1 + (2 : ℝ)^ρ) + P := hT.base V hV
      _ ≤ C * L * V * (2 * (2 : ℝ)^ρ) + P := by gcongr; linarith
      _ ≤ B * L * V * (2 : ℝ)^ρ + P := by
        rw [show C * L * V * (2 * (2 : ℝ)^ρ) = (2*C) * L * V * (2 : ℝ)^ρ by ring]
        gcongr
  | succ j ih =>
    intro V hV
    let a := ((2 : ℝ) * (A : ℝ)^j)^ρ
    have ha : 1 ≤ a := Real.one_le_rpow
      (by nlinarith [one_le_pow₀ hA' (n := j)] : 1 ≤ (2 : ℝ) * (A : ℝ)^j) hρ
    have hnext : ((2 : ℝ) * (A : ℝ)^(j+1))^ρ = a*r := by
      rw [pow_succ, ← mul_assoc, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
    have hchild := ih (V / W) (div_nonneg hV hW'.le)
    have hlocal : 1 + a*r ≤ 2 * (a*r) := by nlinarith [one_le_mul_of_one_le_of_one_le ha hr]
    have hvolume : (σ : ℝ) * (B * L * (V / W) * a) = b * B * L * V * a := by
      dsimp [b]
      ring
    have hscale : 2*C*r + b*B = B*r := by linarith only [heq]
    calc
      T (j+1) V ≤ C * L * V * (1 + a*r) + P + σ * T j (V / W) := by
        simpa only [hnext] using hT.step j V hV
      _ ≤ C * L * V * (2 * (a*r)) + P +
          σ * (B * L * (V / W) * a + P * (σ + 1 : ℝ)^j) := by gcongr
      _ = (2*C*r + b*B) * L * V * a + P + σ * (P * (σ + 1 : ℝ)^j) := by
        rw [mul_add, hvolume]
        ring
      _ ≤ B * L * V * ((2 : ℝ) * (A : ℝ)^(j+1))^ρ + P * (σ + 1 : ℝ)^(j+1) := by
        rw [hscale, hnext, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) σ] : 1 ≤ (σ + 1 : ℝ)) (n := j)) hP]

/-- The parent keeps auxiliary streams of total volume at most `C*V`.
Sibling calls reuse the same cells, so space recurses on one child. -/
theorem walsh_piece_space_bound {W : ℕ} {C P : ℝ}
    (hW : 2 ≤ W) (hC : 0 ≤ C)
    (S : ℕ → ℝ → ℝ)
    (base : ∀ V, 0 ≤ V → S 0 V ≤ C*V + P)
    (step : ∀ j V, 0 ≤ V → S (j+1) V ≤ C*V + P + S j (V/W)) :
    ∀ j V, 0 ≤ V → S j V ≤ 2*C*V + (j+1 : ℝ)*P := by
  have hW' : (2 : ℝ) ≤ W := by exact_mod_cast hW
  intro j
  induction j with
  | zero =>
    intro V hV
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact (base V hV).trans (by nlinarith)
  | succ j ih =>
    intro V hV
    have hwpos : 0 < (W : ℝ) := by linarith
    have hchild := ih (V/W) (div_nonneg hV hwpos.le)
    have hhalf : V/W ≤ V/2 := div_le_div_of_nonneg_left hV (by norm_num) hW'
    calc
      S (j+1) V ≤ C*V + P + S j (V/W) := step j V hV
      _ ≤ C*V + P + (2*C*(V/2) + (j+1 : ℝ)*P) := by
        gcongr
        exact hchild.trans (by gcongr)
      _ = 2*C*V + (↑(j+1) + 1 : ℝ)*P := by push_cast <;> ring

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCharges
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer clocks and arena sizes for the recursive Walsh program

A body calls each child with an integral clock and stack allowance. Rounding the
local real upper bound down preserves every integral instruction count, so the
analytic recurrence applies without a new rounding charge at each child.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

theorem localTime_mono {A : ℕ} {ρ c L P : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (j : ℕ) :
    Monotone (localTime A ρ c L P j) := by
  intro V V' h
  unfold localTime
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (mul_nonneg hc hL)) (by positivity)) le_rfl

theorem localSpace_mono {c P : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    Monotone (localSpace c P j) := fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h hc) le_rfl

/-- The integer clock used by the physical program meets the real recurrence
in the analytic cost theorem. -/
theorem charge_time_recurrence {A W calls : ℕ} {ρ c L P : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hP : 0 ≤ P) :
    WalshPieceRecurrence A W calls ρ c L P
      (fun j V => (charge W calls (localTime A ρ c L P) j V : ℝ)) where
  base V hV := by
    simpa only [charge, localTime, pow_zero, mul_one] using
      (Nat.floor_le (show 0 ≤ localTime A ρ c L P 0 V by unfold localTime; positivity))
  step j V hV := by
    simp only [charge, Nat.cast_add, Nat.cast_mul]
    exact add_le_add (Nat.floor_le (show 0 ≤ localTime A ρ c L P (j+1) V by
      unfold localTime; positivity)) le_rfl

theorem charge_space_base {W : ℕ} {c P V : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hV : 0 ≤ V) :
    (charge W 1 (localSpace c P) 0 V : ℝ) ≤ c*V+P := by
  change (⌊c*V+P⌋₊ : ℝ) ≤ c*V+P
  exact Nat.floor_le (by positivity)

theorem charge_space_step {W : ℕ} {c P V : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (j : ℕ) : (charge W 1 (localSpace c P) (j+1) V : ℝ) ≤
      c*V+P + (charge W 1 (localSpace c P) j (V/W) : ℝ) := by
  simp only [charge, one_mul, Nat.cast_add, localSpace]
  exact add_le_add (Nat.floor_le (show 0 ≤ c*V+P by positivity)) le_rfl

variable {X U K : Type*} {d : RecSpec X U} {W calls C : ℕ}

/-- The same charged natural budgets satisfy the closed-form time estimate
uniformly over overhead and setup. -/
theorem charge_time_bound {A W calls : ℕ} {ρ c : ℝ} (ha : 1 ≤ A) (hw : 0 < W)
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (saving : (calls : ℝ)/W < (A : ℝ)^ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L P : ℝ, 0 ≤ L → 0 ≤ P → ∀ j V, 0 ≤ V →
      (charge W calls (localTime A ρ c L P) j V : ℝ) ≤
        B*L*V*((2:ℝ)*(A:ℝ)^j)^ρ + P*(calls+1:ℝ)^j := by
  obtain ⟨B,hB,bound⟩ := walsh_piece_time_bound ha hw hρ hc saving
  exact ⟨B,hB,fun L P hL hP => bound L P hL hP _ (charge_time_recurrence hc hL hP)⟩

theorem charge_space_bound {W : ℕ} {c P : ℝ} (hw : 2 ≤ W) (hc : 0 ≤ c) (hP : 0 ≤ P)
    (j : ℕ) (V : ℝ) (hV : 0 ≤ V) :
    (charge W 1 (localSpace c P) j V : ℝ) ≤ 2*c*V + (j+1:ℝ)*P :=
  walsh_piece_space_bound hw hc (fun j V => (charge W 1 (localSpace c P) j V : ℝ))
    (fun _ => charge_space_base hc hP) (fun j _ h => charge_space_step hc hP h j) j V hV

open IntegerMultiplication Code Space

end PhysicalWalsh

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

theorem good_base {s : Shape} {x : Data s} (hs : s.level=0) (hg : Good hW p s x) : baseGuard s x := by
  simpa only [Good, hs, goodWith] using hg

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

theorem scale_exact (A : ℕ) (s : Shape) :
    scale A s = 2*(s.level + grow A s.level + (s.w+1) + Nat.clog 2 (s.pref+1) + Nat.clog 2 (s.suff+1))+9 := by
  simp only [scale, wire, size_prod, size_tally, binary, Bits.size_word,tally_length, Bits.phrase_length] <;> ring

variable (A W : ℕ)

private theorem groups_le (W : ℕ) (s : Shape) : groups W s ≤ s.pref :=
  max_le s.pref_pos (Nat.div_le_self _ _)

/-- At any occupied recursive node, a global record-capacity bound gives a
linear bound on the compact descriptor scale, independent of the level. -/
theorem scale_le_of_count {A k : ℕ} (hA : 2 ≤ A) (s : Shape) (hN : count A s ≤ 2^k) :
    scale A s ≤ 12*(k+s.w+1)+9 := by
  have hp := (left_le_count A s).trans hN
  have raw : 2^grow A s.level ≤ count A s := (Nat.le_mul_of_pos_right _ s.suff_pos).trans (inner_le_count A s)
  have hb : s.suff ≤ 2^k := ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^grow A s.level)).trans
    (inner_le_count A s)).trans hN
  have hbits := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (raw.trans hN)
  have hlevel : s.level ≤ grow A s.level := s.level.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left hA _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have bigger : 2^k+1 ≤ 2^(k+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have clp := Nat.clog_le_of_le_pow ((Nat.add_le_add_right hp 1).trans bigger)
  have clb := Nat.clog_le_of_le_pow ((Nat.add_le_add_right hb 1).trans bigger)
  rw [scale_exact]; omega

/-- The active size of the physical grid at a nonbase node is exactly the
number of address bits written in its compact descriptor. -/
theorem grid_width (a : ℕ) (s : Shape) (hs : 0 < s.level) :
    KernelScaleBank.width (coords a W) s = grow (a+1) s.level := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  change (a+1)*(2*(a+1)^(s.level-1)) = 2*(a+1)^s.level
  rw [hj,Nat.succ_sub_one, pow_succ]; ring

theorem grid_size (a : ℕ) (s : Shape) (hs : 0 < s.level) :
    size (PhysicalWalshGrid.header (coords a W) Shape.w s) ≤ 10*(count (a+1) s+s.w+1) + 8 := by
  have hg := (groups_le W s).trans (left_le_count (a+1) s)
  have suff : s.suff ≤ count (a+1) s :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^grow (a+1) s.level)).trans (inner_le_count (a+1) s)
  have width := grid_width W a s hs
  have bits : grow (a+1) s.level ≤ count (a+1) s := (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ s.suff_pos)).trans (inner_le_count (a+1) s)
  have lanes := Nat.mul_le_mul_right (inner (a+1) s) (groups_le W s)
  change groups W s * (2^grow (a+1) s.level*s.suff) ≤ count (a+1) s at lanes
  simp only [PhysicalWalshGrid.header,KernelScaleBank.header,KernelScaleBank.count_eq,
    size_prod,size_tally,tally_length,width]
  change 2 * (groups W s * (2 ^ grow (a+1) s.level * s.suff)) + 1 + (2*(s.w+1)+1) + 1 +
    (2*groups W s+1+(2*s.suff+1)+1+(2*grow (a+1) s.level+1)+1)+1 ≤ _
  omega

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A concrete recursive invocation on a flat stream of grid records

The semantic index carries divisibility and accumulator range proofs. The
machine sees only the compact descriptor and the list of marked complex grid
records. Its output is the recursively evaluated transform in the same order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space KernelPass PhysicalWalsh

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

theorem allowance_mono {A d e : ℕ} (h : d ≤ e) (s : Shape) : allowance A d s ≤ allowance A e s :=
  Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) h) _

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterWitness
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Register bounds for concrete command witnesses

The P192 `Task` and the bounded-space variant both assert the existence of a
command. `Checked` records, for the same command, a bound on the registers it
uses; Lean checks the bound at every introduced command, including all the
branches of each inspection.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code CommonRegisters

theorem combine {R : ℕ} {P : Cmd → Prop} {Q : Prop} (h : Checked R P)
    (f : ∀ c, Within R c → P c → Q) : Q := by
  obtain ⟨c,hR,hc⟩ := h
  exact f c hR hc

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterConstructors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-register constructors for P192 commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code

namespace Easy
variable {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z] {R : ℕ}
variable {f : X → Y} {g : Y → Z}

theorem identity : Easy R (id (α := X)) :=
  (
      Exists.intro Prog.pass
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R Prog.pass),
          Exists.intro 1 fun (x : X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.pass (pile 0 (send x) r))
              (Eq.mpr (id (congrArg (fun (_a : ℕ) => 1 ≤ _a) (one_mul (size x + 1)))) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≤ size x + 1)))⟩)

theorem fst (hR : 4 ≤ R) : Easy R (Prod.fst : X × Y → X) :=
  (
      combine
        (combine
          (combine
            (Exists.intro
              (splitRoot 0 (fun (x : Bool) => Prog.pass)
                (Prog.join (move 0 1 2) (Prog.join (move 0 3 2) (Prog.join (move 1 0 2) (Prog.join (move 3 0 2) (pack 0))))))
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Prog.join (move 0 1 2) (Prog.join (move 0 3 2) (Prog.join (move 1 0 2) (Prog.join (move 3 0 2) (pack 0))))))),
                Exists.intro 90 fun (x : X × Y) (env : Env) (r : Deck) =>
                  have h₁ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((fun (x : X × Y) => send x.1) x) env
                      (pile 0 ((fun (x : X × Y) => send x.2) x) r);
                  have h₂ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 3)) ((fun (x : X × Y) => send x.2) x) env
                      (pile 1 ((fun (x : X × Y) => send x.1) x) r);
                  have h₃ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) ((fun (x : X × Y) => send x.1) x) env
                      (pile 3 ((fun (x : X × Y) => send x.2) x) r);
                  have h₄ :=
                    fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 3 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) ((fun (x : X × Y) => send x.2) x) env
                      (pile 0 ((fun (x : X × Y) => send x.1) x) r);
                  Fits.mono
                    (fits_pair
                      (Fits.join
                        (Eq.mp
                          (congrArg
                            (fun (_a : Deck) =>
                              Fits env (move 0 1 2)
                                (pile 0 ((fun (x : X × Y) => send x.1) x) (pile 0 ((fun (x : X × Y) => send x.2) x) r)) _a
                                (42 * ((fun (x : X × Y) => send x.1) x).count))
                            (pile_comm 1 ((fun (x : X × Y) => send x.1) x) r 0 ((fun (x : X × Y) => send x.2) x)
                              ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                          h₁)
                        (Fits.join
                          (Eq.mp
                            (congrArg
                              (fun (_a : Deck) =>
                                Fits env (move 0 3 2)
                                  (pile 0 ((fun (x : X × Y) => send x.2) x) (pile 1 ((fun (x : X × Y) => send x.1) x) r)) _a
                                  (42 * ((fun (x : X × Y) => send x.2) x).count))
                              (pile_comm 3 ((fun (x : X × Y) => send x.2) x) r 1 ((fun (x : X × Y) => send x.1) x)
                                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 3 ≠ 1))))
                            h₂)
                          (Fits.join
                            (Eq.mp
                              (congrArg
                                (fun (_a : Deck) =>
                                  Fits env (move 1 0 2)
                                    (pile 1 ((fun (x : X × Y) => send x.1) x) (pile 3 ((fun (x : X × Y) => send x.2) x) r)) _a
                                    (42 * ((fun (x : X × Y) => send x.1) x).count))
                                (pile_comm 0 ((fun (x : X × Y) => send x.1) x) r 3 ((fun (x : X × Y) => send x.2) x)
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 3))))
                              h₃)
                            (Fits.join h₄
                              (fits_pack ((fun (x : X × Y) => send x.2) x) ((fun (x : X × Y) => send x.1) x) r 0 env))))))
                    (id
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * ((fun (x : X × Y) => send x.1) x).count + (42 * ((fun (x : X × Y) => send x.2) x).count + (42 * ((fun (x : X × Y) => send x.1) x).count + (42 * ((fun (x : X × Y) => send x.2) x).count + 1 + 2) + 2) + 2) + 2 + 4 ≤ 90 * (((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + 1))))⟩)
            fun (w : Cmd) (within : CommonRegisters.Within R w)
              (hw :
                ∃ (C : ℕ),
                  ∀ (x : X × Y) (env : Env),
                    Fits.value env w 0
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                      (C *
                        ((fun (x : X × Y) =>
                              ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                            x +
                          1))) =>
            Exists.elim hw
              fun (w_1 : ℕ)
                (hw :
                  ∀ (x : X × Y) (env : Env),
                    Fits.value env w 0
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                      ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                      (w_1 *
                        ((fun (x : X × Y) =>
                              ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                            x +
                          1))) =>
              combine
                (Exists.intro (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))
                  ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))),
                    Exists.intro 22 fun (x : X × Y) (env : Env) (r : Deck) =>
                      Fits.mono
                        (fits_pair
                          (fits_discard 0 ((fun (x : X × Y) => send x.2) x) env (pile 0 ((fun (x : X × Y) => send x.1) x) r)))
                        (id
                          ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * ((fun (x : X × Y) => send x.2) x).count + 4 ≤ 22 * (((fun (x : X × Y) => send x.2) x).count + 1))))⟩)
                fun (w_2 : Cmd) (within : CommonRegisters.Within R w_2)
                  (hw_1 :
                    ∃ (C : ℕ),
                      ∀ (x : X × Y) (env : Env),
                        Fits.value env w_2 0
                          ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                          ((fun (x : X × Y) => send x.1) x)
                          (C * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))) =>
                Exists.elim hw_1
                  fun (w_3 : ℕ)
                    (hw_2 :
                      ∀ (x : X × Y) (env : Env),
                        Fits.value env w_2 0
                          ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).fork ((fun (x : X × Y) => send x.1) x)) x)
                          ((fun (x : X × Y) => send x.1) x)
                          (w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))) =>
                  Exists.intro (Prog.join w w_2)
                    ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join w w_2)),
                      Exists.intro (w_1 + w_3 + 2) fun (x : X × Y) (env : Env) (y : Deck) =>
                        Fits.mono (Fits.join (hw x env y) (hw_2 x env y))
                          (Eq.mpr
                            (id
                              (congrArg
                                (fun (_a : ℕ) =>
                                  w_1 *
                                          ((fun (x : X × Y) =>
                                                ((fun (x : X × Y) => send x.1) x).count +
                                                  ((fun (x : X × Y) => send x.2) x).count)
                                              x +
                                            1) +
                                        w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) +
                                      2 ≤
                                    _a)
                                (Nat.add_mul (w_1 + w_3) 2
                                  ((fun (x : X × Y) =>
                                          ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                        x +
                                      (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                    1))))
                            (Eq.mpr
                              (id
                                (congrArg
                                  (fun (_a : ℕ) =>
                                    w_1 *
                                            ((fun (x : X × Y) =>
                                                  ((fun (x : X × Y) => send x.1) x).count +
                                                    ((fun (x : X × Y) => send x.2) x).count)
                                                x +
                                              1) +
                                          w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) +
                                        2 ≤
                                      _a +
                                        2 *
                                          ((fun (x : X × Y) =>
                                                  ((fun (x : X × Y) => send x.1) x).count +
                                                    ((fun (x : X × Y) => send x.2) x).count)
                                                x +
                                              (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                            1))
                                  (Nat.add_mul w_1 w_3
                                    ((fun (x : X × Y) =>
                                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                          x +
                                        (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x +
                                      1))))
                              (have hx :=
                                Nat.mul_le_mul_left w_1
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1 ≤ (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1));
                              have hy :=
                                Nat.mul_le_mul_left w_3
                                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1 ≤ (fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1));
                              (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1) ≤ w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) → w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) ≤ w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) → w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + 1) + w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + 2 ≤ w_1 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + w_3 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1) + 2 * ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count) x + (fun (x : X × Y) => ((fun (x : X × Y) => send x.2) x).count) x + 1))
                                hx hy)))⟩)
          fun (w : Cmd) (within : CommonRegisters.Within R w)
            (hw :
              ∃ (C : ℕ),
                ∀ (x : X × Y) (env : Env),
                  Fits.value env w 0
                    ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                    ((fun (x : X × Y) => send x.1) x)
                    (C *
                      ((fun (x : X × Y) =>
                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                              ((fun (x : X × Y) => send x.2) x).count)
                          x +
                        1))) =>
          Exists.elim hw
            fun (w_1 : ℕ)
              (hw :
                ∀ (x : X × Y) (env : Env),
                  Fits.value env w 0
                    ((fun (x : X × Y) => ((fun (x : X × Y) => send x.1) x).fork ((fun (x : X × Y) => send x.2) x)) x)
                    ((fun (x : X × Y) => send x.1) x)
                    (w_1 *
                      ((fun (x : X × Y) =>
                            ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                              ((fun (x : X × Y) => send x.2) x).count)
                          x +
                        1))) =>
            Exists.intro w
              ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
                Exists.intro (w_1 * 2) fun (i : X × Y) (env : Env) (r : Deck) =>
                  Fits.mono (hw i env r)
                    (Eq.mpr
                      (id
                        (congrArg
                          (LE.le
                            (w_1 *
                              ((fun (x : X × Y) =>
                                    ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count +
                                      ((fun (x : X × Y) => send x.2) x).count)
                                  i +
                                1)))
                          (Nat.mul_assoc w_1 2
                            ((fun (x : X × Y) =>
                                  ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count)
                                i +
                              1))))
                      (Nat.mul_le_mul_left w_1
                        ((fun (x : X × Y) =>
                            (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : ((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + ((fun (x : X × Y) => send x.2) x).count + 1 ≤ 2 * (((fun (x : X × Y) => send x.1) x).count + ((fun (x : X × Y) => send x.2) x).count + 1)))
                          i)))⟩)
        fun (w : Cmd) (within : CommonRegisters.Within R w)
          (hw :
            ∃ (C : ℕ),
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.1) x)
                  (C * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1))) =>
        Exists.elim hw
          fun (w_1 : ℕ)
            (hw :
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.1) x)
                  (w_1 * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1))) =>
          Exists.intro w
            ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
              Exists.intro (w_1 * 1) fun (i : X × Y) (env : Env) (r : Deck) =>
                Fits.mono (hw i env r)
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (w_1 * ((fun (x : X × Y) => (send x.1).count + (send x.2).count) i + 1)))
                        (Nat.mul_assoc w_1 1 (size i + 1))))
                    (Nat.mul_le_mul_left w_1
                      ((fun (x : X × Y) =>
                          Eq.mpr
                            (id
                              (congrArg (fun (_a : ℕ) => (fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1 ≤ _a)
                                (one_mul (size x + 1))))
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (send x.1).count + (send x.2).count ≤ size x → (fun (x : X × Y) => (send x.1).count + (send x.2).count) x + 1 ≤ size x + 1)
                              ((fun (x : X × Y) =>
                                  id
                                    (of_eq_true
                                      (Eq.trans (propext (le_add_iff_nonneg_right (size x.1 + size x.2))) (eq_true zero_le))))
                                x)))
                        i)))⟩)

theorem snd (hR : 1 ≤ R) : Easy R (Prod.snd : X × Y → Y) :=
  (
      combine
        (Exists.intro (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))
          ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (splitRoot 0 (fun (x : Bool) => Prog.pass) (Code.discard 0))),
            Exists.intro 22 fun (x : X × Y) (env : Env) (r : Deck) =>
              Fits.mono
                (fits_pair
                  (fits_discard 0 ((fun (x : X × Y) => send x.1) x) env (pile 0 ((fun (x : X × Y) => send x.2) x) r)))
                (id
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * ((fun (x : X × Y) => send x.1) x).count + 4 ≤ 22 * (((fun (x : X × Y) => send x.1) x).count + 1))))⟩)
        fun (w : Cmd) (within : CommonRegisters.Within R w)
          (hw :
            ∃ (C : ℕ),
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.2) x)
                  (C * ((fun (x : X × Y) => (send x.1).count) x + 1))) =>
        Exists.elim hw
          fun (w_1 : ℕ)
            (hw :
              ∀ (x : X × Y) (env : Env),
                Fits.value env w 0 ((fun (x : X × Y) => (send x.1).fork (send x.2)) x) ((fun (x : X × Y) => send x.2) x)
                  (w_1 * ((fun (x : X × Y) => (send x.1).count) x + 1))) =>
          Exists.intro w
            ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R w),
              Exists.intro (w_1 * 1) fun (i : X × Y) (env : Env) (r : Deck) =>
                Fits.mono (hw i env r)
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (w_1 * ((fun (x : X × Y) => (send x.1).count) i + 1)))
                        (Nat.mul_assoc w_1 1 (size i + 1))))
                    (Nat.mul_le_mul_left w_1
                      ((fun (x : X × Y) =>
                          Eq.mpr
                            (id
                              (congrArg (fun (_a : ℕ) => (fun (x : X × Y) => (send x.1).count) x + 1 ≤ _a)
                                (one_mul (size x + 1))))
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : (send x.1).count ≤ size x → (fun (x : X × Y) => (send x.1).count) x + 1 ≤ size x + 1)
                              ((fun (x : X × Y) => id (id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : size x.1 ≤ size x.1 + size x.2 + 1)))) x)))
                        i)))⟩)

theorem cons : Easy R (fun i : X × List X => i.1 :: i.2) :=
  (
      Exists.intro Prog.pass
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R Prog.pass),
          Exists.intro 1 fun (x : X × List X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.pass (pile 0 (send x) r))
              (Eq.mpr (id (congrArg (fun (_a : ℕ) => 1 ≤ _a) (one_mul (size x + 1)))) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≤ size x + 1)))⟩)

theorem const (hR : 1 ≤ R) (y : Y) : Easy R (fun _ : X => y) :=
  (
      Exists.intro (Prog.join (Code.discard 0) (Task.prepare 0 (send y)))
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join (Code.discard 0) (Task.prepare 0 (send y)))),
          Exists.intro (20 + 5 * (send y).count) fun (i : X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.join (fits_discard 0 (send i) env r) (Task.fits_prepare 0 (send y) env r))
              (Eq.mpr
                (id
                  (congrArg (LE.le (17 * (send i).count + 5 * (send y).count + 2))
                    (Eq.trans (Nat.mul_add (20 + 5 * (send y).count) (send i).count 1)
                      (congr (congrArg HAdd.hAdd (Nat.add_mul 20 (5 * (send y).count) (send i).count))
                        (Nat.mul_one (20 + 5 * (send y).count))))))
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 17 * (send i).count + 5 * (send y).count + 2 ≤ 20 * (send i).count + 5 * (send y).count * (send i).count + (20 + 5 * (send y).count))))⟩)

theorem clone (hR : 3 ≤ R) : Easy R (fun x : X => (x,x)) :=
  (
      Exists.intro (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))),
          Exists.intro 100 fun (x : X) (env : Env) (r : Deck) =>
            have ha := fits_clone ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1)) (send x) env r;
            have hb := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) (send x) env (pile 0 (send x) r);
            Fits.mono
              (Fits.join
                (Eq.mp
                  (congrArg (fun (_a : Deck) => Fits env (Code.clone 0 1 2) (pile 0 (send x) r) _a (45 * (send x).count))
                    (pile_comm 0 (send x) r 1 (send x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                  ha)
                (Fits.join hb (fits_pack (send x) (send x) r 0 env)))
              (id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 45 * (send x).count + (42 * (send x).count + 1 + 2) + 2 ≤ 100 * ((send x).count + 1))))⟩)

end Easy

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable families of register-bounded linear tree commands

The command file depends effectively on its parameter. The running-time
constant may depend on that same parameter, and the occupied register
indices have a common bound across the entire family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P Q X Y Z : Type} [Primcodable P] [Primcodable Q] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.comp {c d : Cmd} {f : X → Y} {g : Y → Z} (hs : Runs c f) (ht : Runs d g) :
    Runs (c.join d) (fun x => g (f x)) := by
  have fe : Code.Easy f := ⟨c,hs⟩
  obtain ⟨k,hk⟩ := fe.length
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  refine ⟨u+v*(k+1)+2,fun x env r => ((hu x env r).join (hv (f x) env r)).mono ?_⟩
  have he : size (f x)+1 ≤ (k+1)*(size x+1) := by
    have h := hk x
    simp only [Nat.succ_mul, Nat.mul_succ] at *
    omega
  have hv' := Nat.mul_le_mul_left v he
  simpa only [Nat.add_mul, Nat.mul_assoc] using
    (show u*(size x+1) + v*(size (f x)+1)+2 ≤
      (u+v*(k+1)+2)*(size x+1) by
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
        omega)

namespace Family

theorem fixed {f : X → Y} (h : RegisterWitness.Easy R f) :
    Family R (fun _ : P => f) := by
  obtain ⟨c,hR,hc⟩ := h
  exact ⟨fun _ => c,effective_const ltr c,fun _ => ⟨hR,hc⟩⟩

theorem identity : Family R (fun _ : P => id (α := X)) := fixed RegisterWitness.Easy.identity

theorem const (hR : 1 ≤ R) (y : Y) : Family R (fun _ : P => fun _ : X => y) :=
  fixed (RegisterWitness.Easy.const hR y)

theorem congr {f g : P → X → Y} (hf : Family R f) (e : ∀ p x, f p x = g p x) : Family R g :=
  (funext fun p => funext (e p)) ▸ hf

theorem comp {f : P → X → Y} {g : P → Y → Z} (hf : Family R f) (hg : Family R g) :
    Family R (fun p x => g p (f p x)) := by
  obtain ⟨c,ce,cs⟩ := hf
  obtain ⟨d,de,ds⟩ := hg
  refine ⟨fun p => .join (c p) (d p),ce.join de,fun p => ⟨⟨(cs p).1,(ds p).1⟩,?_⟩⟩
  exact Runs.comp (cs p).2 (ds p).2

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product constructors for effective linear commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.left {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (leftCmd c) (fun x : X × Z => (f x.1,x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+7, fun x env r => ?_⟩
  apply (fits_pair ((hc x.1 env (pile 0 (send x.2) r)).join (fits_pack _ _ _ _ _))).mono
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.1+1 ≤ size x.1+size x.2+1+1 by omega)
  omega

theorem Runs.right {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (rightCmd c) (fun x : Z × X => (x.1,f x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨91+C,fun x env r => ?_⟩
  have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) (send x.1) env (pile 0 (send x.2) r)
  have h₂ := hc x.2 env (pile 1 (send x.1) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₁
  have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (send x.1) env (pile 0 (send (f x.2)) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
  refine (fits_pair (h₁.join (h₂.join (h₃.join (fits_pack _ _ _ _ _))))).mono ?_
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.2+1 ≤ size x.1+size x.2+1+1 by omega)
  have hsize : (send x.1).count = size x.1 := rfl
  rw [hsize]
  omega

namespace Family

theorem left {f : P → X → Y} (hR : 1 ≤ R) (h : Family R f) :
    Family R (fun p (x : X × Z) => (f p x.1,x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_left he,fun p => ⟨within_left hR (hc p).1, (hc p).2.left⟩⟩

theorem right {f : P → X → Y} (hR : 3 ≤ R) (h : Family R f) :
    Family R (fun p (x : Z × X) => (x.1,f p x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_right he,fun p => ⟨within_right hR (hc p).1, (hc p).2.right⟩⟩

theorem pair {f : P → X → Y} {g : P → X → Z} (hR : 3 ≤ R) (h : Family R f) (h' : Family R g) :
    Family R (fun p x => (f p x,g p x)) :=
  ((fixed (RegisterWitness.Easy.clone hR)).comp (left (by omega) h)).comp (right hR h')

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-state selection on an absolute register bank

A parser may branch on an arbitrarily large finite state or fixed tree-depth
bound. Its only data operation uses the designated input register. A clock
majorant for its continuations can depend on the finite table.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterSelect
open IntegerMultiplication Code CommonRegisters RegisterWitness Filter

theorem checked_eventually {P : Cmd → Prop} (h : ∃ c, P c) : ∀ᶠ R in atTop, Checked R P := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [within_eventually c] with R hR
  exact ⟨c,hR,hc⟩

theorem easy_eventually {X Y : Type*} [Codec X] [Codec Y] {f : X → Y}
    (h : Code.Easy f) : ∀ᶠ R in atTop, RegisterWitness.Easy R f :=
  checked_eventually h

end RegisterSelect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshAgendaOps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framing specified commands for a Walsh agenda -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.AgendaOps

open IntegerMultiplication Code Space EffectiveBoundedTask

variable {I : Type} {c d : Cmd} {t s t' s' : I → ℕ} {u v w : I → Tree}

theorem easy {X Y : Type} [Codec X] [Codec Y] {f : X→Y} (h : Easy f) (x : I → X) :
    EffectiveBoundedTask.Runs h.choose (fun i => size (x i)) (fun i => size (x i)+size (x i))
      (fun i => send (x i)) (fun i => send (f (x i))) := by
  apply EffectiveBoundedTask.Runs.of_time
  obtain ⟨C,hc⟩ := h.choose_spec
  exact ⟨C,fun i => hc (x i)⟩

end PhysicalWalsh.AgendaOps

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeEntry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dispatching a compact Walsh request

The first tally in the compact descriptor is the remaining recursion level.
Testing whether it is empty supplies the branch taken by the recursive tape
interpreter while preserving the descriptor and every record in the input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Header

open IntegerMultiplication Code Space

/-- Bound the encoded descriptor and ordered row, including record markers. -/
theorem payload_size (A : ℕ) (s : Shape) (x : Data s) :
    (buffer A s x).count ≤ 10*(allowance A 1 s+1) := by
  change scale A s + size (flat A s x) + 1 ≤ _
  rw [flat, ← List.map_map, PhysicalWalsh.Padding.marks_size, List.length_map, List.length_range]
  have h : count A s * (4*(s.w+1)+4) ≤ 8*((count A s+1)*(grow A s.level+s.w+1)) := by
    rw [Nat.mul_left_comm 8]
    gcongr <;> omega
  simp only [allowance,pow_one]
  omega

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeIO
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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

/-- Return a result written by any child lane to the same lane, including
its local group order. -/
theorem lane_unlane {A W : ℕ} (hW : 0 < W) (s : Shape) (x : Fin W → Data s) :
    lane A W s (unlane A hW s x) = x := by
  funext j n
  let R := inner A s
  have hr : 0 < R := Nat.mul_pos (by positivity : 0 < 2^(grow A s.level)) s.suff_pos
  let p := n/R*W+j.val
  have div : (p*R+n%R)/R = p := by
    rw [Nat.mul_comm p, Nat.mul_add_div hr, Nat.div_eq_of_lt (Nat.mod_lt _ hr), Nat.add_zero]
  have rem : (p*R+n%R)%R = n%R := by
    rw [Nat.mul_comm p, Nat.mul_add_mod, Nat.mod_mod]
  have divW : p / W = n/R := by
    rw [show p = W*(n/R)+j.val by dsimp [p]; ac_rfl, Nat.mul_add_div hW, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have remW : p % W = j.val := by
    rw [show p = W*(n/R)+j.val by dsimp [p]; ac_rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  change x ⟨(p*R+n%R)/R%W,_⟩ ((p*R+n%R)/R/W*R+(p*R+n%R)%R) = x j n
  simp only [div,rem,remW,divW,Fin.eta,Nat.div_add_mod']

private theorem flat_cells {A W : ℕ} (s : Shape) (hs : 0 < s.level) (hd : W^s.level ∣ s.pref) (x : Data s) :
    stream (List.finRange (groups W s)) (fun g j => List.ofFn (cell A W s x g j)) = flat A s x := by
  rw [stream_rect]
  apply List.ext_getElem
  · simp [flat,count,groups_mul hs hd]
  · intro t ht hidx
    simp only [flat,List.getElem_ofFn,List.getElem_map,List.getElem_range,Function.comp_apply,cell]
    change Dusk.mark (x (((t/inner A s/W)*W+(t/inner A s)%W)*inner A s+t%inner A s)) = _
    rw [Nat.div_add_mod', Nat.div_add_mod']

/-- The grid-template header enumerates exactly `groups * inner` scalar
addresses on each lane of a nonterminal node. -/
theorem coords_range (a W : ℕ) (s : Shape) (hs : 0 < s.level) :
    (coords a W).rows s = List.range (groups W s * inner (a+1) s) := by
  have w := Header.grid_width W a s hs
  change (a+1)*(2*(a+1)^(s.level-1)) = grow (a+1) s.level at w
  change List.range (groups W s * (2^((a+1)*(2*(a+1)^(s.level-1)))*s.suff)) = _
  rw [w]
  rfl

private theorem bank_cells {a W : ℕ} (s : Shape) (hs : 0 < s.level) (x : Data s) :
    rows (List.finRange (groups W s)) (fun g j => List.ofFn (cell (a+1) W s x g j)) =
      (packet (PhysicalWalshGrid.layout (coords a W) Shape.w) s (lane (a+1) W s x)).2 := by
  rw [rows_rect]
  apply congrArg List.ofFn
  funext j
  change _ = ((coords a W).rows s).map _
  rw [coords_range _ _ s hs]
  apply List.ext_getElem
  · simp
  · intro t ht hidx
    simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]
    rfl

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeFrames
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entering and leaving the recursive Walsh template's bank layout

The input descriptor generates both the lane-cut rulers and the arithmetic
header. The descriptor stays available while a plan acts on the ordered
bank, and is returned with the merged output on exit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code PhysicalWalsh PhysicalWalshContext Space

variable {I : Type} {a W : ℕ}

/-- Splitting and merging are charged to the parent's physical record volume. -/
theorem nodeVolume_le (A d : ℕ) (s : Shape) : nodeVolume A s ≤ allowance A d s :=
  (Nat.mul_le_mul_left (count A s+1) (show s.w+1 ≤ grow A s.level+s.w+1 by omega)).trans
    (Nat.le_add_right ..)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeFuel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform arena bounds for the descriptor-carrying recursive template

On a positive level, a work lane holds at most the parent record count and its
active width equals the parent's selected width. At level zero the uniform
layout still names `2*A` bits; the resulting factor depends only on the fixed
arity. The bound therefore also covers the unused base-level template header.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code PhysicalWalsh PhysicalWalshContext

private theorem grid_count_le (a W : ℕ) (s : Shape) :
    ((coords a W).rows s).length ≤ 2^(2*(a+1))*count (a+1) s := by
  let A := a+1
  let D := 2^(2*A)
  have hD : 0 < D := pow_pos (by decide) _
  have hg : groups W s ≤ s.pref := max_le s.pref_pos (Nat.div_le_self ..)
  by_cases positive : 0 < s.level
  · rw [KernelScaleBank.count_eq, Header.grid_width W a s positive]
    exact ((Nat.mul_le_mul_right (inner A s) hg) : _ ≤ count A s).trans (Nat.le_mul_of_pos_left _ hD)
  · have hz : s.level = 0 := by omega
    have width : KernelScaleBank.width (coords a W) s = 2*A := by
      change A*(2*A^(s.level-1)) = 2*A
      simp [hz, Nat.mul_comm]
    rw [KernelScaleBank.count_eq, width]
    calc
      groups W s * (D*s.suff) ≤ s.pref*(D*s.suff) := Nat.mul_le_mul_right _ hg
      _ = D*(s.pref*s.suff) := by ring
      _ ≤ D*count A s := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

private theorem grid_width_le (a W : ℕ) (s : Shape) :
    KernelScaleBank.width (coords a W) s + s.w + 1 ≤ (a+1)*(grow (a+1) s.level+s.w+1) := by
  have h : KernelScaleBank.width (coords a W) s ≤ (a+1)*grow (a+1) s.level := by
    change (a+1)*(2*(a+1)^(s.level-1)) ≤ (a+1)*(2*(a+1)^s.level)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le ..)))
  have hw : s.w+1 ≤ (a+1)*(s.w+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  calc
    _ ≤ (a+1)*grow (a+1) s.level + (a+1)*(s.w+1) := by omega
    _ = _ := by ring

/-- Explicit multiplicative constant for the entire arithmetic row scan. -/
theorem grid_budget_le_allowance (a W d : ℕ) (s : Shape) :
    PhysicalWalshGrid.budget (coords a W) Shape.w s ≤ (2^(2*(a+1))*(a+1))*allowance (a+1) d s := by
  let D := 2^(2*(a+1))
  have n := grid_count_le a W s
  have hD : 0 < D := pow_pos (by decide) _
  change ((coords a W).rows s).length ≤ D*count (a+1) s at n
  have countSlot : ((coords a W).rows s).length+1 ≤ D*(count (a+1) s+1) := by
    rw [Nat.mul_succ]; omega
  calc
    _ ≤ (D*(count (a+1) s+1)) * ((a+1)*(grow (a+1) s.level+s.w+1)) :=
      Nat.mul_le_mul countSlot (grid_width_le a W s)
    _ = (D*(a+1))*((count (a+1) s+1)*(grow (a+1) s.level+s.w+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right ..)

/-- One uniform constant bounds the template arena even on base-level worlds. -/
theorem routeArena_le_allowance (a W d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℕ, ∀ s : Shape, routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ C*(allowance (a+1) d s+1) := by
  let K := 2^(2*(a+1))*(a+1)
  refine ⟨20*K+21, fun s => ?_⟩
  have scan := grid_budget_le_allowance a W d s
  change PhysicalWalshGrid.budget (coords a W) Shape.w s ≤ K*allowance (a+1) d s at scan
  have descriptor : size (Header.wire (a+1) s)+1 ≤ allowance (a+1) d s := by
    have h := Nat.pow_le_pow_right (n := Header.scale (a+1) s+1) (by omega) hd
    rw [pow_one] at h
    exact h.trans (Nat.le_add_left ..)
  unfold routeArena
  have hk : K*allowance (a+1) d s ≤ K*(allowance (a+1) d s+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- At an occupied node the descriptor costs a polynomial in its global bit
capacity, while the array scan costs a constant multiple of its local record
volume. The estimate uses the same volume as `chargeLayout`. -/
theorem allowance_le_volume {A k : ℕ} (hA : 2 ≤ A) (d : ℕ) (s : Shape)
    (bound : count A s ≤ 2^k) (width : k ≤ s.w+1) :
    allowance A d s ≤ 4*(count A s*(s.w+1)) + (12*(k+s.w+1)+10)^d := by
  have raw : 2^grow A s.level ≤ count A s := (Nat.le_mul_of_pos_right _ s.suff_pos).trans
    (show inner A s ≤ count A s from Nat.le_mul_of_pos_left _ s.pref_pos)
  have bits := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (raw.trans bound)
  have hn : 0 < count A s := (pow_pos (by decide) _).trans_le raw
  have scale := Header.scale_le_of_count hA s bound
  apply Nat.add_le_add _ (Nat.pow_le_pow_left (show Header.scale A s+1 ≤ 12*(k+s.w+1)+10 by omega) d)
  calc
    _ ≤ (2*count A s)*(2*(s.w+1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem withinWidth_child {A W : ℕ} (hW : 0 < W) {s v : Shape}
    (edge : childShape A W s v) (h : withinWidth A s) : withinWidth A v := by
  obtain ⟨hl,hd,i,rfl⟩ := edge
  have eq := volume_split s i hl hd
  exact (Nat.le_mul_of_pos_left _ hW).trans (eq.le.trans h)

/-- A width-local polynomial and the actual record volume dominate the full
node allowance uniformly on this descendant-closed family. -/
theorem allowance_le_of_withinWidth {A : ℕ} (hA : 2 ≤ A) (d : ℕ) (s : Shape) (h : withinWidth A s) :
    allowance A d s ≤ 4*(count A s*(s.w+1)) + (24*(s.w+1)+10)^d := by
  simpa only [show 12*(s.w+1+s.w+1) = 24*(s.w+1) by omega] using
    allowance_le_volume hA d s h (le_refl (s.w+1))

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeEnvelope
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accounting for local scans and the compact header of a Walsh node

The record and descriptor costs are charged here. An address router can
supply its separate scan and workspace bounds on the same node geometry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open PhysicalWalsh PhysicalWalshContext

theorem bitVolume_nonneg (A : ℕ) (s : Shape) : 0 ≤ bitVolume A s := by unfold bitVolume; positivity

theorem envelopeSetup_nonneg (K d : ℕ) {P : ℕ → ℝ} (hP : ∀ w, 0 ≤ P w) (w : ℕ) :
    0 ≤ envelopeSetup K d P w := by
  have := hP w
  unfold envelopeSetup
  positivity

private theorem meter_le {A d K m extra : ℕ} {s : Shape} (hA : 2 ≤ A) (admit : withinWidth A s)
    (hm : m ≤ K*(allowance A d s+1)+extra) :
    (m:ℝ)+1 ≤ 4*K*bitVolume A s + K*((24*((s.w:ℝ)+1)+10)^d+1)+(extra:ℝ)+1 := by
  have hraw := allowance_le_of_withinWidth hA d s admit
  have room : (allowance A d s:ℝ) ≤ 4*bitVolume A s + (24*((s.w:ℝ)+1)+10)^d := by
    unfold bitVolume
    exact_mod_cast hraw
  have h : (m:ℝ) ≤ K*((allowance A d s:ℝ)+1)+(extra:ℝ) := by exact_mod_cast hm
  have hK := mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α := ℝ) K)
  linarith only [h,hK]

/-- The scan weight always dominates a plain linear scan, for every exponent. -/
theorem space_le_time (A : ℕ) (ρ : ℝ) {c L : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (P : ℝ) (j : ℕ)
    {V : ℝ} (hV : 0 ≤ V) : localSpace c P j V ≤ localTime A ρ c L P j V := by
  have hpow : 0 ≤ ((2:ℝ)*(A:ℝ)^j)^ρ := by positivity
  have hcl : c ≤ c*L := le_mul_of_one_le_right hc hL
  have hvol := mul_le_mul_of_nonneg_right hcl hV
  unfold localSpace localTime
  apply add_le_add_left
  exact hvol.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hc (by linarith)) hV) (by linarith))

/-- Local time of the actual layout scan plus the extra address router. -/
theorem scan_envelope {A d K m extra : ℕ} {s : Shape} {c ρ : ℝ} {L P : ℕ → ℝ}
    (hA : 2 ≤ A) (admit : withinWidth A s) (hL : 1 ≤ L s.w)
    (hm : m ≤ K*(allowance A d s+1)+extra)
    (router : (extra:ℝ) ≤ localTime A ρ c (L s.w) (P s.w) s.level (bitVolume A s)) :
    (m:ℝ)+1 ≤ localTime A ρ (4*K+c) (L s.w) (envelopeSetup K d P s.w) s.level (bitVolume A s) := by
  have base := meter_le hA admit hm
  have linear := space_le_time A ρ (c := (4*K:ℝ)) (by positivity) hL 0 s.level (bitVolume_nonneg A s)
  unfold localTime localSpace at linear
  unfold localTime at router ⊢
  unfold envelopeSetup
  linarith only [base,linear,router]

/-- Local space accounts for the resident records, descriptor, and router. -/
theorem arena_envelope {A d K m extra : ℕ} {s : Shape} {c : ℝ} {P : ℕ → ℝ}
    (hA : 2 ≤ A) (admit : withinWidth A s) (hm : m ≤ K*(allowance A d s+1)+extra)
    (router : (extra:ℝ) ≤ localSpace c (P s.w) s.level (bitVolume A s)) :
    (m:ℝ)+1 ≤ localSpace (4*K+c) (envelopeSetup K d P s.w) s.level (bitVolume A s) := by
  have base := meter_le hA admit hm
  unfold localSpace at router ⊢
  unfold envelopeSetup
  linarith only [base,router]

/-- The enriched work arena and the compact-layout allowance share a single
multiplicative constant at every possible node. -/
theorem max_arena_allowance_le (a W d : ℕ) (hd : 1 ≤ d) : ∃ K : ℕ, 1 ≤ K ∧ ∀ s : Shape,
    max (allowance (a+1) d s) (routeArena (coords a W) Shape.w (Header.wire (a+1)) s) ≤ K*(allowance (a+1) d s+1) := by
  obtain ⟨C,hC⟩ := routeArena_le_allowance a W d hd
  refine ⟨C+1,Nat.succ_pos _,fun s => max_le ?_ ?_⟩
  · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · exact (hC s).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- At precision linear in the outer size parameter, the combined descriptor
and router setup is polynomial in that same parameter. -/
theorem envelopeSetup_le_power {K d q w : ℕ} {P : ℕ → ℝ} {R Q k : ℝ}
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hk : 1 ≤ k) (width : (w:ℝ)+1 ≤ R*k)
    (router : P w ≤ Q*k^q) :
    envelopeSetup K d P w ≤ (K*((34*R)^d+1)+Q+1)*k^(max d q) := by
  have hk' : 0 ≤ k := zero_le_one.trans hk
  have h1 := one_le_pow₀ hk (n := max d q)
  have hd : k^d ≤ k^(max d q) := pow_le_pow_right₀ hk (le_max_left ..)
  have hq : k^q ≤ k^(max d q) := pow_le_pow_right₀ hk (le_max_right ..)
  have hcoef : 24*((w:ℝ)+1)+10 ≤ (34*R)*k := by nlinarith [Nat.cast_nonneg (α := ℝ) w]
  have hp : (24*((w:ℝ)+1)+10)^d ≤ (34*R)^d*k^(max d q) := by
    calc
      _ ≤ ((34*R)*k)^d := pow_le_pow_left₀ (by positivity) hcoef d
      _ = _ := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have setup := mul_le_mul_of_nonneg_left (add_le_add hp h1) (Nat.cast_nonneg (α := ℝ) K)
  have hroute := router.trans (mul_le_mul_of_nonneg_left hq hQ)
  unfold envelopeSetup
  linarith only [setup,hroute,h1]

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and visited cells for a recursive selected-bit Walsh piece

A raw compact descriptor and flat, marked record array enter the fixed piece
program. It computes the initial dispatch tag, executes the recursive kernel,
and returns the same compact descriptor with the transformed record array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

private theorem local_le_charge (W calls : ℕ) (f : ℕ → ℝ → ℝ) (j : ℕ) (V : ℝ) :
    ⌊f j V⌋₊ ≤ charge W calls f j V := by cases j <;> simp [PhysicalWalsh.charge]

theorem pieceTime_le {A W calls : ℕ} {ρ c : ℝ} (arity : 1 ≤ A) (width : 0 < W) (hr : 0 ≤ ρ) (hc : 0 ≤ c)
    (saving : (calls : ℝ)/W < (A:ℝ)^ρ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ L P : ℕ → ℝ,
    (∀ w, 0 ≤ L w) → (∀ w, 0 ≤ P w) → ∀ s : Shape,
    pieceTime A W calls ρ c L P s ≤ pieceTimeBound A calls ρ B L P s := by
  obtain ⟨B,hB,time⟩ := charge_time_bound arity width hr hc saving
  exact ⟨B,hB,fun L P hL hP s => Nat.le_floor <| time (L _) (P _) (hL _) (hP _) _ _ (bitVolume_nonneg A s)⟩

theorem pieceSpace_le {A W : ℕ} {c : ℝ} {P : ℕ → ℝ} (wide : 2 ≤ W) (hc : 0 ≤ c) (hP : ∀ w, 0 ≤ P w)
    (s : Shape) : pieceSpace A W c P s ≤ pieceSpaceBound A c P s :=
  Nat.le_floor <| charge_space_bound wide hc (hP _) _ _ (bitVolume_nonneg A s)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSparseSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical time and space for the complete sweep of even Walsh pieces

The record-width and selector bounds hold at each invocation. The machine
constant covers every exceptional finite width, and charges the final copy to
the physical output tape as part of the same asymptotic cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass Filter

theorem space_le_clock {ρ : ℝ} (hr : 0 ≤ ρ) (k : ℕ) : sparseSpace k ≤ sparseTime ρ k := by
  have base : 1 ≤ (1+(k:ℝ))^ρ := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hr
  have log : 0 ≤ Real.log (2+(k:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  let V := (2:ℝ)^k*k
  have pos : 0 ≤ V := by dsimp [V] <;> positivity
  have raw : V ≤ V*(1+(k:ℝ))^ρ*(1+Real.log (2+(k:ℝ))) :=
    (le_mul_of_one_le_right pos base).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have bound := raw.trans (Nat.le_ceil _)
  unfold sparseSpace sparseTime
  dsimp only [V] at bound
  exact_mod_cast bound

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the full directed word to the original operand length

The per-row bound includes padded record volume, the fixed selected exponent,
and any fixed power of the logarithm of the address width. The actual number
of rows consumes one more logarithm. The ceiling in the primitive sweep clocks
and the final copy of the operand frame are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open DigitPacking Filter ShortFourier.BatchWord PhysicalWalsh.Pieces

noncomputable section

private theorem budget_eq (B ρ : ℝ) (l n : ℕ) :
    integerBudget B 0 ρ l 0 n = B*volumeTerm ρ n*(logTerm (addressBits n))^l := by
  unfold integerBudget volumeTerm logTerm
  ring

private theorem one_le_logTerm (k : ℕ) : 1 ≤ logTerm k := by
  unfold logTerm
  linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (1:ℝ) ≤ 2+k)]

private theorem volume_nonneg (ρ : ℝ) (n : ℕ) : 0 ≤ volumeTerm ρ n := by unfold volumeTerm; positivity

private theorem le_volume {ρ : ℝ} (hr : 0 ≤ ρ) {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ≤ volumeTerm ρ n := by
  have base : 1 ≤ (1+(addressBits n:ℝ))^ρ := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) (addressBits n)]) hr
  exact (show (n : ℝ) ≤ (capacity n:ℝ)*addressBits n by exact_mod_cast (packed_volume hn).1).trans
    (le_mul_of_one_le_right (by positivity) base)

/-- The physical Walsh clock includes the ceiling of the full address-array term. -/
theorem sparseTime_le_budget {ρ : ℝ} (hr : 0 ≤ ρ) {n : ℕ} (hn : 2 ≤ n) :
    (sparseTime ρ (addressBits n):ℝ) ≤ integerBudget 2 0 ρ 1 0 n := by
  rw [budget_eq, pow_one]
  let u := volumeTerm ρ n * logTerm (addressBits n)
  have hu : 1 ≤ u := by
    exact (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)).trans
      ((le_volume hr hn).trans (le_mul_of_one_le_right (volume_nonneg _ _) (one_le_logTerm _)))
  have hceil := (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le
  have eu : u = (2:ℝ)^addressBits n*addressBits n*(1+(addressBits n:ℝ))^ρ*logTerm (addressBits n) := by
    simp only [u,volumeTerm,capacity,Nat.cast_pow,Nat.cast_ofNat]
  change (⌈(2:ℝ)^addressBits n*addressBits n*(1+(addressBits n:ℝ))^ρ*logTerm (addressBits n)⌉₊:ℝ) ≤ _
  rw [←eu]
  dsimp only [u] at hceil hu ⊢
  linarith

theorem sparseTime_bound {ρ : ℝ} (hr : 0 ≤ ρ) : RowClock ρ (fun n => sparseTime ρ (addressBits n)) :=
  ⟨2, by norm_num, 1,(eventually_ge_atTop (2:ℕ)).mono fun _ hn => sparseTime_le_budget hr hn⟩

theorem RowClock.add {ρ : ℝ} {f g : ℕ → ℕ} (hf : RowClock ρ f) (hg : RowClock ρ g) :
    RowClock ρ (fun n => f n + g n) := by
  obtain ⟨B,b,l,fa⟩ := hf
  obtain ⟨D,d,m,ga⟩ := hg
  refine ⟨B+D,add_nonneg b d,max l m,?_⟩
  filter_upwards [fa,ga] with n fn gn
  rw [budget_eq] at fn gn ⊢
  push_cast
  have h := one_le_logTerm (addressBits n)
  calc
    _ ≤ B*volumeTerm ρ n*(logTerm (addressBits n))^(max l m) +
        D*volumeTerm ρ n*(logTerm (addressBits n))^(max l m) :=
      add_le_add (fn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left _ _))
        (mul_nonneg b (volume_nonneg _ _)))) (gn.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h (le_max_right _ _)) (mul_nonneg d (volume_nonneg _ _))))
    _ = _ := by ring

theorem RowClock.linear {ρ : ℝ} (hr : 0 ≤ ρ) : RowClock ρ id := by
  refine ⟨1,zero_le_one,0,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  simpa only [budget_eq,one_mul,pow_zero,mul_one,id_eq] using le_volume hr hn

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conjugating the physical grouped Walsh pass by bit-position routing

The input controller supplies both orientations of the compact routing table.
The return table is parked throughout the forward routing and the grouped
Walsh pass. All three commands share the ordered-list record encoding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled.Reflections

variable {I : Type}

theorem lift_words {k : ℕ} (x : Fin (2^k) → Record k) :
    Pieces.words (2^k) (lift x) = Odd.words x := by simp [Pieces.words_ofFn,Odd.words]

theorem table_volume {k : ℕ} (p : Equiv.Perm (Fin k)) : size (table p) ≤ 2*Odd.volume k := by
  refine (table_size p).trans ?_
  rw [pow_two,Odd.volume]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)

theorem row_volume {k : ℕ} (x : Fin (2^k) → Record k) : size (Odd.words x) ≤ 400*Odd.volume k + 1 := by
  rw [← lift_words,Pieces.words_size]
  unfold Odd.volume componentBits; ring_nf; omega

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sparse runtime of the grouped selected-Walsh pass

The input carries only the compact counters and its original ordered array.
The time bound covers padding, all rounded even pieces, truncation, and the
final parity-dependent butterfly. The tape bound includes the output copy.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space FixedPoint KernelPass PhysicalWalshNode Filter

theorem odd_volume_le (k : ℕ) : Odd.volume k ≤ 2*(sparseSpace k+1) := by
  cases k with
  | zero => decide
  | succ n =>
    have h : n+1+1 ≤ 2*(n+1) := by omega
    have bound := Nat.mul_le_mul_left (2^(n+1)) h
    unfold Odd.volume sparseSpace
    calc
      _ ≤ 2^(n+1)*(2*(n+1)) := bound
      _ ≤ _ := by ring_nf; omega

/-- The per-record ceiling binary logarithm is covered by the logarithmic
scan factor in the sparse time bound, including the singleton input. -/
theorem odd_time_le {ρ : ℝ} (hr : 0 ≤ ρ) : ∃ D : ℕ, ∀ k, Odd.time k ≤ D*(sparseTime ρ k+1) := by
  let d := 1 + (Real.log 2)⁻¹
  have hd : 0 ≤ d := by dsimp [d] <;> positivity
  let D := ⌈2*(d+1)⌉₊+1
  have coef : 2*(d+1) ≤ (D:ℝ) := (Nat.le_ceil _).trans (by dsimp [D]; push_cast <;> linarith)
  refine ⟨D,fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have pos : 0 < D*(sparseTime ρ 0+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    change 1 ≤ _
    exact pos
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let Z := 1+Real.log (2+(k:ℝ))
  have hz : 1 ≤ Z := by dsimp [Z] <;> linarith [Real.log_nonneg (show 1 ≤ 2+(k:ℝ) by linarith)]
  have l1 : (Nat.clog 2 (k+1):ℝ) ≤ d*logScale (k+1) := by
    exact (show (Nat.clog 2 (k+1):ℝ) ≤ (max 1 (Nat.clog 2 (k+1)):ℕ) by exact_mod_cast le_max_right ..).trans
      (clog_le_logScale (Nat.succ_pos _))
  have l2 : logScale (k+1) ≤ Z := by
    unfold logScale Z
    apply add_le_add_right
    apply Real.log_le_log (by positivity)
    push_cast <;> linarith
  have lg : (Nat.clog 2 (k+1):ℝ)+1 ≤ (d+1)*Z := by
    linarith only [l1,mul_le_mul_of_nonneg_left l2 hd,hz]
  have width : 1 ≤ (1+(k:ℝ))^ρ := Real.one_le_rpow (by linarith) hr
  let V := (2:ℝ)^k*k
  have vn : 0 ≤ V := by dsimp [V] <;> positivity
  have v : V ≤ V*(1+(k:ℝ))^ρ := le_mul_of_one_le_right vn width
  have cost : (Odd.time k:ℝ) ≤ 2*(d+1)*(V*Z) := by
    have base := mul_le_mul (show (k:ℝ)+1 ≤ 2*k by linarith) lg
      (show 0 ≤ (Nat.clog 2 (k+1):ℝ)+1 by positivity) (show 0 ≤ (2:ℝ)*k by positivity)
    have mult := mul_le_mul_of_nonneg_left base (show 0 ≤ (2:ℝ)^k by positivity)
    unfold Odd.time GridTask.recordCost
    push_cast
    dsimp only [V]
    linarith only [mult]
  have raw : V*Z ≤ (sparseTime ρ k:ℝ) :=
    (mul_le_mul_of_nonneg_right v (zero_le_one.trans hz)).trans (Nat.le_ceil _)
  have nat : Odd.time k ≤ D*sparseTime ρ k := by
    exact_mod_cast cost.trans (mul_le_mul coef raw (mul_nonneg vn (zero_le_one.trans hz)) (Nat.cast_nonneg D))
  exact nat.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile-time folds of an effectively indexed sequence of commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem effective_unroll {s : P × ℕ → Cmd} (hs : Effective ltr s) (n : P → ℕ)
    (hn : Computable n) : Effective ltr (fun p => unroll s p (n p)) := by
  have step : Computable₂ (fun (p : P) (t : ℕ × File) => joinFile (file ltr (s (p,t.1))) t.2) :=
    (primrec_joinFile.to_comp.comp (hs.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec hn (Computable.const (file ltr (.pass : Cmd))) step).of_eq
  intro p
  change Nat.rec (file ltr (.pass : Cmd)) (fun k acc => joinFile (file ltr (s (p,k))) acc)
    (n p) = file ltr (unroll s p (n p))
  generalize n p = k
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg (joinFile (file ltr (s (p,k)))) ih).trans (joinFile_file ..)

theorem Family.unroll {step : P × ℕ → X → X} (hs : Family R step) (n : P → ℕ)
    (hn : Computable n) :
    Family R (fun p x => (List.range (n p)).foldr (fun k a => step (p,k) a) x) := by
  obtain ⟨s,se,sc⟩ := hs
  refine ⟨_,effective_unroll se n hn,fun p => ?_⟩
  dsimp only
  generalize n p = k
  induction k with
  | zero => exact ⟨trivial,1,fun x env r => (Fits.pass _).mono (by simp)⟩
  | succ i ih =>
    refine ⟨⟨(sc (p,i)).1,ih.1⟩,?_⟩
    rw [NearSquareRoot.KernelEffectiveFamily.unroll]
    simpa only [List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil] using
      Runs.comp (sc (p,i)).2 ih.2

omit [Codec Z] in
private theorem range_map {n : ℕ} (g : ℕ → Z) :
    (List.range n).map g = List.ofFn (fun j : Fin n => g j.val) := by
  apply List.ext_getElem <;> simp

theorem Family.foldList (hR : 4 ≤ R) (n : P → ℕ) (hn : Computable n)
    {v : P × ℕ → X → Z} (hv : Family R v) (op : Z × Y → Y)
    (hop : RegisterWitness.Easy R op) (y : Y) :
    Family R (fun p x => (List.ofFn (fun j : Fin (n p) => v (p,j.val) x)).foldr
      (fun a b => op (a,b)) y) := by
  have fst : Family R (fun _ : P × ℕ => Prod.fst : P × ℕ → X × Y → X) :=
    Family.fixed (RegisterWitness.Easy.fst hR)
  have act := (Family.left (by omega : 1 ≤ R) hv (Z := Y)).comp (Family.fixed hop)
  have step := Family.pair (by omega : 3 ≤ R) fst act
  have all := step.unroll n hn
  have init := Family.pair (by omega : 3 ≤ R) (Family.identity (X := X) (P := P))
    (Family.const (by omega : 1 ≤ R) y)
  apply ((init.comp all).comp (Family.fixed (RegisterWitness.Easy.snd (by omega)))).congr
  intro p x
  rw [← range_map (fun j => v (p,j) x),List.foldr_map]
  let s := fun j (z : X × Y) => (z.1,op (v (p,j) z.1,z.2))
  have h (l : List ℕ) (w : Y) : l.foldr s (x,w) = (x,l.foldr (fun j a => op (v (p,j) x,a)) w) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [s,List.foldr_cons,ih]
  exact congrArg Prod.snd (h _ y)

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-register selection in a P192 finite series

The selected rank changes the control sequence. Each step consumes and discards
one preceding tree, and the final step copies the selected tree across the
remaining suffix. The three registers and the linear clock are independent
of the rank, number of fields, and field shapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem discard_within {R i : ℕ} (hi : i < R) : Within R (discard i) :=
  forward_within hi (by simp)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyTally
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting a parameter-dependent unary literal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily.Family

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

theorem tally {P X : Type} [Primcodable P] [Codec X] {R : ℕ} (hR : 1 ≤ R)
    (n : P → ℕ) (hn : Computable n) :
    Family R (fun p => fun _ : X => Code.tally (n p)) := by
  let ruler (p : P) := send (Code.tally (n p))
  refine ⟨fun p => (discard 0).join (Task.prepare 0 (ruler p)),
    (effective_const ltr _).join (PhysicalWalshCompile.effective_tally_prepare.comp hn),?_⟩
  intro p
  refine ⟨⟨LoomRegisters.discard_within hR, (RegisterWitness.prepare_within _).mpr hR⟩,
    20+5*(ruler p).count,fun x env r => ?_⟩
  change Fits env _ (pile 0 (send x) r) (pile 0 (ruler p) r) (_*((send x).count+1))
  apply ((fits_discard _ _ _ _).join (Task.fits_prepare 0 (ruler p) env r)).mono
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end KernelEffectiveFamily.Family

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyIterate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile-time iteration of a fixed linear command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {X : Type} [Codec X] {R : ℕ}

theorem effective_copies (c : Cmd) : Effective ltr (copies c) := by
  have h := Computable.nat_rec (σ := File) Computable.id (Computable.const (file ltr (.pass : Cmd)))
    (primrec_joinFile.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const (file ltr c))).to₂
  apply h.of_eq
  intro n
  change Nat.rec (file ltr (.pass : Cmd)) (fun _ acc => joinFile acc (file ltr c)) n = file ltr (copies c n)
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun s => joinFile s (file ltr c)) ih).trans (joinFile_file ..)

theorem Family.iterate_fixed {f : X → X} (h : RegisterWitness.Easy R f) :
    Family R (fun n : ℕ => f^[n]) := by
  obtain ⟨c,hR,hc⟩ := h
  refine ⟨copies c,effective_copies c,fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨trivial,1,fun x env r => (Fits.pass _).mono ?_⟩
    simp
  | succ n ih =>
    exact ⟨⟨ih.1,hR⟩, by dsimp only; rw [show f^[n+1] = (fun x => f (f^[n] x)) from funext (Function.iterate_succ_apply' f n)]; exact
      (Runs.comp ih.2 (show Runs c f from hc))⟩

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyMapping
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective mapping over a runtime list

One call to a compiled action processes each element. The element is parked on
register one while its tail is processed and returns to register zero before
the action runs. The total shuttle distance is linear in the input size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily
open IntegerMultiplication Code CommonRegisters GeneratorSyntax RegisterWitness

private theorem map_runs {X Y : Type} [Codec X] [Codec Y] {c : Cmd} {f : X → Y}
    (h : Runs c f) : Runs (.tie (mapBody c)) (List.map f) := by
  obtain ⟨C,hc⟩ := h
  let K := C+100
  have body (l : List X) (env : Env) (r : Deck) :
      Fits (mapBody c :: env) (mapBody c) (pile 0 (send l) r) (pile 0 (send (l.map f)) r) (K*size l) := by
    let G := mapBody c :: env
    induction l generalizing r with
    | nil =>
      apply (fits_bit (b := false) (c := fun _ => give 0 false) (fits_give false r 0 G)).mono
      simp [K]
    | cons x xs ih =>
      let xt := send x
      let tl := send xs
      let ans := send (xs.map f)
      have save := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide) xt G (pile 0 tl r)
      rw [pile_comm 1 _ r 0 tl (by decide)] at save
      have sub := Fits.again0 (ih (pile 1 xt r))
      have back := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide) xt G (pile 0 ans r)
      rw [pile_comm 1 _ r 0 ans (by decide)] at back
      have act := hc x G (pile 0 ans r)
      have pair := fits_pack (send (f x)) ans r 0 G
      apply (fits_pair (save.join (sub.join (back.join (act.join pair))))).mono
      change 42*size x + (_ + (42*size x + (C*(size x+1)+1+2)+2)+2)+2+4 ≤ _
      simp only [K,size_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one]
      omega
  refine ⟨K+1,fun l env r => ((body l env r).tie).mono ?_⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

/-- Mapping a uniformly generated family preserves its register cutoff, the
linear contract, and computability of its entire P192 source file. -/
theorem Family.mapping {P X Y : Type} [Primcodable P] [Codec X] [Codec Y] {R : ℕ}
    {f : P → X → Y} (hR : 4 ≤ R) (h : Family R f) :
    Family R (fun p => List.map (f p)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨fun p => .tie (mapBody (c p)),(mapBody_effective c he).tie,
    fun p => ⟨mapBody_within (by omega) (hc p).1,map_runs (hc p).2⟩⟩

end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveTranspose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeated fixed commands for gathering and scattering a row bank

The input arity determines how often to prepend a row to the per-address
tuples. The output arity determines how often to split off one row. Both
iterations use a fixed state type, including at arity zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveTranspose

open IntegerMultiplication IntegerMultiplication.Code MixBankLayout

variable {X : Type} [Codec X] (d : X)

open _root_.OAI.Computability.NearSquareRoot.MixBankLayout (tail_easy)

theorem easy_gatherInit : Code.Easy (gatherInit (X := X)) :=
  (Easy.snd.compose Easy.reverse).pair (Easy.fst.compose (Easy.const ([] : List X)).mapping)

theorem easy_gatherStep : Code.Easy (gatherStep d) := by
  have add : Code.Easy (fun p : List X × Bank X => prepend d p.1 p.2) :=
    (easy_zip d []).compose Easy.cons.mapping
  exact (Easy.fst.compose tail_easy).pair
    (((Easy.fst.compose (Iter.leader [])).pair Easy.snd).compose add)

omit [Codec X] in
private theorem gather_iter (rows acc : Bank X) :
    (gatherStep d)^[rows.length] (rows, acc) = ([], rows.foldl (fun a r => prepend d r a) acc) := by
  induction rows generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    exact ih (prepend d r acc)

omit [Codec X] in
private theorem align_fold (r : Tally) (s : Bank X) :
    align s.length d (r,s) = s.foldr (prepend d) (r.map fun _ => []) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change prepend d a (align s.length d (r,s)) = prepend d a _
    rw [ih]

omit [Codec X] in
theorem collect_exact (r : Tally) (rows : Bank X) :
    collect d rows.length (r,rows) = align rows.length d (r,rows) := by
  rw [collect,gatherInit]
  have e := gather_iter d rows.reverse (r.map fun _ => [])
  rw [List.length_reverse,List.foldl_reverse] at e
  change ((gatherStep d)^[rows.length] (rows.reverse,_)).2 = _
  rw [e,align_fold]

theorem easy_scatterInit : Code.Easy (scatterInit (X := X)) := Easy.identity.pair (Easy.const [])

theorem easy_scatterStep : Code.Easy (scatterStep d) :=
  (Easy.fst.compose tail_easy.mapping).pair
    (((Easy.fst.compose (Iter.leader d).mapping).pair Easy.snd).compose Easy.cons)

theorem easy_scatterDone : Code.Easy (scatterDone (X := X)) := Easy.snd.compose Easy.reverse

omit [Codec X] in
private theorem scatter_iter (n : ℕ) (columns acc : Bank X) :
    ((scatterStep d)^[n] (columns,acc)).2 = (scatter n d columns).reverse ++ acc := by
  induction n generalizing columns acc with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change ((scatterStep d)^[n] (columns.map List.tail,_)).2 = _
    rw [ih]
    simp [MixBankLayout.scatter]

omit [Codec X] in
theorem distribute_exact (n : ℕ) (columns : Bank X) : distribute d n columns = scatter n d columns := by
  simp [distribute,scatterInit,scatterDone,scatter_iter]

open KernelEffectiveFamily RegisterSelect Filter

theorem collect_family : ∀ᶠ R in atTop, Family R (collect d) := by
  filter_upwards [easy_eventually (easy_gatherInit (X := X)), easy_eventually (easy_gatherStep d),
    easy_eventually (Easy.snd : Code.Easy (@Prod.snd (Bank X) (Bank X)))] with R init step done
  exact ((Family.fixed init).comp (Family.iterate_fixed step)).comp (Family.fixed done)

theorem scatter_family : ∀ᶠ R in atTop, Family R (MixBankLayout.scatter · d ·) := by
  filter_upwards [easy_eventually (easy_scatterInit (X := X)), easy_eventually (easy_scatterStep d),
    easy_eventually (easy_scatterDone (X := X))] with R init step done
  have h : Family R (distribute d) :=
    ((Family.fixed init).comp (Family.iterate_fixed step)).comp (Family.fixed done)
  exact h.congr (distribute_exact d)

end KernelEffectiveTranspose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a child descriptor with literal arity, batch and axis inputs

One polynomial descriptor command reads its three parameters from the tape.
The input carries the active bit count in unary, bounding the smaller child
bit count that will be used as the exponent in the spectator lengths.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh PhysicalWalshNode

private theorem key : regime.Has input := regime.self

private theorem arity : Realizes regime fun t => t.a+1 := key.ez (Easy.fst.compose Easy.fst)
private theorem batch : Realizes regime World.W := key.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
private theorem wire : regime.Has descriptor := key.ez Easy.snd

private theorem level : Realizes regime fun t => t.shape.level := wire.ez (Easy.fst.compose Easy.fst)
private theorem active : Realizes regime fun t => grow (t.a+1) t.shape.level :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
private theorem width : Realizes regime fun t => t.shape.w+1 :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
private theorem prefFigure : Figure regime fun t => t.shape.pref :=
  ⟨_,wire.ez (Easy.snd.compose Easy.fst),fun t => Header.binary_value t.shape.pref⟩
private theorem suffix : Figure regime fun t => t.shape.suff :=
  ⟨_,wire.ez (Easy.snd.compose Easy.snd),fun t => Header.binary_value t.shape.suff⟩

private theorem predLevel : Realizes regime (fun t => t.shape.level-1) := level.minused (Realizes.fix 1)

private theorem childBits : Realizes regime fun t => grow (t.a+1) (t.shape.level-1) := by
  have formula : Figure regime (fun t => grow (t.a+1) (t.shape.level-1)) :=
    (Figure.natural 2).multiplied ((Figure.of_spoken arity).repeated predLevel)
  have d : Dom regime.scale (fun t => size (tally (grow (t.a+1) t.shape.level))) := Regime.Small.extent active
  apply formula.pay (d.mono ?_)
  intro t
  have hA : 1 ≤ t.a+1 := by omega
  have hle := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hA (Nat.sub_le t.shape.level 1))
  simp only [size_tally,tally_length]; unfold grow; omega

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective source specialization of the recursive descriptor command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Strip PhysicalWalshNode CommonRegisters GeneratorSyntax
open KernelEffectiveFamily Filter

private theorem supply {R : ℕ} (hr : 3 ≤ R) :
    Family R (fun k : Control => fun w : Header.Wire => (params k.1 k.2.1 k.2.2,w)) :=
  Family.pair hr (Family.pair hr (Family.tally (by omega) _ Computable.fst)
    (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp Computable.snd))
      (Family.tally (by omega) _ (Computable.snd.comp Computable.snd)))) Family.identity

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileRegisters
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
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

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRouterClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Paying for Walsh address routing at a recursive node

The rectangular swap and the guarded XOR share a word-volume factor. The
logarithmic factor from their elementary scans depends on the compact
descriptor, whose size is linear in the precision on an occupied node.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.RouterClock

open PhysicalWalsh ElementarySchedule

/-- Charge the logarithm of a work width bounded by a fixed multiple of the
input precision to one logarithm of the input precision. -/
theorem logWidth_linear_real {R : ℝ} (hR : 0 ≤ R) {w k : ℕ} (bound : (w:ℝ) ≤ R*(k+1)) :
    logWidth w ≤ (R+3 : ℝ)*logWidth k := by
  have hk := Nat.cast_nonneg (α:=ℝ) k
  have cmp : 2+(w:ℝ) ≤ ((R:ℝ)+2)*(2+k) := by nlinarith
  have logb := Real.log_le_log (by positivity : 0 < 2+(w:ℝ)) cmp
  rw [Real.log_mul (by positivity) (by positivity)] at logb
  have cheap := Real.log_le_sub_one_of_pos (show 0 < (R:ℝ)+2 by positivity)
  have hpos := one_le_logWidth k
  unfold logWidth at hpos ⊢
  nlinarith [mul_nonneg hR (show 0 ≤ Real.log (2+(k:ℝ)) by linarith)]

end PhysicalWalshNode.RouterClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetInput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging actual permutation records and total row profiles to the input width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open Filter IntegerMultiplication FixedCandidate DigitPacking FixedLayer

/-- Evaluate the proof-only total profile of the generated command at a good tuple.
The resulting row class is closed under the chronological directed layer sweep. -/
theorem profile_rowClock {P : Type*} (arena clock target : P → ℕ → ℕ) (cut : P → ℕ)
    {p : P} {ρ : ℝ} (hr : 0 ≤ ρ) (targetClock : RowClock ρ (target p))
    (profile : ∀ w ≥ cut p, arena p w = w ∧ clock p w = max w (target p w)) :
    (∀ᶠ n in atTop, arena p n = n) ∧ RowClock ρ (clock p) := by
  have sum := (RowClock.linear hr).add targetClock
  obtain ⟨B,hB,l,fit⟩ := sum
  refine ⟨(eventually_ge_atTop (cut p)).mono fun n hn => (profile n hn).1, B,hB,l,?_⟩
  filter_upwards [fit,eventually_ge_atTop (cut p)] with n h hn
  rw [(profile n hn).2]
  apply le_trans _ h
  exact_mod_cast (show max n (target p n) ≤ n+target p n by omega)

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshSharp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed recursive traces at the Walsh row's sparse clock -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedPoint DigitPacking Filter
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode KernelPass
  KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch EffectiveBoundedTask

/-- The measured packed piece and position router give a sharp release once
the operand's address width reaches the selected template's cutoff. -/
theorem WalshSharpRelease.of_packed {num den : ℕ} {r : Raw} (sel : Selected num den r)
    {router piece : Cmd} {ρ B c : ℝ} {Kpos K d : ℕ}
    (positive : 0 < ρ) (hB : 0 ≤ B) (hc : 0 ≤ c) (route : PositionRunsAt router ρ Kpos)
    (raw : let hw : 0 < (dimensions r).2 := (show 0 < 2 by decide).trans_le sel.wide
      Runs piece (fun v : PhysicalWalshNode.Admitted hw sel.plan =>
        pieceTimeBound ((dimensions r).1+1) sel.plan.calls ρ B RouterClock.logWidth
          (envelopeSetup K d (fun _ => 0)) v.val.shape)
        (fun v => pieceSpaceBound ((dimensions r).1+1) c (envelopeSetup K d (fun _ => 0)) v.val.shape)
        (rawInput hw sel.plan) (rawOutput hw sel.plan)) :
    ∃ cut, Nonempty (WalshSharpRelease sel router piece ρ cut) := by
  let H : ℝ := 96+3
  let Q : ℝ := K*((34*96:ℝ)^d+1)+0+1
  have width (k : ℕ) : (componentBits k:ℝ)+1 ≤ 96*((k:ℝ)+1) := by
    simp only [componentBits,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  obtain ⟨cut,large⟩ := eventually_atTop.mp
    (addressBits_tendsto_atTop.eventually_ge_atTop (walshTemplateCut Kpos r))
  refine ⟨cut,⟨⟨B,c,H,Q,RouterClock.logWidth,envelopeSetup K d (fun _ => 0),max d 0,Kpos,
    positive,hB,hc,by norm_num [H],by dsimp [Q] <;> positivity,
    envelopeSetup_nonneg K d (fun _ => le_rfl),route,raw,large,?_,?_⟩⟩⟩
  · intro w _ k
    refine ⟨zero_le_one.trans (RouterClock.one_le_logWidth _),
      RouterClock.logWidth_linear_real (R:=96) (by norm_num) ?_⟩
    linarith [width k]
  · intro w _ k
    exact envelopeSetup_le_power (R:=96) (Q:=0) (by norm_num) le_rfl
      (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (width k) (by simp)

/-- On a successful tuple the operand-linear arena and the row clock are
those certified by the sharp release in the total Walsh profile. -/
theorem walshProfile_rowClock {P : Type*} (arena clock : P → ℕ → ℕ) (cut : P → ℕ)
    {p : P} {ρ : ℝ} (hr : 0 ≤ ρ)
    (profile : ∀ w ≥ cut p, arena p w = w ∧ clock p w = max w (Pieces.sparseTime ρ (addressBits w))) :
    (∀ᶠ w in atTop, arena p w = w) ∧ RowClock ρ (clock p) :=
  SynchronizedPermutationBudget.profile_rowClock arena clock (fun _ w => Pieces.sparseTime ρ (addressBits w))
    cut hr (sparseTime_bound hr) profile

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshPackedProfile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effective Walsh row profile from named packed programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint DigitPacking Filter
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode KernelPass
  KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch EffectiveBoundedTask
  CommonRegisters GeneratorSyntax

/-- The row dispatcher has a total effective Walsh implementation for all
tuples. For every good tuple its named router and recursive piece yield the
fixed-exponent row clock and eventually an operand-linear arena. -/
theorem effectiveWalshPackedProfile {P : Type} [Primcodable P] {I : P → Type}
    (r : P → Raw) (hs : Computable r) {num den : P → ℕ} (sel : ∀ j,Selected (num j) (den j) (r j))
    (router piece : P → Cmd) (er : Effective ltr router) (ep : Effective ltr piece)
    (R : ℕ) (wr : ∀ j,Within R (router j)) (wp : ∀ j,Within R (piece j))
    (n : ∀ j,I j → ℕ) (hv : ∀ j i,Directory (n j i)) (dir : ∀ j,I j → Bool)
    (hd : ∀ j i,4 ≤ (box (n j i)).length) (hn : ∀ j i,2 ≤ n j i)
    (K : P → ℕ) (large : ∀ j i,walshTemplateCut (K j) (r j) ≤ addressBits (n j i))
    (route : ∀ j,PositionTotalAt (router j) (K j))
    (raw : ∀ j,let hw : 0 < (dimensions (r j)).2 := (show 0 < 2 by decide).trans_le (sel j).wide
      ∃ t s, Runs (piece j) t s (rawInput hw (sel j).plan) (rawOutput hw (sel j).plan))
    (good : P → Prop) (ρ : P → ℝ) (positive : ∀ j,good j → 0 < ρ j)
    (routeRate : ∀ j,good j → ∃ k, PositionRunsAt (router j) (ρ j) k)
    (pieceRate : ∀ j,good j → PackedPieceRate (sel j) (piece j) (ρ j)) :
    ∃ arena clock : P → ℕ → ℕ,
      EffectiveImplementsAt n hv dir hd arena clock .walsh ∧
      (∀ j w,w ≤ arena j w ∧ arena j w ≤ clock j w) ∧
      ∀ j,good j → (∀ᶠ w in atTop,arena j w = w) ∧ RowClock (ρ j) (clock j) := by
  classical
  have release j (h : good j) : ∃ cut, Nonempty (WalshSharpRelease (sel j) (router j) (piece j) (ρ j) cut) := by
    obtain ⟨k,rcost⟩ := routeRate j h
    obtain ⟨B,c,D,d,hB,hc,pcost⟩ := pieceRate j h
    exact WalshSharpRelease.of_packed (sel j) (positive j h) hB hc rcost pcost
  let cut j := if h : good j then (release j h).choose else 0
  have sharp j (h : good j) : Nonempty (WalshSharpRelease (sel j) (router j) (piece j) (ρ j) (cut j)) := by
    simpa only [cut,dite_eq_left h] using (release j h).choose_spec
  obtain ⟨arena,clock,branch,bounds,profile⟩ := effectiveWalshProfile_q684 r hs sel router piece er ep R wr wp
    n hv dir hd hn K large route raw good cut ρ sharp
  exact ⟨arena,clock,branch,bounds,fun j h =>
    walshProfile_rowClock arena clock cut (positive j h).le (profile j h)⟩

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One terminal command for all selected-bit templates

At level zero every arity has exactly two active bits. The descriptor, record
order and four-point transformation therefore agree with those for arity one.
The command below is selected once from a single family of all guarded terminal
inputs. Its compiler file and data-register bound are uniform across templates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space Filter PhysicalWalshNode KernelPass
open GeneratorSyntax CommonRegisters

theorem terminal_effective {I : Type} [Primcodable I] :
    Effective ltr (fun _ : I => terminal.command) := effective_const ltr _

theorem terminal_registers : ∀ᶠ R in atTop, Within R terminal.command :=
  RegisterSelect.within_eventually _

/-- The terminal transition of the recursive command with the precise layout
and invocation type used by `RecSpec`. -/
theorem terminal_closed {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) (scan arena : Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) (capacity : ∀ s, allowance (a+1) terminal.degree s ≤ arena s) :
    let d := spec hW p scan arena cost
    PhysicalWalsh.ClosedRuns terminal.command (fun t : d.Base => scan t.val.shape)
      (fun t => arena t.val.shape) (fun t => d.payload t.val) (fun t => d.reply t.val) := by
  intro d
  refine ⟨terminal.factor,fun t env parked b hb => ?_⟩
  have hz : t.val.shape.level = 0 := t.property
  have h := terminal.run (a+1) t.val.shape t.val.row hz (good_base hW p hz t.val.representable) env parked b hb
  have ar := Nat.mul_le_mul_left terminal.factor (Nat.succ_le_succ (capacity t.val.shape))
  have tm := ar.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (cost _)))
  change BoundedFits env terminal.command (pile 0 (buffer (a+1) t.val.shape t.val.row) parked)
    (pile 0 (buffer (a+1) t.val.shape (run hW p t.val.shape t.val.row)) parked) _ _ _
  rw [run_base hW p _ hz]
  exact h.mono tm (Nat.add_le_add_left ar _) ar

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrameHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the physical frame descriptor for all template arities

The generated key contains a cut ruler per group, the grid header, and the
wire to be returned when the work bank has finished. A single descriptor
program reads the arity and the batch width as literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.FrameHeader

open IntegerMultiplication Code Space Staff Carry Strip PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileChild CommonRegisters GeneratorSyntax Filter
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (arity)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (batch)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (wire)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (active)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (width)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (prefFigure)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (suffix)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (childBits)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (supply)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.ChildLanes (size_copies)

private theorem groupFig : Figure regime (fun t : World => groups t.W t.shape) :=
  (Figure.natural 1).maximum (prefFigure.quotients (Figure.of_spoken batch))

private theorem gridMint : Mint regime (fun t : World => PhysicalWalshGrid.header (coords t.a t.W) Shape.w t.shape) := by
  have span := arity.times childBits
  have power := (Figure.natural 2).repeated span
  have n := groupFig.multiplied (power.multiplied suffix)
  have mk := ((Mint.tally n).pair (Mint.of_has width)).pair
    (((Mint.tally groupFig).pair (Mint.tally suffix)).pair (Mint.of_has span))
  convert mk using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  simp only [PhysicalWalshGrid.header,KernelScaleBank.count_eq,Function.comp_apply]
  rfl

private theorem rulerMint : Mint regime (fun t : World => rulers t.a t.W t.shape) := by
  let cuts (t : World) := Header.cuts (t.a+1) t.W t.shape
  have innerF : Figure regime (fun t : World => inner (t.a+1) t.shape) :=
    ((Figure.natural 2).repeated active).multiplied suffix
  obtain ⟨clock,dc,calcCuts⟩ := (show Mint regime cuts from (Mint.tally groupFig).pair (Mint.tally innerF))
  refine ⟨clock,dc,?_⟩
  have copied := (generate (X := Tally)).on cuts
  simp only [cuts,Header.cuts,tally_length] at copied
  apply (calcCuts.compose copied).bound 9
  intro t
  let g := groups t.W t.shape
  let x := tally (inner (t.a+1) t.shape)
  have hg : 1 ≤ g := Nat.le_max_left ..
  have hx := Nat.le_mul_of_pos_left (size x) hg
  have hG := Nat.le_mul_of_pos_right g (Nat.succ_pos (size x))
  change clock t + size (tally g,x) + (g+1)*size x + 1 ≤ 9*(clock t + size (List.replicate g x)+1)
  simp only [size_prod,size_copies,size_tally (tally g),tally_length]
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at *
  omega

/-- The cost includes every emitted ruler cell; the compact computation has a
single polynomial degree for all template arities and batch widths. -/
theorem minted : Mint regime (fun t : World => fields t.a t.W t.shape) :=
  rulerMint.pair (gridMint.pair (Mint.of_has wire))

private theorem fields_size (a W : ℕ) (s : Shape) (hs : 0 < s.level) {d : ℕ} (hd : 1 ≤ d) :
    size (fields a W s) ≤ 70*(allowance (a+1) d s+1) := by
  let A := a+1
  let v := allowance A d s
  have grid := Header.grid_size W a s hs
  have wit : Header.scale A s ≤ v := by
    have p := Nat.pow_le_pow_right (Nat.succ_pos (Header.scale A s)) hd
    rw [pow_one] at p
    exact (Nat.le_succ _).trans (p.trans (Nat.le_add_left ..))
  have vol := nodeVolume_le A d s
  have gross : count A s+s.w+1 ≤ v := by
    apply le_trans _ vol
    dsimp [nodeVolume] <;> nlinarith
  have g : groups W s ≤ s.pref := max_le s.pref_pos (Nat.div_le_self ..)
  have innerP : 1 ≤ inner A s := Nat.mul_pos (pow_pos (by decide) _) s.suff_pos
  have small : groups W s*(2*inner A s+2) ≤ 4*count A s := by
    calc
      _ ≤ s.pref*(4*inner A s) := Nat.mul_le_mul g (by omega)
      _ = _ := by dsimp [PhysicalWalshNode.count] <;> ring
  change size (List.replicate (groups W s) (tally (inner A s))) +
    (size (PhysicalWalshGrid.header (coords a W) Shape.w s) + Header.scale A s + 1) + 1 ≤ 70*(v+1)
  rw [size_copies,size_tally,tally_length]
  change _ ≤ 10*(count A s+s.w+1)+8 at grid
  change groups W s*(2*inner A s+2)+1 + (_ + Header.scale A s +1)+1 ≤ 70*(v+1)
  omega

/-- One effective command per `(a,W)` generates the frame key and uses a
uniform register bound. Per-command constants may depend on the template. -/
theorem compiled : ∃ (emit : ℕ × ℕ → Cmd) (N d : ℕ), Effective ltr emit ∧ 1 ≤ d ∧
    (∀ k, Within N (emit k)) ∧ ∀ a W, ∃ C : ℕ, ∀ s : Shape, 0 < s.level →
    (∀ env park, Fits env (emit (a,W)) (pile 0 (send (Header.wire (a+1) s)) park)
      (pile 0 (send (fields a W s)) park) (C*(allowance (a+1) d s+1))) ∧
      size (fields a W s) ≤ C*(allowance (a+1) d s+1) := by
  obtain ⟨clock,dom,body,K,r⟩ := minted
  obtain ⟨d,D,dc⟩ := dom
  obtain ⟨N,hr,rb⟩ := ((eventually_ge_atTop 3).and (RegisterSelect.within_eventually body)).exists
  obtain ⟨pre,ep,hpre⟩ := supply hr
  let key (k : ℕ × ℕ) : Control := (k.1+1,k.2,0)
  have hk : Computable key := (Computable.succ.comp Computable.fst).pair (Computable.snd.pair (Computable.const 0))
  refine ⟨fun k => (pre (key k)).join body,N,d+1,(show Effective ltr (pre ∘ key) from ep.comp hk).join
    (effective_const ltr body),by omega,fun k => ⟨(hpre _).1,rb⟩,?_⟩
  intro a W
  let k := key (a,W)
  obtain ⟨B,hB⟩ := (hpre k).2
  let P := size (params k.1 k.2.1 k.2.2)+2
  let C := D*P^d
  refine ⟨B+K*(C+71)+72,fun s hs => ?_⟩
  let t : World := ⟨a,W,0,s⟩
  let v := allowance (a+1) (d+1) s
  let n := Header.scale (a+1) s+1
  have en : 0 < n := Nat.succ_pos _
  have nd : n^d ≤ v := (Nat.pow_le_pow_right en (Nat.le_succ _)).trans (Nat.le_add_left ..)
  have nv : n ≤ v := by
    have := Nat.pow_le_pow_right en (show 1 ≤ d+1 by omega)
    rw [pow_one] at this
    exact this.trans (Nat.le_add_left ..)
  have inp : regime.scale t+1 ≤ P*n := by
    change size (params (a+1) W 0)+Header.scale (a+1) s+1+1 ≤ (size (params (a+1) W 0)+2)*(Header.scale (a+1) s+1)
    rw [Nat.mul_succ,Nat.add_mul]; omega
  have cost := (dc t).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left inp d))
  rw [mul_pow,← Nat.mul_assoc] at cost
  have cv : clock t ≤ C*(v+1) := cost.trans (Nat.mul_le_mul_left _ (nd.trans (Nat.le_succ _)))
  have vol := fields_size a W s hs (d := d+1) (by omega)
  change size (fields a W s) ≤ 70*(v+1) at vol
  have localCost : clock t+size (fields a W s)+1 ≤ (C+71)*(v+1) := by rw [Nat.add_mul]; omega
  constructor
  · intro env park
    have first := hB (Header.wire (a+1) s) env park
    have second := r t env park
    apply (first.join second).mono
    have hp := Nat.mul_le_mul_left B (nv.trans (Nat.le_succ _))
    change B*n ≤ B*(v+1) at hp
    have hb := Nat.mul_le_mul_left K localCost
    rw [← Nat.mul_assoc] at hb
    change B*n + K*(clock t+size (fields a W s)+1)+2 ≤ (B+K*(C+71)+72)*(v+1)
    simp only [Nat.add_mul]; omega
  · change _ ≤ (B+K*(C+71)+72)*(v+1)
    simp only [Nat.add_mul]; omega

end PhysicalWalshCompile.FrameHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileScan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named linear scans on bounded intermediate packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh

variable {I : Type} {V : I → ℕ} {p q r : I → Tree} {c d : Cmd}

theorem Small.fork (hp : Small V p) (hq : Small V q) : Small V (fun i => .fork (p i) (q i)) := by
  obtain ⟨C,hc⟩ := hp
  obtain ⟨D,hd⟩ := hq
  refine ⟨C+D+1,fun i => ?_⟩
  have := hc i; have := hd i
  simp only [Tree.count,Nat.add_mul,Nat.one_mul]; omega

theorem Small.left {a b : I → Tree} (h : Small V (fun i => .fork (a i) (b i))) : Small V a := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun i => (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans (h i))⟩

theorem Small.right {a b : I → Tree} (h : Small V (fun i => .fork (a i) (b i))) : Small V b := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun i => (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans (h i))⟩

namespace Scan

theorem output (h : Scan c V p q) : Small V q := by
  obtain ⟨C,hc⟩ := h.input
  obtain ⟨D,hd⟩ := (show Task V p q from ⟨c,h.time⟩).sizeBound
  exact ⟨C+D,fun i => by rw [Nat.add_mul]; exact (hd i).trans (Nat.add_le_add_right (hc i) _)⟩

theorem seq (h : Scan c V p q) (g : Scan d V q r) : Scan (c.join d) V p r := by
  obtain ⟨C,hc⟩ := h.time
  obtain ⟨D,hd⟩ := g.time
  refine ⟨h.input,C+D+2,fun i env s => ((hc i env s).join (hd i env s)).mono ?_⟩
  simp only [Nat.add_mul]; omega

theorem park (h : Scan c V p q) (z : I → Tree) (hz : Small V z) :
    Scan (left c) V (fun i => .fork (p i) (z i)) (fun i => .fork (q i) (z i)) := by
  obtain ⟨C,hc⟩ := h.time
  refine ⟨h.input.fork hz,C+7,fun i env s => ?_⟩
  apply (fits_pair ((hc i env (pile 0 (z i) s)).join (fits_pack (q i) (z i) s 0 env))).mono
  rw [Nat.add_mul]; omega

theorem linear {A B : Type} [Codec A] [Codec B] {f : A → B} (h : KernelEffectiveFamily.Runs c f)
    (a : I → A) (small : Small V (send ∘ a)) : Scan c V (send ∘ a) (fun i => send (f (a i))) := by
  obtain ⟨D,hd⟩ := h
  obtain ⟨C,hc⟩ := small
  refine ⟨⟨C,hc⟩,D*(C+1),fun i env s => (hd (a i) env s).mono ?_⟩
  have cap := hc i
  change size (a i) ≤ C*(V i+1) at cap
  rw [Nat.mul_assoc,Nat.succ_mul]
  exact Nat.mul_le_mul_left D (by omega)

theorem closed (h : Scan c V p q) : ClosedRuns c V V p q := by
  obtain ⟨C,hc⟩ := h.input
  obtain ⟨D,hd⟩ := h.time
  refine ⟨C+D,fun i env park b hpark => ?_⟩
  have cap := (hpark.pile 0 (p i)).mono (Nat.add_le_add_left (hc i) b)
  have clock : D*(V i+1) ≤ (C+D)*(V i+1) := by rw [Nat.add_mul]; omega
  apply (BoundedFits.of_fits (hd i env park) (cap := b+(C+D)*(V i+1)) (depth := (C+D)*(V i+1)) ?_ clock).mono clock le_rfl le_rfl
  intro j
  have hj := cap j
  rw [Nat.add_mul]; omega

end Scan
end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrameCode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear header-preserving framing around an emitted lane scanner -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.FrameCode

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode CommonRegisters GeneratorSyntax
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (left_within)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (computable_leftFile)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (leftFile_file)

theorem arrange_easy (X : Type) [Codec X] : Easy (arrange (X := X)) :=
  (((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd))

private theorem effective_left {J : Type} [Primcodable J] {p : J → Cmd} (h : Effective ltr p) :
    Effective ltr (fun j => left (p j)) :=
  (computable_leftFile.comp h).of_eq (fun _ => leftFile_file _)

theorem effective {J : Type} [Primcodable J] {header lane : J → Cmd} (arrangeCmd finish : Cmd)
    (hh : Effective ltr header) (hl : Effective ltr lane) :
    Effective ltr (fun j => make (header j) arrangeCmd (lane j) finish) :=
  (((effective_left hh).join (effective_const ltr arrangeCmd)).join (effective_left hl)).join (effective_const ltr finish)

theorem within {n : ℕ} {h a l f : Cmd} (hn : 0 < n) (hh : Within n h) (ha : Within n a)
    (hl : Within n l) (hf : Within n f) : Within n (make h a l f) :=
  ⟨⟨⟨left_within hn hh,ha⟩,left_within hn hl⟩,hf⟩

/-- Exact time and packet semantics of the named program, with a general final projection. -/
theorem scan {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z] {V : I → ℕ}
    {header arrangeCmd lane finish : Cmd} {wire : I → Header.Wire} {cuts : I → Cuts} {key : I → Saved}
    {trans : Cuts × X → Y} {out : Y × Saved → Z} {x : I → X}
    (hh : Scan header V (send ∘ wire) (fun i => send (cuts i,key i)))
    (ha : KernelEffectiveFamily.Runs arrangeCmd (arrange (X := X)))
    (hl : KernelEffectiveFamily.Runs lane trans) (hf : KernelEffectiveFamily.Runs finish out)
    (hs : Small V (send ∘ x)) :
    Scan (make header arrangeCmd lane finish) V (fun i => send (wire i,x i))
      (fun i => send (out (trans (cuts i,x i),key i))) := by
  have h₀ := hh.park (send ∘ x) hs
  have h₁ := Scan.linear ha (fun i => ((cuts i,key i),x i)) h₀.output
  have h₂ := (Scan.linear hl (fun i => (cuts i,x i)) h₁.output.left).park (send ∘ key) h₁.output.right
  have h₃ := Scan.linear hf (fun i => (trans (cuts i,x i),key i)) h₂.output
  exact ((h₀.seq h₁).seq h₂).seq h₃

end PhysicalWalshCompile.FrameCode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrameValues
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Values and storage expenses of the compiled recursive Walsh frames -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.FrameValues

open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode ChildLanes

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (cell)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (flat_cells)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (bank_cells)

theorem split_eq (a W : ℕ) (s : Shape) (hs : 0 < s.level) (hd : W^s.level ∣ s.pref) (x : Data s) :
    ChildLanes.split W (FrameHeader.rulers a W s, flat (a+1) s x) = bank a W s (lane (a+1) W s x) := by
  have p := split_stream (List.finRange (groups W s)) (fun g j => List.ofFn (cell (a+1) W s x g j))
    (inner (a+1) s) (fun _ _ _ => List.length_ofFn)
  simpa only [List.length_finRange,flat_cells s hs hd,bank_cells s hs,bank,FrameHeader.rulers] using p

theorem merge_eq (a W : ℕ) (hW : 0 < W) (s : Shape) (hs : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (y : Fin W → Data s) :
    ChildLanes.merge W (FrameHeader.rulers a W s,bank a W s y) = flat (a+1) s (unlane (a+1) hW s y) := by
  let x := unlane (a+1) hW s y
  have p := merge_rows (List.finRange (groups W s)) (fun g j => List.ofFn (cell (a+1) W s x g j))
    (inner (a+1) s) (fun _ _ _ => List.length_ofFn)
  simpa only [List.length_finRange,flat_cells s hs hd,bank_cells s hs,x,lane_unlane,bank,FrameHeader.rulers] using p

private theorem cells_le (A : ℕ) (s : Shape) :
    count A s * (4*(s.w+1)+4) ≤ 8*nodeVolume A s := by
  unfold nodeVolume
  rw [Nat.mul_left_comm 8]
  gcongr <;> omega

theorem flat_size (A d : ℕ) (s : Shape) (x : Data s) :
    size (flat A s x) ≤ 8*(allowance A d s+1) := by
  rw [PhysicalWalshNode.flat_size]
  have h := (cells_le A s).trans (Nat.mul_le_mul_left 8 (nodeVolume_le A d s))
  omega

theorem bank_size (a W d : ℕ) (s : Shape) (hs : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (y : Fin W → Data s) : size (bank a W s y) ≤ 10*(allowance (a+1) d s+1) := by
  let A := a+1
  have step : ∀ j : Fin W, size ((PhysicalWalshGrid.layout (coords a W) Shape.w).store s (y j)) ≤
      (groups W s*inner A s)*(4*(s.w+1)+4)+1 := by
    intro j
    change size (((coords a W).rows s).map (Dusk.mark ∘ y j)) ≤ _
    rw [coords_range a W s hs,← List.map_map,PhysicalWalsh.Padding.marks_size,List.length_map,List.length_range]
  have h := PhysicalWalshBank.size_rows_le _ _ step
  change size (bank a W s y) ≤ W*((groups W s * inner A s)*(4*(s.w+1)+4)+1+1)+1 at h
  have hg := groups_mul hs hd
  have hg' : W ≤ s.pref := by
    rw [← hg]
    exact Nat.le_mul_of_pos_left W (Nat.le_max_left ..)
  have hw : W ≤ count A s := hg'.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by decide) _) s.suff_pos))
  have h' : W*((groups W s * inner A s)*(4*(s.w+1)+4)+1+1)+1 =
      count A s*(4*(s.w+1)+4)+2*W+1 := by
    dsimp only [count]
    rw [← hg]
    ring
  rw [h'] at h
  have vol := nodeVolume_le A d s
  have wle : count A s ≤ nodeVolume A s := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have full := cells_le A s
  change _ ≤ 10*(allowance A d s+1)
  omega

end PhysicalWalshCompile.FrameValues

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileLaneTools
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling lists of a varying finite number of lane queries -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Lanes

open IntegerMultiplication Code KernelEffectiveFamily

variable {P X Y : Type} [Primcodable P] [Codec X] [Codec Y] {R : ℕ}

/-- The number of emitted operations can vary with the template while all
instructions use the same register pool. -/
theorem listOfFn (hR : 4 ≤ R) (n : P → ℕ) (hn : Computable n)
    {v : P × ℕ → X → Y} (hv : Family R v) :
    Family R (fun p x => List.ofFn (fun j : Fin (n p) => v (p,j.val) x)) := by
  apply (Family.foldList hR n hn hv (fun z : Y × List Y => z.1 :: z.2) RegisterWitness.Easy.cons []).congr
  intro p x
  simp

/-- A compiled duplicate of each block ruler for every lane in the template. -/
theorem repeat_family (hR : 4 ≤ R) : Family R (fun n : ℕ => List.replicate (α := X) n) := by
  simpa only [List.ofFn_const, id_eq] using listOfFn hR id Computable.id
    (Family.identity (P := ℕ × ℕ) (X := X) (R := R))

end PhysicalWalshCompile.Lanes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileLane
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective compilation of the child bank split and merge operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Lanes

open IntegerMultiplication Code KernelEffectiveFamily Filter RegisterSelect

variable {A : Type} [Codec A]

private theorem segment_easy : Code.Easy (segment (A := A)) :=
  (Piecework.easySegment Easy.fst Easy.snd).fstCompose

/-- All recursive bank-split arities use one register cutoff. The command
family includes a certificate of computation of every emitted program file. -/
theorem split_family : ∀ᶠ R in atTop, Family R (PhysicalWalsh.ChildLanes.split (A := A)) := by
  filter_upwards [eventually_ge_atTop 4, easy_eventually (segment_easy (A := A)),
      easy_eventually (segment_easy (A := List A)),
      easy_eventually (Easy.flatten : Code.Easy (List.flatten (α := Tally))),
      easy_eventually (Easy.flatten.mapping : Code.Easy (List.map (List.flatten (α := A)))),
      KernelEffectiveTranspose.scatter_family ([] : List A)] with R hR cut group flat squash scatter
  have fst' := Family.fixed (P := ℕ) (RegisterWitness.Easy.fst (X := List Tally) (Y := List A) hR)
  have r := Family.mapping hR (repeat_family (X := Tally) hR)
  have widths := (fst'.comp r).comp (Family.fixed flat)
  have t := Family.tally (X := Tally) (by omega : 1 ≤ R) id Computable.id
  have phases := fst'.comp (Family.mapping hR t)
  have blocks := (Family.pair (by omega) widths (Family.fixed (RegisterWitness.Easy.snd (by omega)))).comp
    (Family.fixed cut)
  exact (((Family.pair (by omega) phases blocks).comp (Family.fixed group)).comp scatter).comp (Family.fixed squash)

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.ChildLanes (cutRows)

/-- The reverse program is correct on arbitrary ruler packets, including
empty groups or records and zero lanes. -/
theorem merge_family : ∀ᶠ R in atTop, Family R (PhysicalWalsh.ChildLanes.merge (A := A)) := by
  filter_upwards [eventually_ge_atTop 4, easy_eventually (segment_easy (A := A)),
      easy_eventually (Iter.facile ([] : List A)),
      easy_eventually (Easy.ruler (Easy.fst : Code.Easy (Prod.fst (α := List Tally) (β := List (List A))))),
      easy_eventually (Easy.flatten : Code.Easy (List.flatten (α := List A))),
      easy_eventually (Easy.flatten : Code.Easy (List.flatten (α := A))),
      KernelEffectiveTranspose.collect_family ([] : List A)] with R hR sg pick lengths flattenBlocks flat collect
  let S := List Tally × List (List A)
  have j := Family.tally (X := S) (by omega : 1 ≤ R) (Prod.snd (α := ℕ) (β := ℕ)) Computable.snd
  have row := (Family.pair (by omega) (Family.fixed (RegisterWitness.Easy.snd (by omega))) j).comp (Family.fixed pick)
  have v := (Family.pair (by omega) (Family.fixed (RegisterWitness.Easy.fst hR)) row).comp (Family.fixed sg)
  have cuts : Family R (cutRows (A := A)) := listOfFn hR id Computable.id v
  have result := (((Family.pair (by omega) (Family.fixed lengths) cuts).comp collect).comp (Family.fixed flattenBlocks)).comp
    (Family.fixed flat)
  apply result.congr
  intro W x
  have hlen : (cutRows W x).length = W := List.length_ofFn
  have h := KernelEffectiveTranspose.collect_exact ([] : List A) (ruler x.1) (cutRows W x)
  rw [hlen] at h
  exact congrArg (fun m : List (List (List A)) => m.flatten.flatten) h

end PhysicalWalshCompile.Lanes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileFrames
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective commands for opening and closing each rectangular node bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshContext
open GeneratorSyntax CommonRegisters Filter

/-- The full frame emitters have a joint computability proof, one data-register
ceiling, and one descriptor degree across every template width and arity. -/
theorem compileFrames : ∃ (prep restore : ℕ × ℕ → Cmd) (R d : ℕ), Effective ltr prep ∧ Effective ltr restore ∧
    1 ≤ d ∧ (∀ k, Within R (prep k) ∧ Within R (restore k)) ∧ ∀ a W, Framing a W d (prep (a,W)) (restore (a,W)) := by
  obtain ⟨header,N,d,eh,hd,wh,hframe⟩ := FrameHeader.compiled
  obtain ⟨ca,hca⟩ := FrameCode.arrange_easy Flat
  obtain ⟨cb,hcb⟩ := FrameCode.arrange_easy Bank
  obtain ⟨sv,hsv⟩ := (show Easy save from Easy.snd.pair Easy.fst)
  obtain ⟨st,hst⟩ := (show Easy strip from (Easy.fst.compose Easy.snd).pair Easy.snd)
  obtain ⟨fn,hfn⟩ := (show Easy finish from (Easy.snd.compose Easy.snd).pair Easy.fst)
  obtain ⟨R,rpos,hr,wa,wb,ws,wt,wf,⟨sp,es,hsp⟩,me,em,hme⟩ := (show ∀ᶠ R : ℕ in atTop,
    0 < R ∧ N ≤ R ∧ Within R ca ∧ Within R cb ∧ Within R sv ∧ Within R st ∧ Within R fn ∧
    KernelEffectiveFamily.Family R (ChildLanes.split (A := Dusk.Pair)) ∧
    KernelEffectiveFamily.Family R (ChildLanes.merge (A := Dusk.Pair)) from by
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N,RegisterSelect.within_eventually ca,
      RegisterSelect.within_eventually cb,RegisterSelect.within_eventually sv,RegisterSelect.within_eventually st,
      RegisterSelect.within_eventually fn,Lanes.split_family (A := Dusk.Pair),Lanes.merge_family (A := Dusk.Pair)] with R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩).exists
  let prep (k : ℕ × ℕ) := FrameCode.make (header k) ca (sp k.2) sv
  let restore (k : ℕ × ℕ) := st.join (FrameCode.make (header k) cb (me k.2) fn)
  refine ⟨prep,restore,R,d,FrameCode.effective ca sv eh (es.comp Computable.snd),
    (effective_const ltr st).join (FrameCode.effective cb fn eh (em.comp Computable.snd)),hd,?_,?_⟩
  · intro k
    have wh' := RegisterSelect.within_mono hr _ (wh k)
    exact ⟨FrameCode.within rpos wh' wa (hsp k.2).1 ws,wt,FrameCode.within rpos wh' wb (hme k.2).1 wf⟩
  intro a W hW I s positive divides V layout
  let wire := Header.wire (a+1) ∘ s
  let key (i : I) : FrameCode.Saved := (PhysicalWalshGrid.header (coords a W) Shape.w (s i),wire i)
  let cuts := FrameHeader.rulers a W ∘ s
  obtain ⟨C,h⟩ := hframe a W
  have bound : Small V (fun i => send (cuts i,key i)) := ⟨C,fun i => (h (s i) (positive i)).2⟩
  have generate : Scan (header (a,W)) V (send ∘ wire) (fun i => send (cuts i,key i)) :=
    ⟨bound.right.right, C,fun i => (h (s i) (positive i)).1⟩
  constructor
  · intro x
    let row (i : I) := flat (a+1) (s i) (x i)
    have small : Small V (send ∘ row) := ⟨8,fun i => FrameValues.flat_size _ _ _ _⟩
    have run := (FrameCode.scan generate hca (hsp W).2 hsv small).closed
    change ClosedRuns _ _ _ _ (fun i => send (key i,FrameValues.bank a W (s i) (lane (a+1) W (s i) (x i))))
    simpa only [prep,buffer,wire,save,cuts,row,Function.comp_def,FrameValues.split_eq a W _ (positive _) (divides _)] using run
  · intro y
    let bank (i : I) := FrameValues.bank a W (s i) (y i)
    have small : Small V (send ∘ bank) := ⟨10,fun i => FrameValues.bank_size _ _ _ _ (positive i) (divides i) _⟩
    have pre := Scan.linear hst (fun i => (key i,bank i)) (bound.right.fork small)
    have run := (pre.seq (FrameCode.scan generate hcb (hme W).2 hfn small)).closed
    change ClosedRuns _ _ _ (fun i => send (key i,bank i)) (fun i => send (wire i,flat (a+1) (s i) (unlane (a+1) hW (s i) (y i))))
    simpa only [restore,wire,finish,cuts,key,bank,Function.comp_def,FrameValues.merge_eq a W hW _ (positive _) (divides _)] using run

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNodeStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named successor of the recursive Walsh program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
  (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)

/-- The command opens the bank, evaluates the selected template and restores
the original record order. Frame scans do not add to the recursive call count. -/
theorem successor {d : ℕ} (prep body restore : Cmd) (frames : Framing a W d prep restore)
    (capacity : ∀ s, allowance (a+1) d s ≤ arena s)
    (runBody : Dispatch.Body hw p scan arena cost body) :
    let vm := spec hw p scan arena cost
    PhysicalWalsh.Runs ((prep.join body).join restore) vm.meter p.calls
      (fun t : vm.Step => t.val.shape) (fun t => vm.payload t.val) (fun t => vm.reply t.val) := by
  intro vm
  let u := fun t : vm.Step => t.val.shape
  let x := fun t : vm.Step => t.val.row
  let src := fun t : vm.Step => lane (a+1) W (u t) (x t)
  let dst := fun t : vm.Step => (nodeOps hw p).applyPlan p (u t) (src t)
  obtain ⟨down,up⟩ := frames hw vm.Step u (fun t => t.property) (fun t => t.val.batches)
  have ar (t : vm.Step) := capacity (u t)
  have tm (t : vm.Step) := (ar t).trans (cost (u t))
  have begin' := PhysicalWalsh.Runs.closed (m := vm.meter) (u := u) ((down x).mono tm ar)
  have end' := PhysicalWalsh.Runs.closed (m := vm.meter) (u := u) ((up dst).mono tm ar)
  have h := (begin'.seq runBody).seq end'
  change PhysicalWalsh.Runs _ vm.meter p.calls u (fun t => buffer (a+1) (u t) (x t))
    (fun t => buffer (a+1) (u t) (run hw p (u t) (x t)))
  have answer (t : vm.Step) := run_step hw p (u t) t.property (x t)
  simpa only [Nat.zero_add,Nat.add_zero,answer,src,dst] using h

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileEntry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed entry command for the compiled recursive Walsh family

The recursion flag comes from the leading level ruler in the compact node
header. The same scan retains the complete input stream for every template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space Filter PhysicalWalshNode KernelPass
open GeneratorSyntax CommonRegisters PhysicalWalsh
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (dispatch)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (dispatch_easy)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (dispatch_wire)

private theorem entry_scan : Scans entry dispatch :=
  Classical.choose_spec (exists_scanner dispatch_easy)

theorem entry_effective {I : Type} [Primcodable I] : Effective ltr (fun _ : I => entry) :=
  effective_const ltr entry

theorem entry_registers : ∀ᶠ R in atTop, Within R entry := RegisterSelect.within_eventually _

/-- The command tags the node at any arity and input shape, with the
descriptor and every subsequent record retained. -/
theorem entry_shape {I : Type} (A : I → ℕ) (s : I → Shape) (x : (i : I) → Data (s i)) :
    ClosedRuns entry (fun i => allowance (A i) 1 (s i)) (fun i => allowance (A i) 1 (s i))
      (fun i => buffer (A i) (s i) (x i))
      (fun i => .fork (.atom (decide (0 < (s i).level))) (buffer (A i) (s i) (x i))) := by
  obtain ⟨C,run⟩ := entry_scan
  refine ⟨C*11,fun i env parked b hb => ?_⟩
  let v := (Header.wire (A i) (s i),flat (A i) (s i) (x i))
  have h := run v env parked b hb
  have sz : size v ≤ 10*(allowance (A i) 1 (s i)+1) := Header.payload_size ..
  have small : size v + 1 ≤ 11*(allowance (A i) 1 (s i)+1) := by omega
  have cap := Nat.mul_le_mul_left C small
  rw [← Nat.mul_assoc] at cap
  dsimp only [v] at h
  rw [dispatch_wire] at h
  exact h.mono cap (Nat.add_le_add_left cap _) cap

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNodeTrace
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Keeping the recursive command on a descendant-closed family of shapes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
  (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)

/-- The emitted base and successor execute on occupied shapes at every
lexical child jump. -/
theorem namedTrace (base step : Cmd)
    (one : let d := spec hw p scan arena cost
      ClosedRuns base (fun x : d.Base => scan x.val.shape) (fun x => arena x.val.shape)
        (fun x => d.payload x.val) (fun x => d.reply x.val))
    (next : let d := spec hw p scan arena cost
      Runs step d.meter p.calls (fun x : d.Step => x.val.shape) (fun x => d.payload x.val)
        (fun x => d.reply x.val)) :
    NamedTrace hw p scan arena cost (.tie (decodeBit base step)) := by
  let vm := spec hw p scan arena cost
  let d := vm.restrict (withinWidth (a+1))
  apply d.tieNamed base step
  · exact one.on (fun x : d.Base => (⟨x.val.val,x.property⟩ : vm.Base))
  · obtain ⟨C,run⟩ := next
    refine ⟨C,fun x env time space permit park b hp => ?_⟩
    apply run (⟨x.val.val,x.property⟩ : vm.Step) env time space _ park b hp
    intro y child
    exact permit ⟨y,withinWidth_child hw child x.val.property⟩ child

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileTie
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective closure of the physical Walsh recursion

The physical program reads the tag in the query before running the base case
or the open successor. The emitted files contain the enclosing tie in every
recursive site's lexical scope.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax PhysicalWalsh

variable {J : Type} [Primcodable J]

private theorem effective_splitRoot (z : ℕ) (f : J → Bool → Cmd) (p : J → Cmd)
    (hf : ∀ b, Effective ltr (fun j => f j b)) (hp : Effective ltr p) :
    Effective ltr (fun j => splitRoot z (f j) (p j)) := by
  unfold splitRoot
  apply effective_look ltr (Computable.const z)
  intro a
  apply (effective_const ltr (.pop z)).join
  rcases a with _|(_|_|_)
  · exact effective_const _ _
  · exact hf _
  · exact hp
  · exact effective_const _ _

/-- Both branches use the same data-register assignment at all recursion levels. -/
theorem tied_within {N : ℕ} (hN : 0 < N) {base step : Cmd} (hb : Within N base) (hs : Within N step) :
    Within N (.tie (decodeBit base step)) := by
  change Within N (splitRoot 0 _ _)
  exact RegisterWitness.splitRoot_within.mpr ⟨hN,trivial,trivial,
    RegisterWitness.splitRoot_within.mpr ⟨hN,hb,hs,trivial⟩⟩

/-- The emitted file is the actual tie of the varying checked commands. -/
theorem effective_tied {base step : J → Cmd} (hb : Effective ltr base) (hs : Effective ltr step) :
    Effective ltr (fun j => .tie (decodeBit (base j) (step j))) := by
  apply Effective.tie
  apply effective_splitRoot 0 (fun _ _ => .pass) _ (fun _ => effective_const _ _)
  apply effective_splitRoot 0 (fun j b => bif b then step j else base j) (fun _ => .pass)
  · intro b
    cases b
    · exact hb
    · exact hs
  · exact effective_const _ _

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating and closing the recursive command for each selected plan -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass
open GeneratorSyntax CommonRegisters Filter

/-- Generate the signed-record interpreter from the actual plan command.
The descriptor degree and register bound are independent of the template.
The emitted command is selected before its run's resource bounds and results. -/
theorem compile {J : Type} [Primcodable J] (dims : J → ℕ × ℕ) (dimsC : Computable dims)
    (emit : J → Cmd) (emitC : Effective ltr emit) (M : ℕ) (reg : ∀ j, Within M (emit j)) :
    ∃ (tagged : J → Cmd) (R D : ℕ), 1 ≤ D ∧ 0 < R ∧
      Effective ltr tagged ∧ Effective ltr (fun j => entry.join (tagged j)) ∧
      (∀ j, Within R (entry.join (tagged j))) ∧
      ∀ j (hw : 0 < (dims j).2) (p : Plan ((dims j).1+1) (dims j).2 (dims j).2)
        (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
        (∀ s, allowance ((dims j).1+1) D s ≤ arena s) → Dispatch.Body hw p scan arena cost (emit j) →
        AllTrace hw p scan arena cost (tagged j) ∧ NamedTrace hw p scan arena cost (tagged j) := by
  obtain ⟨prep,restore,K,f,hp,hr,hf,hK,hframes⟩ := compileFrames
  obtain ⟨R,pos,RK,RM,baseFit,entryFit⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop K).and ((eventually_ge_atTop M).and (terminal_registers.and entry_registers)))).exists
  let step j := ((prep (dims j)).join (emit j)).join (restore (dims j))
  let tagged j := Prog.tie (decodeBit terminal.command (step j))
  have prepC : Effective ltr (fun j => prep (dims j)) := hp.comp dimsC
  have restoreC : Effective ltr (fun j => restore (dims j)) := hr.comp dimsC
  have stepC : Effective ltr step := (prepC.join emitC).join restoreC
  have taggedC : Effective ltr tagged := effective_tied terminal_effective stepC
  have fit (j : J) : Within R (step j) :=
    ⟨⟨RegisterSelect.within_mono RK _ (hK _).1,RegisterSelect.within_mono RM _ (reg j)⟩,
      RegisterSelect.within_mono RK _ (hK _).2⟩
  let D := max terminal.degree f
  refine ⟨tagged,R,D,hf.trans (le_max_right ..),pos,taggedC,entry_effective.join taggedC,
    fun j => ⟨entryFit,tied_within pos baseFit (fit j)⟩,?_⟩
  intro j hw p scan arena cost capacity body
  have one := terminal_closed hw p scan arena cost
    (fun s => (allowance_mono (le_max_left terminal.degree f) s).trans (capacity s))
  have next := successor hw p scan arena cost _ _ _ (hframes (dims j).1 (dims j).2)
    (fun s => (allowance_mono (le_max_right terminal.degree f) s).trans (capacity s)) body
  exact ⟨(spec hw p scan arena cost).tieNamed terminal.command (step j) one next,
    namedTrace hw p scan arena cost terminal.command (step j) one next⟩

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNodeQualitative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite execution budgets for every admitted recursive Walsh piece -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass

private theorem finiteRecurrence {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
    (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s) (C : ℕ) :
    ∃ f : Shape → ℕ, Nonempty ((spec hw p scan arena cost).Recurrence p.calls C f f) := by
  let B := treeBudget (a+1) W p.calls C scan
  let f (s : Shape) := B s.level s
  let next (s : Shape) := Finset.univ.sup (fun i : Fin (a+1) => B (s.level-1) (descend (a+1) W i s))
  have child {u v : Shape} (h : childShape (a+1) W u v) : f v ≤ next u := by
    obtain ⟨_,_,i,rfl⟩ := h
    exact Finset.le_sup (f:=fun j : Fin (a+1) => B (u.level-1) (descend (a+1) W j u)) (Finset.mem_univ i)
  have base (u : Shape) (h : u.level = 0) : f u = C*(scan u+1) := by
    simp only [f,h,B,treeBudget]
  have step (u : Shape) (h : 0 < u.level) : f u = C*(scan u+1)+(p.calls+1)*next u := by
    unfold f
    rw [show u.level = (u.level-1)+1 by omega]
    rfl
  refine ⟨f,⟨next,next,child,child,fun u h => (base u h).ge,?_,?_,?_⟩⟩
  · intro u h
    rw [base u h]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (cost u))
  · intro u h
    rw [step u h]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
  · intro u h
    rw [step u h]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (cost u)))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.calls))

/-- A traced recursive command, prefixed by the actual tag scan, has a finite
execution on every admitted input without any growth assumption on the meter. -/
theorem total_of_trace {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
    (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s) (cmd : Cmd)
    (run : AllTrace hw p scan arena cost cmd) :
    ∃ t s, EffectiveBoundedTask.Runs (entry.join cmd) t s (rawInput hw p) (rawOutput hw p) := by
  let vm := spec hw p scan arena cost
  let u (i : Admitted hw p) := i.val.shape
  obtain ⟨C,exec⟩ := run
  obtain ⟨f,⟨cert⟩⟩ := finiteRecurrence hw p scan arena cost C
  have node : EffectiveBoundedTask.Runs cmd (f ∘ u) (f ∘ u)
      (fun i => vm.query i.val) (rawOutput hw p) := by
    refine ⟨1,fun i env park b hb => ?_⟩
    have h := exec f f cert i.val env park b hb
    exact h.mono (by simp [u,spec]) (by simp [u,spec]) (by simp [u,spec])
  have start : EffectiveBoundedTask.Runs entry (fun i => allowance (a+1) 1 (u i))
      (fun i => allowance (a+1) 1 (u i)) (rawInput hw p) (fun i => vm.query i.val) :=
    entry_shape (fun _ => a+1) u (fun i => i.val.row)
  exact ⟨_,_,AgendaOps.compose start node⟩

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNodeRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_route _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_renumber _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and workspace of the emitted program for a selected Walsh piece -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode (local_le_charge)

/-- The integral charges for time and peak workspace apply to the very
program returned by the compiler, with the initial query tag included. -/
theorem rawPieceNamed (cmd : Cmd) (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s)
    (run : NamedTrace hw p scan arena cost cmd)
    (capacity : ∀ s, withinWidth (a+1) s → allowance (a+1) 1 s ≤ arena s)
    (ρ c : ℝ) (L P : ℕ → ℝ) (hc : 0 ≤ c) (hL : ∀ w, 0 ≤ L w)
    (ht : ∀ s, withinWidth (a+1) s → (scan s : ℝ)+1 ≤
      localTime (a+1) ρ c (L s.w) (P s.w) s.level (bitVolume (a+1) s))
    (hs : ∀ s, withinWidth (a+1) s → (arena s : ℝ)+1 ≤
      localSpace c (P s.w) s.level (bitVolume (a+1) s)) :
    EffectiveBoundedTask.Runs (entry.join cmd)
      (fun v : Admitted hw p => pieceTime (a+1) W p.calls ρ c L P v.val.shape)
      (fun v => pieceSpace (a+1) W c P v.val.shape) (rawInput hw p) (rawOutput hw p) := by
  let vm := spec hw p scan arena cost
  let d := vm.restrict (withinWidth (a+1))
  let l := (chargeLayout hw p scan arena cost).restrict (withinWidth (a+1))
  let u (v : Admitted hw p) := v.val.shape
  let T (v : Admitted hw p) := pieceTime (a+1) W p.calls ρ c L P (u v)
  let S (v : Admitted hw p) := pieceSpace (a+1) W c P (u v)
  let query (v : Admitted hw p) := vm.query v.val
  have tag := entry_shape (fun _ : Admitted hw p => a+1) u (fun v => v.val.row)
  have tagged : EffectiveBoundedTask.Runs entry T S (rawInput hw p) query := by
    apply tag.mono
    · intro v
      have h := Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans (ht _ v.property))
      exact (capacity _ v.property).trans ((cost _).trans (h.trans (local_le_charge ..)))
    · intro v
      have h := Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans (hs _ v.property))
      exact (capacity _ v.property).trans (h.trans (local_le_charge ..))
  apply tagged.sequence
  obtain ⟨D,exec⟩ := run
  let t := fun w => localTime (a+1) ρ c (L w) (P w)
  let s := fun w => localSpace c (P w)
  have cert := l.recurrence (C := 1) (calls := p.calls) t s
    (fun w => localTime_mono hc (hL w)) (fun _ => localSpace_mono hc)
    (fun v => by simp only [one_mul,Nat.cast_add,Nat.cast_one]; exact ht v.val v.property)
    (fun v => by simp only [one_mul,Nat.cast_add,Nat.cast_one]; exact hs v.val v.property)
  have scaled := cert.scale D
  simp only [Nat.mul_one] at scaled
  refine ⟨D,fun v env park b hb => ?_⟩
  have h := exec _ _ scaled v env park b hb
  exact h.mono (Nat.mul_le_mul_left D (Nat.le_succ _))
    (Nat.add_le_add_left (Nat.mul_le_mul_left D (Nat.le_succ _)) b)
    (Nat.mul_le_mul_left D (Nat.le_succ _))

/-- A single command on all admitted inputs meets the closed-form time and
workspace bounds for a strictly saving selected-bit template. -/
theorem routedNamedPieceRate (d : ℕ) (hd : 1 ≤ d)
    (arity : 2 ≤ a+1) (wide : 2 ≤ W) {ρ : ℝ} (hr : 0 ≤ ρ)
    (saving : (p.calls : ℝ)/W < ((a+1 : ℕ):ℝ)^ρ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (extra : Shape → ℕ) (cmd : Cmd),
    NamedTrace hw p (nodeScan a W d extra) (nodeArena a W d) (fun _ => Nat.le_add_right ..) cmd →
    ∀ (c : ℝ) (L P : ℕ → ℝ), 0 ≤ c → (∀ w, 1 ≤ L w) → (∀ w, 0 ≤ P w) →
    (∀ s, withinWidth (a+1) s → (extra s : ℝ) ≤
      localTime (a+1) ρ c (L s.w) (P s.w) s.level (bitVolume (a+1) s)) →
    ∃ B : ℝ, 0 ≤ B ∧ EffectiveBoundedTask.Runs (entry.join cmd)
      (fun v : Admitted hw p => pieceTimeBound (a+1) p.calls ρ B L (envelopeSetup K d P) v.val.shape)
      (fun v => pieceSpaceBound (a+1) (4*K+c) (envelopeSetup K d P) v.val.shape)
      (rawInput hw p) (rawOutput hw p) := by
  obtain ⟨K,hK,cap⟩ := max_arena_allowance_le a W d hd
  refine ⟨K,hK,fun extra cmd trace c L P hc hL hP router => ?_⟩
  let arena := nodeArena a W d
  let scan := nodeScan a W d extra
  let G : ℝ := 4*K+c
  let Q := envelopeSetup K d P
  have gc : 0 ≤ G := by dsimp [G] <;> positivity
  have l (w) : 0 ≤ L w := zero_le_one.trans (hL w)
  have q (w) : 0 ≤ Q w := envelopeSetup_nonneg K d hP w
  have time (s : Shape) (h : withinWidth (a+1) s) : (scan s:ℝ)+1 ≤
      localTime (a+1) ρ G (L s.w) (Q s.w) s.level (bitVolume (a+1) s) :=
    scan_envelope arity h (hL s.w) (Nat.add_le_add_right (cap s) (extra s)) (router s h)
  have space (s : Shape) (h : withinWidth (a+1) s) : (arena s:ℝ)+1 ≤
      localSpace G (Q s.w) s.level (bitVolume (a+1) s) := by
    apply arena_envelope (extra := 0) arity h
    · simpa only [arena,nodeArena,Nat.add_zero] using cap s
    · exact_mod_cast add_nonneg (mul_nonneg hc (bitVolume_nonneg _ _)) (hP s.w)
  have task := rawPieceNamed hw p cmd scan arena (fun _ => Nat.le_add_right ..) trace
    (fun s _ => (allowance_mono hd s).trans (le_max_left ..)) ρ G L Q gc l time space
  obtain ⟨B,hB,clock⟩ := pieceTime_le (by omega : 1 ≤ a+1) hw hr gc saving
  exact ⟨B,hB,task.mono (fun v => clock L Q l q v.val.shape) (fun v => pieceSpace_le wide gc q v.val.shape)⟩

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNodeRoutedFor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Totality and the sharp clock for an externally selected physical program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass ComputableSyntax
open GeneratorSyntax CommonRegisters PhysicalWalshContext

/-- Every successful flat routing implementation yields a terminating raw
piece on all admitted inputs, with no cost requirement on the routing clocks.
The efficient routing estimates give the separate sharp bounds on exactly the
same emitted command. -/
theorem compileRoutedTotalFor {Z : Type} [Primcodable Z] (s : ℕ → Raw) (hs : Computable s)
    (good : ∀ j, (interpreted (s j)).Good (j+3) (2*(j+2)))
    (flat : Z × Raw → Op → Cmd) (eff : Effective ltr (Function.uncurry flat))
    (M : ℕ) (bounded : ∀ r op, Within M (flat r op)) :
    ∃ (cmd : Z × ℕ → Cmd) (R D : ℕ), Computable (Dispatch.dimensions ∘ s) ∧ Computable (rawPrecisionCutoff ∘ s) ∧
      Effective ltr cmd ∧ 0 < R ∧ 1 ≤ D ∧ (∀ j, Within R (cmd j)) ∧
      ∃ sel : (j : ℕ) → Dispatch.Selected (j+3) (2*(j+2)) (s j),
      (∀ (z : Z) (j : ℕ) (scan arena : PhysicalWalshNode.Shape → ℕ),
        let a := (Dispatch.dimensions (s j)).1
        let W := (Dispatch.dimensions (s j)).2
        let hw : 0 < W := by have := (sel j).wide; dsimp [W]; omega
        Dispatch.XorRuns (fun raw => flat (z,raw)) a W (s j).2 scan arena →
        ∃ t r, EffectiveBoundedTask.Runs (cmd (z,j)) t r
          (rawInput hw (sel j).plan) (rawOutput hw (sel j).plan)) ∧
      ∀ (j d : ℕ), D ≤ d →
        let a := (Dispatch.dimensions (s j)).1
        let W := (Dispatch.dimensions (s j)).2
        let p := (sel j).plan
        let hw : 0 < W := by have := (sel j).wide; dsimp [W]; omega
        let ρ := ((j+3 : ℕ) : ℝ)/(2*(j+2) : ℕ)
        ∃ K : ℕ, 1 ≤ K ∧ ∀ (z : Z) (extra : PhysicalWalshNode.Shape → ℕ),
          Dispatch.XorRuns (fun raw => flat (z,raw)) a W (s j).2 (nodeScan a W d extra) (nodeArena a W d) →
          ∀ (c : ℝ) (L P : ℕ → ℝ), 0 ≤ c → (∀ w, 1 ≤ L w) → (∀ w, 0 ≤ P w) →
          (∀ t, withinWidth (a+1) t → (extra t : ℝ) ≤ localTime (a+1) ρ c (L t.w) (P t.w) t.level
            (bitVolume (a+1) t)) →
          ∃ B : ℝ, 0 ≤ B ∧ EffectiveBoundedTask.Runs (cmd (z,j))
            (fun v : Admitted hw p => pieceTimeBound (a+1) p.calls ρ B L (envelopeSetup K d P) v.val.shape)
            (fun v => pieceSpaceBound (a+1) (4*K+c) (envelopeSetup K d P) v.val.shape)
            (rawInput hw p) (rawOutput hw p) := by
  obtain ⟨emit,N,e,hdims,hcut,he,_,_,fit,sel,body⟩ := Dispatch.midpointWithFor_q684 s hs good flat eff M bounded
  obtain ⟨tag,R,f,hf,hR,_,out,equip,checked⟩ := compile
    (fun z : Z × ℕ => Dispatch.dimensions (s z.2)) (hdims.comp Computable.snd) emit he N fit
  refine ⟨fun j => entry.join (tag j),R,max f e,hdims,hcut,out,hR,hf.trans (le_max_left ..),equip,sel,?_,?_⟩
  · intro z j scan arena a W hw routes
    let D := max f e
    let V (t : PhysicalWalshNode.Shape) := max (max (scan t) (arena t)) (nodeArena a W D t)
    have caps {n : ℕ} (hn : n ≤ D) (t : PhysicalWalshNode.Shape) : allowance (a+1) n t ≤ V t :=
      (allowance_mono hn t).trans ((le_max_left ..).trans (le_max_right ..))
    have fit (t : PhysicalWalshNode.Shape) : routeArena (coords a W) PhysicalWalshNode.Shape.w
        (Header.wire (a+1)) t ≤ V t := (le_max_right ..).trans (le_max_right ..)
    have widened : Dispatch.XorRuns (fun raw => flat (z,raw)) a W (s j).2 V V := by
      intro op tag hi hj apart
      exact (routes op tag hi hj apart).mono (fun _ => (le_max_left ..).trans (le_max_left ..))
        (fun _ => (le_max_right ..).trans (le_max_left ..))
    have run := body z j V V (fun _ => le_rfl) (caps (le_max_right ..)) fit widened
    exact total_of_trace hw (sel j).plan V V (fun _ => le_rfl) (tag (z,j))
      (checked (z,j) hw (sel j).plan V V (fun _ => le_rfl) (caps (le_max_left ..)) run).1
  · intro j d hd a W p hw ρ
    have hf' : f ≤ d := (le_max_left ..).trans hd
    have he' : e ≤ d := (le_max_right ..).trans hd
    have positive : 2 ≤ a+1 := (by decide : 2 ≤ 5).trans (sel j).large
    have hr : 0 ≤ ρ := by dsimp [ρ] <;> positivity
    obtain ⟨K,hK,rate⟩ := routedNamedPieceRate hw p d (hf.trans hf') positive (sel j).wide hr (sel j).saving
    refine ⟨K,hK,fun z extra routes => ?_⟩
    let scan := nodeScan a W d extra
    let arena := nodeArena a W d
    have cost (t) : arena t ≤ scan t := Nat.le_add_right ..
    have capacity (n : ℕ) (h : n ≤ d) (t : PhysicalWalshNode.Shape) : allowance (a+1) n t ≤ arena t :=
      (allowance_mono h t).trans (le_max_left ..)
    have run := body z j scan arena cost (capacity e he') (fun _ => le_max_right ..) routes
    exact rate extra (tag (z,j)) (checked (z,j) hw p scan arena cost (capacity f hf') run).2

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedPhysicalKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical recursive Walsh execution for the selected literal templates

The arity, bank width, rounded update and recursive-call saving in the tape
bound all refer to the same parsed template. The arithmetic correctness
cutoff is computed from the actual code file.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open PhysicalWalshNode PhysicalWalsh.Pieces

theorem midpoint_bounds (j : ℕ) : 1/2 < Generator.midExponent j ∧ Generator.midExponent j ≤ 1 := by
  constructor
  ·
    unfold Generator.midExponent
    have h : 0 < 1/(2*((j:ℝ)+2)) := by positivity
    linarith
  ·
    unfold Generator.midExponent
    have h : 1/(2*((j:ℝ)+2)) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    linarith

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshCompiler
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From the physical XOR opcodes to both costs of the same compiled piece -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1500000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile PhysicalWalshCompile.Dispatch
open CommonRegisters GeneratorSyntax EffectiveBoundedTask

/-- A larger proof allowance leaves the compiled instruction unchanged. -/
theorem SharpXorCosts.atDegree {flat : Raw → Op → Cmd} {r : Raw} {ρ : ℝ}
    (h : SharpXorCosts flat r ρ 0) (D : ℕ) : SharpXorCosts flat r ρ D := by
  obtain ⟨d,_,extra,c,hc,runs,bound⟩ := h
  refine ⟨max d D,le_max_right ..,extra,c,hc,?_,bound⟩
  have grown t : nodeArena (dimensions r).1 (dimensions r).2 d t ≤
      nodeArena (dimensions r).1 (dimensions r).2 (max d D) t :=
    max_le_max_right _ (allowance_mono (le_max_left d D) t)
  intro op tag hi hj apart
  exact (runs op tag hi hj apart).mono (fun i => Nat.add_le_add_right (grown _) _) (fun i => grown _)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshCompilerFor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal compiled pieces for a specified signed template selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1500000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile PhysicalWalshCompile.Dispatch
open CommonRegisters GeneratorSyntax EffectiveBoundedTask

/-- The selector is an input to the compiler so every arithmetic component
can retain the same selected signed word and precision threshold. -/
theorem compiledPieceProfilesFor {Z : Type} [Primcodable Z] (r : ℕ → Raw) (hs : Computable r)
    (good : ∀ j, (interpreted (r j)).Good (j+3) (2*(j+2)))
    (flat : Z × Raw → Op → Cmd) (eff : Effective ltr (Function.uncurry flat))
    (M : ℕ) (bounded : ∀ q op, Within M (flat q op)) :
    ∃ (cmd : Z × ℕ → Cmd) (R D : ℕ), Effective ltr cmd ∧ 0 < R ∧ 1 ≤ D ∧
      (∀ p,Within R (cmd p)) ∧ ∃ sel : (j : ℕ) → Selected (j+3) (2*(j+2)) (r j), ∀ z j,
        (TotalXorCosts (fun a => flat (z,a)) (r j) → TotalPiece (sel j) (cmd (z,j))) ∧
        (SharpXorCosts (fun a => flat (z,a)) (r j) (Generator.midExponent j) D →
          PackedPieceRate (sel j) (cmd (z,j)) (Generator.midExponent j)) := by
  obtain ⟨cmd,R,D,_,_,hc,hR,hD,reg,sel,total,rate⟩ := Node.compileRoutedTotalFor r hs good flat eff M bounded
  refine ⟨cmd,R,D,hc,hR,hD,reg,sel,fun z j => ⟨?_,?_⟩⟩
  · rintro ⟨scan,arena,h⟩
    exact total z j scan arena h
  · rintro ⟨d,hd,extra,c,hc,run,bound⟩
    have eqn : (((j+3:ℕ):ℝ)/(2*(j+2):ℕ)) = Generator.midExponent j := by
      unfold Generator.midExponent
      push_cast
      have hj := Nat.cast_nonneg (α:=ℝ) j
      field_simp
      ring
    obtain ⟨K,_,ready⟩ := rate j d hd
    rw [eqn] at ready
    obtain ⟨B,hB,exec⟩ := ready z extra run c RouterClock.logWidth (fun _ => 0) hc
      RouterClock.one_le_logWidth (fun _ => le_rfl) bound
    exact ⟨B,4*K+c,K,d,hB,by positivity,exec⟩

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshCompiledRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The full effective Walsh row branch from physical routing instructions

The literal signed kernel selected by the enclosing scheduler also generates
the recursive piece code. Arbitrary guesses use its total physical
executions. A good guess has the sparse row clock and an eventual linear
arena for the same file.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking Filter
open KernelPass KernelPass.ComputableSyntax PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompile PhysicalWalshCompile.Dispatch PhysicalWalsh.GatherProgram
open CommonRegisters GeneratorSyntax EffectiveBoundedTask

/-- The only local program premises concern the actual, named physical bit
position router and flat controlled XOR opcodes. -/
theorem compiledWalshRowsFor {P : Type} [Primcodable P] {I : P → Type}
    (exponent : P → ℕ) (he : Computable exponent) (r : ℕ → Raw) (hs : Computable r)
    (valid : ∀ j,(interpreted (r j)).Good (j+3) (2*(j+2)))
    (flat : P × Raw → Op → Cmd) (ef : Effective ltr (Function.uncurry flat))
    (F : ℕ) (wf : ∀ y op,Within F (flat y op))
    (router : P → Cmd) (er : Effective ltr router) (R : ℕ) (wr : ∀ p,Within R (router p))
    (radius : P → ℕ) (rt : ∀ p,PositionTotalAt (router p) (radius p))
    (xt : ∀ p, TotalXorCosts (fun a => flat (p,a)) (r (exponent p)))
    (good : P → Prop)
    (rf : ∀ p,good p → ∃k, PositionRunsAt (router p) (Generator.midExponent (exponent p)) k)
    (xf : ∀ p,good p → SharpXorCosts (fun a => flat (p,a)) (r (exponent p))
      (Generator.midExponent (exponent p)) 0)
    (n : ∀ p,I p → ℕ) (hv : ∀ p i,Directory (n p i)) (dir : ∀ p,I p → Bool)
    (hd : ∀ p i,4 ≤ (box (n p i)).length) (hn : ∀ p i,2 ≤ n p i)
    (large : ∀ p i,walshTemplateCut (radius p) (r (exponent p)) ≤ addressBits (n p i)) :
    ∃ arena clock : P → ℕ → ℕ,
      EffectiveImplementsAt n hv dir hd arena clock .walsh ∧
      (∀ p w,w ≤ arena p w ∧ arena p w ≤ clock p w) ∧
      ∀ p,good p → (∀ᶠ w in atTop,arena p w = w) ∧ RowClock (Generator.midExponent (exponent p)) (clock p) := by
  obtain ⟨cmd,N,D,emit,_,_,reg,sel,run⟩ := compiledPieceProfilesFor r hs valid flat ef F wf
  let piece p := cmd (p,exponent p)
  have ep : Effective ltr piece := emit.comp (Computable.id.pair he)
  exact effectiveWalshPackedProfile (fun p => r (exponent p)) (hs.comp he) (fun p => sel (exponent p))
    router piece er ep (max R N) (fun p => RegisterSelect.within_mono (le_max_left ..) _ (wr p))
    (fun p => RegisterSelect.within_mono (le_max_right ..) _ (reg _)) n hv dir hd hn radius large rt
    (fun p => (run p (exponent p)).1 (xt p))
    good (fun p => Generator.midExponent (exponent p)) (fun p _ =>
      (show (0:ℝ)<1/2 by norm_num).trans (midpoint_bounds (exponent p)).1) rf
    (fun p ok => (run p (exponent p)).2 ((xf p ok).atDegree D))

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric read direction of the native position program

A native instruction reads each output position through its position table.
Reading a routed payload applies the inverse native map. The resulting numeric
address moves source bits to the destinations specified in the table.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PositionCloth

open IntegerMultiplication.Adic Controlled Controlled.PositionProgram

private theorem address_of_reads {k : ℕ} (p : Equiv.Perm (Fin k)) (a b : Block 2 k)
    (read : prefixBit b = prefixBit a ∘ p.symm) :
    flatAddress 2 k b = BoxFin.bitAddress p (flatAddress 2 k a) := by
  apply (BoxFin.addressDigits k).injective
  funext j
  obtain ⟨i,rfl⟩ := p.surjective j
  change (flatAddress 2 k b).val.testBit (p i).val =
    (BoxFin.bitAddress p (flatAddress 2 k a)).val.testBit (p i).val
  rw [BoxFin.bitAddress_testBit,flatAddress_val,flatAddress_val,← prefixBit_number,← prefixBit_number]
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun read (p i)

/-- Numeric address of the native forward position update. -/
theorem flat_native {k : ℕ} (p : Equiv.Perm (Fin k)) (a : Block 2 k) :
    flatAddress 2 k (permuteNative p a) = BoxFin.bitAddress p.symm (flatAddress 2 k a) :=
  address_of_reads p.symm a _ (permuteNative_bits p a)

end PhysicalWalsh.PositionCloth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered fixed-point records in the native position permuter

Each record travels as one film containing both component words. Their equal
lengths let the receiver retrieve the split point by halving the film's ruler.
The native permutation therefore requires one linear conversion at either end.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PositionCloth

open IntegerMultiplication Code Adic Packed Strip Loom FixedPoint Space
open Controlled Controlled.PositionProgram Controlled.Reflections
noncomputable section

private theorem films_size (l : Dusk.Film) : size l = 2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [size_cons,List.length_cons,ih,show size b = 1 from rfl]
    omega

private theorem ties_size (l : List Dusk.Pair) : size (l.map Dusk.tie) ≤ size l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,size_cons,films_size,Dusk.tie_length,size_prod,Bits.size_word]
    omega

variable {I : Type} (k : I → ℕ) (x : (i : I) → Fin (2^k i) → Record (k i))

private theorem native_encode (i : I) :
    nativeRows k (fun i a => x i (flatAddress 2 (k i) a)) i = send (filmRows (x i)) := by
  unfold nativeRows DigitPacking.recordCloth cloth stackRun
  simp only [stripe_eq',Dusk.stockera]
  have tab := line_tab_addresses 2 (k i) (fun j => Dusk.tie (Dusk.mark (x i j)))
  simpa only [Function.comp_def,filmRows,Odd.words,List.map_ofFn] using congrArg send tab

end
end PhysicalWalsh.PositionCloth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accounting for arbitrary position routing before and after a selected Walsh pass

The positional permutation compiler can spend a fixed polynomial in the
address width on its small tables, in addition to the record passes.
These estimates absorb both charges, including the singleton row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled.Reflections

theorem position_setup_bound (e : ℕ) : ∃ C : ℕ, ∀ k, (k+1)^e ≤ C*(Pieces.sparseSpace k+1) := by
  obtain ⟨D,b⟩ := polynomial_le_multiple_array_length e
  refine ⟨D,fun k => (b k).trans (Nat.mul_le_mul_left _ ?_)⟩
  cases k with
  | zero => decide
  | succ n => exact (Nat.le_mul_of_pos_right (2^(n+1)) (Nat.succ_pos _)).trans (Nat.le_succ _)

theorem position_time_bound {ρ : ℝ} (hr : 0 ≤ ρ) (e : ℕ) :
    ∃ B : ℕ, ∀ k : ℕ, (Odd.time k:ℝ)*(1+(k:ℝ))^ρ + ((k+1:ℕ):ℝ)^e ≤ B*(Pieces.sparseTime ρ k+1:ℕ) := by
  obtain ⟨D,d⟩ := Pieces.odd_time_le (ρ:=0) le_rfl
  obtain ⟨E,hE⟩ := position_setup_bound e
  refine ⟨3*D+E+2,fun k => ?_⟩
  have extra : (((k+1:ℕ):ℝ)^e) ≤ (E:ℝ)*(Pieces.sparseTime ρ k+1:ℕ) := by
    exact_mod_cast (hE k).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Pieces.space_le_clock hr k) 1))
  have time : (Odd.time k:ℝ)*(1+(k:ℝ))^ρ ≤ (3*D+1:ℕ)*(Pieces.sparseTime ρ k+1:ℕ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Odd.time,GridTask.recordCost,Pieces.sparseTime]
    let V := (2:ℝ)^k*k
    let Z := 1+Real.log (2+(k:ℝ))
    let R := (1+(k:ℝ))^ρ
    have hz : 1 ≤ Z := by unfold Z; linarith [Real.log_nonneg (show 1 ≤ 2+(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k])]
    have hv : 1 ≤ V := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hk)
    have vz := one_le_mul_of_one_le_of_one_le hv hz
    have clk : Pieces.sparseTime 0 k = ⌈V*Z⌉₊ := by simp [Pieces.sparseTime,V,Z]
    have cceil := (Nat.ceil_lt_add_one (zero_le_one.trans vz)).le
    have base : (Odd.time k:ℝ) ≤ 3*D*(V*Z) := by
      have given := d k
      rw [clk] at given
      have c : (Odd.time k:ℝ) ≤ (D:ℝ)*((⌈V*Z⌉₊:ℕ)+1) := by exact_mod_cast given
      apply c.trans
      calc
        _ ≤ (D:ℝ)*(3*(V*Z)) := mul_le_mul_of_nonneg_left (by linarith only [vz,cceil]) (Nat.cast_nonneg D)
        _ = _ := by ring
    have hc : V*Z*R ≤ (Pieces.sparseTime ρ k:ℝ) := by
      simpa only [Pieces.sparseTime,V,Z,R,mul_right_comm] using Nat.le_ceil (V*R*Z)
    have mult := mul_le_mul_of_nonneg_right base (show 0 ≤ R by unfold R; positivity)
    change (Odd.time k:ℝ)*R ≤ _
    apply mult.trans
    rw [mul_assoc (3*(D:ℝ))]
    have b := mul_le_mul_of_nonneg_left hc (show 0 ≤ (3:ℝ)*D by positivity)
    push_cast
    apply b.trans
    nlinarith only [Nat.cast_nonneg (α:=ℝ) (Pieces.sparseTime ρ k),Nat.cast_nonneg (α:=ℝ) D]
  push_cast at time extra ⊢
  nlinarith only [time,extra,Nat.cast_nonneg (α:=ℝ) (Pieces.sparseTime ρ k)]

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCommandRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native bit-cloth volume and the selected Walsh clock -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open FixedPoint Controlled.PositionProgram

theorem native_volume_bound (k : ℕ) : nativeVolume k ≤ 192*Odd.volume k := by
  unfold nativeVolume Odd.volume componentBits
  rw [Nat.mul_left_comm 192]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem native_clock {ρ : ℝ} (hr : 0 ≤ ρ) (k : ℕ) :
    (nativeVolume k : ℝ)*((positionFactor ρ k : ℝ)+1) ≤ 768*(Odd.time k:ℝ)*(1+(k:ℝ))^ρ := by
  have v : (nativeVolume k : ℝ) ≤ 192*(Odd.volume k:ℝ) := by exact_mod_cast native_volume_bound k
  have rate := mul_le_mul v (positionFactor_time hr k) (by positivity) (by positivity)
  apply rate.trans_eq
  unfold Odd.time Odd.volume GridTask.recordCost positionRate
  push_cast
  rw [add_comm (k:ℝ) 1]
  ring

/-- The native router and the two conversion scans satisfy the sparse time and
space estimates uniformly over address widths, including width zero. -/
theorem native_sparse_bounds {ρ : ℝ} (hr : 0 ≤ ρ) : ∃ B : ℕ, ∀ k,
    nativeVolume k*(positionFactor ρ k+1)+Odd.volume k+1 ≤ B*(Pieces.sparseTime ρ k+1) ∧
    nativeVolume k+Odd.volume k+1 ≤ B*(Pieces.sparseSpace k+1) := by
  obtain ⟨D,time⟩ := position_time_bound hr 0
  refine ⟨768*D+387,fun k => ?_⟩
  have t := native_clock hr k
  have pay := time k
  rw [pow_zero] at pay
  have time' : (nativeVolume k*(positionFactor ρ k+1):ℕ) ≤ (768*D)*(Pieces.sparseTime ρ k+1) := by
    have h : (nativeVolume k : ℝ)*((positionFactor ρ k:ℝ)+1) ≤ (768*D:ℕ)*(Pieces.sparseTime ρ k+1:ℕ) := by
      push_cast at pay ⊢
      linarith only [pay,t]
    exact_mod_cast h
  have space := Pieces.odd_volume_le k
  have clock := Pieces.space_le_clock hr k
  have n := native_volume_bound k
  rw [Nat.add_mul,Nat.add_mul]
  constructor <;> omega

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named native position router on physical Walsh records

The forward native read at an output address agrees with the inverse numeric
bit-address permutation. The selected Walsh program therefore supplies its
position table directly to the native command. Each film conversion scans the
record array once, regardless of the supplied command's time bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled Controlled.Reflections
open Adic Strip PositionCloth CommonRegisters KernelEffectiveFamily GeneratorSyntax Filter
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth (native_encode)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth (ties_size)

noncomputable section

theorem positionCmd_effective {J : Type} [Primcodable J] {r : J → Cmd} (hr : Effective ltr r) :
    Effective ltr (fun j => positionCmd (r j)) :=
  ((effective_const _ _).join hr).join (effective_const _ _)

theorem positionCmd_within (R : ℕ) : ∃ S, 0 < S ∧ ∀ n, Within R n → Within S (positionCmd n) := by
  obtain ⟨S,hS,hp,hu⟩ := ((eventually_gt_atTop R).and
    ((RegisterSelect.within_eventually packWords_easy.choose).and
     (RegisterSelect.within_eventually easy_untie.mapping.choose))).exists
  exact ⟨S,by omega,fun n hn => ⟨⟨hp,RegisterSelect.within_mono hS.le n hn⟩,hu⟩⟩

theorem filmRun {native : Cmd} {K : ℕ} {t r : NativeInput K → ℕ}
    (read : (q : NativeInput K) → Equiv.Perm (Block 2 q.val.k))
    (p : (q : NativeInput K) → Equiv.Perm (Fin (2^q.val.k)))
    (numeric : ∀ q a, flatAddress 2 q.val.k (read q a) = p q (flatAddress 2 q.val.k a))
    (h : NativeAt native t r read) :
    EffectiveBoundedTask.Runs (positionCmd native) (fun q => t q+Odd.volume q.val.k)
      (fun q => r q+Odd.volume q.val.k) (fun q => send (table q.val.positions,Odd.words q.val.row))
      (fun q => send (Odd.words (q.val.row ∘ p q))) := by
  let k (q : NativeInput K) := q.val.k
  let x (q : NativeInput K) := q.val.row
  let y (q : NativeInput K) := x q ∘ p q
  let v (q : NativeInput K) := (table q.val.positions, Odd.words (x q))
  have dest (q : NativeInput K) : nativeRows k (fun q a => x q (flatAddress 2 (k q) (read q a))) q =
      send (filmRows (y q)) := by
    simpa only [numeric,k,y,Function.comp_def] using native_encode k y q
  have transfer : EffectiveBoundedTask.Runs native t r (fun q => send (table q.val.positions,filmRows (x q)))
      (fun q => send (filmRows (y q))) := by
    apply AgendaOps.conform h (fun _ => rfl) (fun _ => rfl) _ dest
    intro q
    dsimp only
    rw [native_encode]
    rfl
  have pre := AgendaOps.easy packWords_easy v
  have post := AgendaOps.easy easy_untie.mapping (fun q => filmRows (y q))
  have recover q : (filmRows (y q)).map untie = Odd.words (y q) := by
    simp [filmRows,Odd.words,Function.comp_def]
  simp only [recover] at post
  have run := AgendaOps.compose (AgendaOps.compose pre transfer) post
  apply run.bound 900 900 <;> intro q
  all_goals
    have ht := table_volume q.val.positions
    have hx := row_volume (x q)
    have hy := (ties_size (Odd.words (y q))).trans (row_volume (y q))
    change size (filmRows (y q)) ≤ 400*Odd.volume q.val.k+1 at hy
  · change size (v q)+t q+size (filmRows (y q))+1 ≤ 900*(t q+Odd.volume q.val.k+1)
    simp only [v,size_prod]; omega
  · change max (max (size (v q)+size (v q)) (r q)) (size (filmRows (y q))+size (filmRows (y q)))+1 ≤ _
    simp only [v,size_prod]; omega

/-- The forward native route is correct for arbitrary physical budgets. This
variant also applies to templates whose reserve guesses give a larger clock. -/
theorem positionCmd_runs {native : Cmd} {K : ℕ} {t r : NativeInput K → ℕ}
    (h : NativeAt native t r (fun q => flatBitPullback q.val.positions)) :
    EffectiveBoundedTask.Runs (positionCmd native) (fun q => t q+Odd.volume q.val.k)
      (fun q => r q+Odd.volume q.val.k) (fun q => send (table q.val.positions,Odd.words q.val.row))
      (fun q => send (Odd.words (q.val.row ∘ (BoxFin.bitAddress q.val.positions).symm))) := by
  apply filmRun _ _ _ h
  intro q a
  simpa only [permuteNative_pullback,BoxFin.bitAddress_symm] using flat_native q.val.positions a

/-- Physical routing on the native line yields the required original-order
Walsh record router with the same command for every large width and table. -/
theorem positionRunsAt_of_native {native : Cmd} {ρ : ℝ} {K : ℕ} (hr : 0 ≤ ρ)
    (h : NativePositionAt native ρ K) : PositionRunsAt (positionCmd native) ρ K := by
  have t := positionCmd_runs h
  obtain ⟨B,hB⟩ := native_sparse_bounds hr
  exact t.bound B B (fun q => (hB q.val.k).1) (fun q => (hB q.val.k).2)

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRectangleRouter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing the original Walsh record array with a named rectangular interchanger -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code FixedPoint Controlled Adic Strip
open CommonRegisters GeneratorSyntax

noncomputable section

theorem rectangleRouter_effective {J : Type} [Primcodable J] {low high : J → ℕ}
    {rectangle : J → Cmd} (hl : Computable low) (hh : Computable high)
    (hr : GeneratorSyntax.Effective ltr rectangle) :
    GeneratorSyntax.Effective ltr (fun j => rectangleRouter (low j) (high j) (rectangle j)) :=
  positionCmd_effective (PositionProgram.routeCmd_effective hl hh hr)

theorem rectangleRouter_within (R : ℕ) :
    ∃ S, 0 < S ∧ ∀ a b c, Within R c → Within S (rectangleRouter a b c) := by
  obtain ⟨T,_,hn⟩ := PositionProgram.routeCmd_within R
  obtain ⟨S,hS,hw⟩ := positionCmd_within T
  exact ⟨S,hS,fun a b c hc => hw _ (hn a b c hc)⟩

/-- An unrestricted finite run on every native table and pair of component films
is enough to execute the same outer source on the original marked record lists. -/
theorem positionTotalAt_of_native {native : Cmd} {K : ℕ}
    (runs : ∃ t : NativeInput K → ℕ, EffectiveTask.Runs native t
      (fun q => .fork (send (Reflections.table q.val.positions))
        (PositionCloth.nativeRows (fun z : NativeInput K => z.val.k)
          (fun z i => z.val.row (flatAddress 2 z.val.k i)) q))
      (PositionCloth.nativeRows (fun q : NativeInput K => q.val.k)
        (fun q i => q.val.row (flatAddress 2 q.val.k (flatBitPullback q.val.positions i))))) :
    PositionTotalAt (positionCmd native) K := by
  obtain ⟨t,run⟩ := runs
  have nativeRun : NativeAt native t _ (fun q => flatBitPullback q.val.positions) :=
    EffectiveBoundedTask.Runs.of_time run
  exact ⟨_,_,positionCmd_runs nativeRun⟩

/-- All reserve guesses correctly permute the complete Walsh record stream. -/
theorem rectangleRouter_total {rect : Cmd} {ρ : ℝ} (rate : 0 ≤ ρ)
    (rectangle : Controlled.Effective.rectContract rect ρ) (a b : ℕ) :
    PositionTotalAt (rectangleRouter a b rect) 0 := by
  apply positionTotalAt_of_native
  let k (q : NativeInput 0) := q.val.k
  let u (q : NativeInput 0) := Series.natural (2*(componentBits (k q)+1))
  let p (q : NativeInput 0) := q.val.positions
  let f (q : NativeInput 0) (z : Block 2 (k q)) := Dusk.stock (q.val.row (flatAddress 2 (k q) z))
  exact PositionProgram.routeCmd_total rate rectangle a b k u
    (fun q => by simp only [u,Series.count_natural]; omega) p f

/-- Rectangular interchange gives the sharp router on every address width, including zero,
once the two literal reserve degrees exceed a bound independent of the data and the mask. -/
theorem rectangleRouter_runs {rect : Cmd} {ρ : ℝ} (rate : 0 ≤ ρ)
    (rectangle : Controlled.Effective.rectContract rect ρ) :
    ∃ D : ℕ, ∀ a b, D ≤ a → D ≤ b → PositionRunsAt (rectangleRouter a b rect) ρ 0 := by
  obtain ⟨D,run⟩ := PositionProgram.routeCmd_runs rate rectangle
  refine ⟨max D (⌈ρ⌉₊+2),fun a b ha hb => ?_⟩
  apply positionRunsAt_of_native rate
  let k (q : NativeInput 0) := q.val.k
  let u (q : NativeInput 0) := Series.natural (2*(componentBits (k q)+1))
  let p (q : NativeInput 0) := q.val.positions
  let f (q : NativeInput 0) (z : Block 2 (k q)) := Dusk.stock (q.val.row (flatAddress 2 (k q) z))
  have runs := run a b ((le_max_left ..).trans ha) ((le_max_left ..).trans hb) ((le_max_right ..).trans hb)
    k u (fun q => by simp only [u,Series.count_natural]; omega) p f
  simpa only [NativePositionAt,NativeAt,nativeVolume,PositionCloth.nativeRows,DigitPacking.recordCloth,
    PositionCmd.PositionRuns, u, p, f, k, Series.count_natural] using runs

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRectangleFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Jointly compiling the same supplied rectangle source at arbitrary position reserves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

noncomputable section

theorem guessedRouter_effective {rect : ℕ → Cmd} (e : GeneratorSyntax.Effective ltr rect) :
    GeneratorSyntax.Effective ltr (guessedRouter rect) :=
  rectangleRouter_effective (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
    (e.comp Computable.fst)

theorem guessedRouter_within {rect : ℕ → Cmd} (R : ℕ) (bound : ∀ j, Within R (rect j)) :
    ∃ S, 0 < S ∧ ∀ z, Within S (guessedRouter rect z) := by
  obtain ⟨S,hS,reg⟩ := rectangleRouter_within R
  exact ⟨S,hS,fun z => reg _ _ _ (bound z.1)⟩

theorem guessedRouter_total {rect : ℕ → Cmd}
    (h : ∀ j, Controlled.Effective.rectContract (rect j) (Generator.midExponent j)) (z : RouteGuess) :
    PositionTotalAt (guessedRouter rect z) 0 :=
  rectangleRouter_total (rect := rect z.1) (ρ := Generator.midExponent z.1)
    (by unfold Generator.midExponent; positivity) (h z.1) z.2.1 z.2.2

/-- At each midpoint exponent the sufficiently large reserve guesses have the sharp
clock on every table. The rectangle source is supplied by the caller so that this
position pass and the recursive kernel use the identical native implementation. -/
theorem guessedRouter_runs {rect : ℕ → Cmd}
    (h : ∀ j, Controlled.Effective.rectContract (rect j) (Generator.midExponent j)) (j : ℕ) :
    ∃ d, ∀ a b, d ≤ a → d ≤ b →
      PositionRunsAt (guessedRouter rect (j,a,b)) (Generator.midExponent j) 0 :=
  rectangleRouter_runs (rect := rect j) (ρ := Generator.midExponent j)
    (by unfold Generator.midExponent; positivity) (h j)

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedWalshRowProfile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual selected Walsh row on every fixed arithmetic candidate

Both the global position permutation and the flat routing opcodes receive
the same binary rectangle source. On every reserve tuple the operand guard
admits the entire computed signed kernel. Sufficiently large low and high
reserves at a fixed midpoint exponent give an operand-linear arena.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code Space FixedPoint DigitPacking FixedLayer Filter
open KernelPass KernelPass.ComputableSyntax PhysicalWalsh PhysicalWalsh.GatherProgram
open CommonRegisters GeneratorSyntax

theorem selectedWalshRowProfile (F : InterchangeROMFamily.NativeFamily) (degree : ℕ) (dir : Bool) :
    ∃ arena clock : Guess → ℕ → ℕ,
      EffectiveImplementsAt (fun p (i : LargeInput (inputCut degree p)) => i.val.width)
        (fun _ i => (accepted_width i.property).1) (fun _ _ => dir)
        (fun _ i => (accepted_walsh i.property).1) arena clock .walsh ∧
      (∀ p w,w ≤ arena p w ∧ arena p w ≤ clock p w) ∧
      ∀ j, ∀ᶠ a in atTop, ∀ᶠ b in atTop, ∀ᶠ d in atTop,
        (∀ᶠ w in atTop,arena (j,a,b,d) w = w) ∧ RowClock (Generator.midExponent j) (clock (j,a,b,d)) := by
  obtain ⟨degreeRect,H,emit,er,run⟩ := InterchangeROMBinary.Selected.ofNative F
  let rect (j : ℕ) := emit (2*j+2)
  have rectEff : Effective ltr rect :=
    er.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) Primrec.id) (.const 2)).to_comp
  have rectBound j : Within H (rect j) := (run _).1
  have rectReady j : Controlled.Effective.rectContract (rect j) (Generator.midExponent j) := by
    refine ⟨degreeRect,?_⟩
    exact (native_exponent (j,0,0,0)) ▸ (run (2*j+2)).2
  obtain ⟨flat,M,ef,wf,xcost⟩ := PhysicalWalshEffectiveRoutes.profilesFromRectangle_q684
    (fun p => rect (exponent p)) (rectEff.comp exponent_pr.to_comp) H
    (fun p => rectBound _) (fun p => rectReady _)
  let key (p : Guess) : RouteGuess := (exponent p,positionLow p,positionHigh p)
  have keyC : Computable key := exponent_pr.to_comp.pair (positionLow_pr.to_comp.pair positionHigh_pr.to_comp)
  let router p := guessedRouter rect (key p)
  have routeEff : Effective ltr router := (guessedRouter_effective rectEff).comp keyC
  obtain ⟨R,_,reg⟩ := guessedRouter_within H rectBound
  choose threshold route using guessedRouter_runs rectReady
  let good (p : Guess) := threshold (exponent p) ≤ positionLow p ∧ threshold (exponent p) ≤ positionHigh p
  have large (p : Guess) (i : LargeInput (inputCut degree p)) :
      walshTemplateCut 0 (signedTemplate p) ≤ addressBits i.val.width := by
    have h := (accepted_walsh i.property).2
    exact (max_le_max_right _ (Nat.zero_le (positionCutoff p))).trans h
  obtain ⟨arena,clock,task,bounds,fast⟩ := compiledWalshRowsFor exponent exponent_pr.to_comp
    computable_midpoint_templates.choose computable_midpoint_templates.choose_spec.1
    computable_midpoint_templates.choose_spec.2 flat ef M wf router routeEff R (fun p => reg (key p))
    (fun _ => 0) (fun p => guessedRouter_total rectReady (key p)) (fun p => (xcost p).1) good
    (fun p hp => ⟨0,route (exponent p) (positionLow p) (positionHigh p) hp.1 hp.2⟩)
    (fun p _ => (xcost p).2) (fun p (i : LargeInput (inputCut degree p)) => i.val.width)
    (fun _ i => (accepted_width i.property).1) (fun _ _ => dir) (fun _ i => (accepted_walsh i.property).1)
    (fun p i => (inputCut_ge_two degree p).trans i.property) large
  refine ⟨arena,clock,task,bounds,fun j => ?_⟩
  filter_upwards [eventually_ge_atTop (threshold j)] with a ha
  filter_upwards [eventually_ge_atTop (threshold j)] with b hb
  exact Filter.Eventually.of_forall (fun d => fast (j,a,b,d) ⟨ha,hb⟩)

end FixedCandidate.CandidateParameters

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedWalshProcedure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Walsh source files used by the guarded multiplication scheduler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open Filter FixedLayer SynchronizedPermutationBudget

/-- Both directions use the physical selected rows at the common integer-input
cutoff. The three reserve estimates are resources of the literal tuple. -/
theorem walshProcedure (F : InterchangeROMFamily.NativeFamily) (degree : ℕ) (dir : Bool) :
    Nonempty (Procedure degree (.walsh dir)) := by
  obtain ⟨arena,clock,run,_,bounds⟩ := selectedWalshRowProfile F degree dir
  refine ⟨⟨arena,clock,run,fun j => ?_⟩⟩
  filter_upwards [bounds j] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with d hd
  refine ⟨⟨1,?_⟩,hd.2⟩
  filter_upwards [hd.1] with w hw
  simp [hw]

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_UniformWorstCase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal worst-case formulation of the uniform multiplication theorem

For positive input lengths the worst-case time is attained by a pair of
binary strings. The excess exponent is one function tending to zero, with
leading coefficient one in the eventual time inequality. Both input strings
may begin with zero. The machine, its input and output conventions, and its
space coefficient are fixed before the length of the strings is chosen.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Filter
open scoped Topology

/-- An actual maximum over the deterministic halting lengths; `T` need
only be an upper bound. The maximum is computed before choosing an exponent. -/
private theorem attained {E : ℕ → Set ℕ} {T : ℕ → ℕ}
    (someTime : ∀ n, 0 < n → (E n).Nonempty)
    (bound : ∀ n, 0 < n → ∀ t ∈ E n, t ≤ T n) :
    ∃ W : ℕ → ℕ, (∀ n, W n ≤ T n) ∧ ∀ n, 0 < n → IsGreatest (E n) (W n) := by
  classical
  let L n := (Finset.range (T n+1)).filter (fun t => t ∈ E n)
  let W n := if h : (L n).Nonempty then (L n).max' h else 0
  have mem {t n : ℕ} (hn : 0 < n) : t ∈ L n ↔ t ∈ E n := by
    simp only [L,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun ht => ⟨Nat.lt_succ_of_le (bound n hn t ht),ht⟩⟩
  have top {n : ℕ} (hn : 0 < n) : IsGreatest (E n) (W n) := by
    obtain ⟨t,ht⟩ := someTime n hn
    have pos : (L n).Nonempty := ⟨t,(mem hn).2 ht⟩
    simp only [W,pos,↓reduceDIte]
    exact ⟨(mem hn).1 (Finset.max'_mem _ _),fun t ht => Finset.le_max' _ _ ((mem hn).2 ht)⟩
  refine ⟨W,?_,fun _ hn => top hn⟩
  intro n
  by_cases h : (L n).Nonempty
  · have m := Finset.max'_mem (L n) h
    simp only [L,Finset.mem_filter,Finset.mem_range] at m
    simp only [W,h,↓reduceDIte]
    exact Nat.le_of_lt_succ m.1
  · simp [W,h]

/-- Equivalence of the all-excess-exponents specification and the literal
worst-case theorem, including actual attainment for each positive width. -/
theorem uniformMultiplicationSpec_iff_worstCase : UniformMultiplicationSpec ↔ UniformWorstCaseSpec := by
  constructor
  · rintro ⟨A,Q,I,hA,hQ,hI,bit,sep,blank,inp,out,start,m,T,S,hinj,hs,hsep,ht,run⟩
    let E := haltingTimes m (initialConfig start inp bit sep blank)
    have inhabited (n : ℕ) (hn : 0 < n) : (E n).Nonempty := by
      let x := List.replicate n false
      have hx : x.length = n := List.length_replicate
      obtain ⟨t,c,_,r,h,_⟩ := run n hn x x hx hx
      exact ⟨t,x,x,hx,hx,c,r,h⟩
    have bound n (hn : 0 < n) : ∀ t ∈ E n, t ≤ T n := by
      rintro t ⟨x,y,hx,hy,c,r,hc⟩
      obtain ⟨t',c',_,r',hc',_,_,_,le,_⟩ := run n hn x y hx hy
      exact (halting_trace_unique r hc r' hc').1 ▸ le
    obtain ⟨W,le,top⟩ := attained inhabited bound
    obtain ⟨δ,lim,eq⟩ := (allEpsilonBounds_iff_vanishingExponentBound T).mp
      ((allEpsilonBounds_iff_forall_pos T).mpr ht)
    refine ⟨A,Q,I,hA,hQ,hI,bit,sep,blank,inp,out,start,m,W,S,hinj,hs,hsep,⟨δ,lim,?_⟩,top,?_⟩
    · filter_upwards [eq] with n h
      exact (Nat.cast_le.mpr (le n)).trans h
    · intro n hn x y hx hy
      obtain ⟨t,c,z,r,h,word,len,value,_,space⟩ := run n hn x y hx hy
      exact ⟨t,c,z,r,h,word,len,value,space⟩
  · rintro ⟨A,Q,I,hA,hQ,hI,bit,sep,blank,inp,out,start,m,W,S,hinj,hs,hsep,hδ,top,run⟩
    refine ⟨A,Q,I,hA,hQ,hI,bit,sep,blank,inp,out,start,m,W,S,hinj,hs,hsep,
      (allEpsilonBounds_iff_forall_pos W).mp ((allEpsilonBounds_iff_vanishingExponentBound W).mpr hδ),?_⟩
    intro n hn x y hx hy
    obtain ⟨t,c,z,r,h,word,len,value,space⟩ := run n hn x y hx hy
    exact ⟨t,c,z,r,h,word,len,value,(top n hn).2 ⟨x,y,hx,hy,c,r,h⟩,space⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform integer multiplication with near-square-root logarithmic overhead

A single deterministic finite-alphabet multitape machine multiplies two
unsigned binary strings in most-significant-first order. Its actual worst-case
step count is at most `n * (1 + log n) ^ (1/2 + δ n)` for one `δ` tending to
zero. The visited-space bound counts distinct tape/address pairs through halt.

The rectangular interchanger supplies the forward and backward CRT, Fourier
permutation, and Walsh procedures. The CRT search accepts odd pairwise
coprime axis lengths, including composite lengths. The generated programs
share a register bound. A fixed geometric scheduler runs them in fenced
arenas and copies the successful candidate's product to the output tape.
`uniformMultiplicationSpec_iff_worstCase` takes the maximum over actual
halting traces at each positive width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open FixedCandidate FixedCandidate.CandidateParameters

/-- All positive excess exponents hold for one physical rule, time function
and visited-space coefficient. The one-degree input guard suffices for the
unary-width CRT tickets in both directions. -/
theorem uniformMultiplication : UniformMultiplicationSpec := by
  obtain ⟨native⟩ := InterchangeROMFamily.exists_native_family_q684
  apply uniform_of_procedures_q684 1
  intro kind
  cases kind with
  | crt d => exact ⟨crtProcedure native 1 (by decide) d⟩
  | permutation d => exact permutationProcedure_q684 (selectedFiles native) 1 d
  | walsh d => exact walshProcedure native 1 d

/-- Theorem `thm:uniform-main` with its attained worst-case time and a single
vanishing excess exponent. The output occupies exactly twice the input width. -/
theorem uniformIntegerMultiplication_oai : UniformWorstCaseSpec :=
  uniformMultiplicationSpec_iff_worstCase.mp uniformMultiplication

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.uniformIntegerMultiplication_oai := @OAI.Computability.NearSquareRoot.uniformIntegerMultiplication_oai
