-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.primrec_optimum
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:17:30.946708+00:00
-- url     : https://prove2.me/submissions/a2fa35c2-58a1-47cf-bbe2-ace503c7133f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Monoid.ToMulBot
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_3d.hex_0e.Def_ABCEffective
import Definitions.hex_bf.hex_e6.Def_ABCRadical
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Theorems.hex_1b.hex_ce.Thm_OAI_NumberTheory_ABC_Effective_log_radical_bound

section
-- module Solutions.OAIQ842AE.ABC_Rational_ProbesGrouping
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping factors by exponent

For an integer entry we need a factorization whose exponents are
between 1 and E, with the sum of logs of the bases paid for roughly
by log rad(entry). We first prove the multiplicative lemma in a form
that can equally be applied e.g. to ideals.

See §4.2 of the manuscript.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open Finset

variable {E : ℕ}

open Real (log)

lemma radical_pos (n : ℕ) : 0 < radical n :=
  prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_OptimalMultiplier
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective

open Real
open OAI.NumberTheory.ABC.Rational.Probes (radical_pos)

variable {δ : ℝ} {t : RawTriple}

lemma Admissible.c_pos (ht : Admissible t) : 0 < t.2.2 :=
  ht.2.2.1 ▸ add_pos ht.1 ht.2.1

private lemma rad_pos (n : ℕ) : 0 < (radical n : ℝ) :=
  Nat.cast_pos.mpr (radical_pos _)

private lemma denom_pos (n : ℕ) (δ : ℝ) :
    0 < (radical n : ℝ) ^ (1 + δ) :=
  rpow_pos_of_pos (rad_pos _) _

lemma ratio_pos (δ : ℝ) (ht : Admissible t) : 0 < ratio δ t :=
  div_pos (Nat.cast_pos.mpr ht.c_pos) (denom_pos _ _)

private lemma ratio_le_iff {C : ℝ} :
    ratio δ t ≤ C ↔ (t.2.2 : ℝ) ≤ C * (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ) :=
  div_le_iff₀ (denom_pos _ _)

/-! ## A finite, attained optimum below the threshold -/

lemma mem_candidates {n : ℕ} :
    t ∈ candidates n ↔ Admissible t ∧ t.2.2 < n := by
  simp only [candidates, List.mem_filter, List.mem_flatMap, List.mem_range,
    List.mem_map, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hab := h.1.2.2.1
  exact ⟨t.1, by omega, t.2.1, by omega, by rw [hab]⟩

lemma mem_candidates_cutoff : t ∈ candidates (cutoff δ) ↔ t ∈ cut δ :=
  mem_candidates

lemma finite_cut (δ : ℝ) : (cut δ).Finite :=
  (candidates (cutoff δ)).finite_toSet.subset (fun _ => mem_candidates_cutoff.mpr)

private lemma two_lt_cutoff (δ : ℝ) : 2 < cutoff δ :=
  Nat.le_pow (show 0 < heightThreshold (eta δ) from pow_pos (by decide) _)

/-- The cutoff set contains (1, 1, 2). -/
lemma seed_mem (δ : ℝ) : (1, 1, 2) ∈ cut δ :=
  ⟨by decide, two_lt_cutoff δ⟩

/-- The supremum is attained. -/
theorem isGreatest_optimum (δ : ℝ) : IsGreatest (ratio δ '' cut δ) (optimum δ) := by
  have hne : (cut δ).Nonempty := ⟨_, seed_mem _⟩
  have hf := (finite_cut δ).image (ratio δ)
  exact ⟨(hne.image _).csSup_mem hf, fun _ => le_csSup hf.bddAbove⟩

lemma ratio_le_optimum (ht : t ∈ cut δ) : ratio δ t ≤ optimum δ :=
  (isGreatest_optimum δ).2 (Set.mem_image_of_mem _ ht)

lemma optimum_pos (δ : ℝ) : 0 < optimum δ :=
  (ratio_pos δ (seed_mem δ).1).trans_le (ratio_le_optimum (seed_mem δ))

lemma optimum_lt_cutoff (hδ : 0 < δ) : optimum δ < (cutoff δ : ℝ) := by
  obtain ⟨t, ht, e⟩ := (isGreatest_optimum δ).1
  calc
    optimum δ = ratio δ t := e.symm
    _ ≤ (t.2.2 : ℝ) := div_le_self (Nat.cast_nonneg _)
      (one_le_rpow (Nat.one_le_cast.mpr (radical_pos _)) (by positivity))
    _ < _ := Nat.cast_lt.mpr ht.2

/-! ## Strict comparison from the logarithmic bound -/

lemma ratio_seed (δ : ℝ) : ratio δ (1, 1, 2) = (2 : ℝ) ^ (-δ) := by
  simp only [ratio, one_mul, radical, Nat.prime_two.primeFactors,
    Finset.prod_singleton, id_eq, Nat.cast_ofNat]
  simpa using (rpow_sub (show (0 : ℝ) < 2 by norm_num) 1 (1 + δ)).symm

private lemma log_ratio (δ : ℝ) (ht : Admissible t) :
    log (ratio δ t) =
    log t.2.2 - (1 + δ) * log (radical (t.1 * t.2.1 * t.2.2)) := by
  rw [ratio, log_div (Nat.cast_pos.mpr ht.c_pos).ne' (denom_pos _ _).ne',
    log_rpow (rad_pos _)]

private lemma height_ge {c : ℕ} (h : cutoff δ ≤ c) :
    (heightThreshold (eta δ) : ℝ) ≤ log c := by
  have h3 : (1 : ℝ) ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
  have hN : 0 < (cutoff δ : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_lt_cutoff δ))
  refine le_trans ?_ (log_le_log hN (Nat.cast_le.mpr h))
  rw [cutoff, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h3

private lemma log_two_lt {η : ℝ} (hη : 0 < η) :
    log 2 < (heightThreshold η : ℝ) * η := by
  have hexp : ⌈64000 / η⌉₊ ≤ heightThreshold η := calc
    _ ≤ wittLength η := Nat.lt_two_pow_self.le
    _ ≤ (wittLength η) ^ 50 := Nat.le_pow (by decide)
    _ ≤ digitCount η := Nat.lt_two_pow_self.le
    _ ≤ (digitCount η) ^ 3 := Nat.le_pow (by decide)
    _ ≤ heightThreshold η := Nat.lt_two_pow_self.le
  calc
    log 2 < 64000 := (log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)
    _ ≤ _ := (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hexp))

private lemma discount (hδ : 0 < δ) (H : ℝ) :
    H - (1 + δ) * ((1 - eta δ) * H) = -δ * (H * eta δ) := by
  unfold eta
  field_simp
  ring

/-- Strict comparison for triples at or above the cutoff, as in the paper's deduction
of Theorem A from Theorem B. -/
theorem ratio_lt_seed_of_cutoff_le (hB : LogRadicalBound) (hδ : 0 < δ)
    (ht : Admissible t) (h : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) := by
  have hη : 0 < eta δ := div_pos hδ (by positivity)
  have half : eta δ < 1 / 2 := by
    rw [eta, div_lt_iff₀ (by positivity)]
    linarith only
  have hR := hB _ hη half _ _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (height_ge h)
  apply (log_lt_log_iff (ratio_pos _ ht) (ratio_pos _ (seed_mem δ).1)).mp
  rw [log_ratio _ ht, ratio_seed, log_rpow (by norm_num)]
  calc
    _ < log t.2.2 - (1 + δ) * ((1 - eta δ) * log t.2.2) :=
      sub_lt_sub_left (mul_lt_mul_of_pos_left hR (by positivity)) _
    _ = -δ * (log t.2.2 * eta δ) := discount hδ _
    _ < -δ * log 2 := mul_lt_mul_of_neg_left
      ((log_two_lt hη).trans_le (mul_le_mul_of_nonneg_right (height_ge h) hη.le))
      (neg_neg_of_pos hδ)

/-! ## The least multiplier and the bound -/

lemma ratio_lt_optimum (hB : LogRadicalBound) (hδ : 0 < δ)
    (ht : Admissible t) (h : cutoff δ ≤ t.2.2) :
    ratio δ t < optimum δ :=
  (ratio_lt_seed_of_cutoff_le hB hδ ht h).trans_le (ratio_le_optimum (seed_mem δ))

lemma ratio_le_optimum_of_admissible (hB : LogRadicalBound) (hδ : 0 < δ) (ht : Admissible t) :
    ratio δ t ≤ optimum δ := by
  rcases lt_or_ge t.2.2 (cutoff δ) with h | h
  · exact ratio_le_optimum ⟨ht, h⟩
  · exact (ratio_lt_optimum hB hδ ht h).le

/-- The finite optimum is the least multiplier. -/
theorem isLeast_optimum (hB : LogRadicalBound) (hδ : 0 < δ) :
    IsLeast (multipliers δ) (optimum δ) := by
  constructor
  · exact fun _ _ _ ht => ratio_le_iff.mp (ratio_le_optimum_of_admissible hB hδ ht)
  · intro C hC
    obtain ⟨⟨a, b, c⟩, ht, e⟩ := (isGreatest_optimum δ).1
    rw [← e]
    exact ratio_le_iff.mpr (hC a b c ht.1)

/-- The cutoff is itself a valid multiplier. -/
theorem cutoff_mem_multipliers (hB : LogRadicalBound) (hδ : 0 < δ) :
    (cutoff δ : ℝ) ∈ multipliers δ :=
  fun _ _ _ ht => ratio_le_iff.mp
    ((ratio_le_optimum_of_admissible hB hδ ht).trans (optimum_lt_cutoff hδ).le)

end OAI.NumberTheory.ABC.Effective
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_PrimitiveRecursion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive recursiveness of the finite search

With mathlib's product and list encodings, the threshold, maximizing list,
exact power and dyadic approximation are all primitive recursive.
We compute the radical by a bounded product over prime divisors.
-/

section

namespace OAI.NumberTheory.ABC.Effective

open Primrec

/-! ## Arithmetic -/

private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma primrec_dvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) :=
  (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq
    (fun _ => Nat.dvd_iff_mod_eq_zero.symm)

/-- Primitive recursiveness by bounded search for the greatest common divisor. -/
lemma primrec_gcd : Primrec₂ Nat.gcd := by
  have h : PrimrecRel fun (x : ℕ × ℕ) k => k ∣ x.1 ∧ k ∣ x.2 :=
    (primrec_dvd.comp snd (fst.comp fst)).and (primrec_dvd.comp snd (snd.comp fst))
  refine Primrec₂.mk ((nat_findGreatest (nat_add.comp fst snd) h).of_eq ?_)
  rintro ⟨a, b⟩
  change Nat.findGreatest (fun k => k ∣ a ∧ k ∣ b) (a + b) = _
  by_cases ha : a = 0
  · subst a
    rw [zero_add, Nat.gcd_zero_left]
    exact Nat.findGreatest_eq ⟨dvd_zero _, dvd_rfl⟩
  have ha' := Nat.pos_of_ne_zero ha
  rw [Nat.findGreatest_eq_iff]
  exact ⟨(Nat.gcd_le_left b ha').trans (Nat.le_add_right ..),
    fun _ => ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩,
    fun _ hlt _ hk => hlt.not_ge
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha') (Nat.dvd_gcd hk.1 hk.2))⟩

private lemma primrec_coprime : PrimrecRel Nat.Coprime :=
  Primrec.eq.comp (primrec_gcd.comp fst snd) (const 1)

lemma primrec_prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun (m n : ℕ) => m ∣ n → m = 1 :=
    ((primrec_dvd.comp fst snd).not.or (Primrec.eq.comp fst (const 1))).of_eq
      (fun _ => imp_iff_not_or.symm)
  exact ((nat_le.comp (const 2) Primrec.id).and (h.forall_lt.comp Primrec.id Primrec.id)).of_eq
    (fun _ => Nat.prime_def_lt.symm)

private lemma primrec_prod : Primrec (List.prod : List ℕ → ℕ) := by
  have h : Primrec₂ fun (_ : List ℕ) (x : ℕ × ℕ) => x.1 * x.2 :=
    nat_mul.comp (fst.comp snd) (snd.comp snd)
  exact (list_foldr Primrec.id (const 1) h).of_eq (fun _ => List.prod_eq_foldr.symm)

/-- Primitive recursive by bounded enumeration of candidate prime factors. -/
theorem primrec_radical : Primrec radical := by
  have h : PrimrecRel fun p n : ℕ => p.Prime ∧ p ∣ n ∧ n ≠ 0 :=
    (primrec_prime.comp fst).and
      ((primrec_dvd.comp fst snd).and (Primrec.eq.comp snd (const 0)).not)
  refine (primrec_prod.comp (h.listFilter.comp (list_range.comp succ) Primrec.id)).of_eq ?_
  intro n
  let l := (List.range (n + 1)).filter fun p => decide (p.Prime ∧ p ∣ n ∧ n ≠ 0)
  change l.prod = radical n
  have hn : l.Nodup := List.nodup_range.filter _
  have he : n.primeFactors = l.toFinset := by
    ext p
    simp only [List.mem_toFinset, l, List.mem_filter, List.mem_range, decide_eq_true_eq,
      ← Nat.mem_primeFactors]
    exact ⟨fun hp => ⟨Nat.lt_succ_iff.mpr (Nat.le_of_mem_primeFactors hp), hp⟩, And.right⟩
  rw [radical, he, List.prod_toFinset _ hn, List.map_id]

/-- Primitive recursive by a bounded search characterizing `Nat.nthRoot`. -/
lemma primrec_nthRoot : Primrec₂ Nat.nthRoot := by
  have h : PrimrecRel fun (x : ℕ × ℕ) k => k ^ x.1 ≤ x.2 :=
    nat_le.comp (primrec_pow.comp snd (fst.comp fst)) (snd.comp fst)
  refine Primrec₂.mk ((Primrec.ite (Primrec.eq.comp fst (const 0))
    (const 1) (nat_findGreatest snd h)).of_eq ?_)
  rintro ⟨n, a⟩
  change (if n = 0 then 1 else Nat.findGreatest (fun k => k ^ n ≤ a) a) = Nat.nthRoot n a
  split
  · rename_i hn
    rw [hn, Nat.nthRoot_zero_left]
  · rename_i hn
    have hpow : Nat.nthRoot n a ^ n ≤ a := (Nat.le_nthRoot_iff hn).mp le_rfl
    exact Nat.findGreatest_eq_iff.mpr
      ⟨(Nat.le_pow (Nat.pos_of_ne_zero hn)).trans hpow, fun _ => hpow,
        fun _ hlt _ hk => hlt.not_ge ((Nat.le_nthRoot_iff hn).mpr hk)⟩

/-! ## Candidate list -/

theorem primrec_threshold : Primrec₂ threshold := by
  have hnum : Primrec fun x : ℕ × ℕ => 64000 * (x.2 + 2 * x.1) :=
    nat_mul.comp (const 64000) (nat_add.comp snd (nat_mul.comp (const 2) fst))
  have h : Primrec fun x : ℕ × ℕ => (64000 * (x.2 + 2 * x.1) + x.1 - 1) / x.1 :=
    nat_div.comp (nat_sub.comp (nat_add.comp hnum fst) (const 1)) fst
  have hs := primrec_pow.comp (const 2) h
  have hk := primrec_pow.comp (const 2) (primrec_pow.comp hs (const 50))
  have hh := primrec_pow.comp (const 2) (primrec_pow.comp hk (const 3))
  exact primrec_pow.comp (const 3) hh

lemma primrec_admissible : PrimrecPred Admissible := by
  refine (nat_lt.comp (const 0) fst).and ?_
  refine (nat_lt.comp (const 0) (fst.comp snd)).and ?_
  exact (Primrec.eq.comp (nat_add.comp fst (fst.comp snd)) (snd.comp snd)).and
    (primrec_coprime.comp fst (fst.comp snd))

lemma primrec_candidates : Primrec candidates := by
  have hcheck : PrimrecRel fun t n => Admissible t ∧ t.2.2 < n :=
    (primrec_admissible.comp fst).and (nat_lt.comp (snd.comp (snd.comp fst)) snd)
  have hmk : Primrec₂ fun x : ℕ × ℕ => fun b => (x.2, b, x.2 + b) :=
    (snd.comp fst).pair (snd.pair (nat_add.comp (snd.comp fst) snd))
  have hmap : Primrec₂ fun n a => (List.range n).map fun b => (a, b, a + b) :=
    list_map (list_range.comp fst) hmk
  exact hcheck.listFilter.comp (list_flatMap list_range hmap) Primrec.id

/-! ## Pairwise comparison and search -/

section

variable {α : Type} [Primcodable α]

lemma primrec_powerCode {p q : α → ℕ} {t : α → RawTriple}
    (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) :
    Primrec fun x => powerCode (p x) (q x) (t x) := by
  have hc := snd.comp (snd.comp ht)
  have hab := nat_mul.comp (fst.comp ht) (fst.comp (snd.comp ht))
  have hr := primrec_radical.comp (nat_mul.comp hab hc)
  exact (primrec_pow.comp hc hq).pair (primrec_pow.comp hr (nat_add.comp hp hq))

lemma primrec_compareLE {p q : α → ℕ} {t u : α → RawTriple}
    (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) (hu : Primrec u) :
    Primrec fun i => compareLE (p i) (q i) (t i) (u i) := by
  have hx := primrec_powerCode hp hq ht
  have hy := primrec_powerCode hp hq hu
  exact (nat_le.comp (nat_mul.comp (fst.comp hx) (snd.comp hy))
    (nat_mul.comp (fst.comp hy) (snd.comp hx))).decide

/-- Filter a list to elements satisfying an all-pairs condition. -/
private lemma primrec_filter_all {β : Type} [Primcodable β] {cs : α → List β}
    {test : α → β → β → Bool} (hc : Primrec cs)
    (ht : Primrec fun z : β × (β × α) => test z.2.2 z.1 z.2.1) :
    Primrec fun x => (cs x).filter (fun t => (cs x).all (fun u => test x u t)) := by
  have h₁ : PrimrecRel fun u (y : β × α) => test y.2 u y.1 = true :=
    Primrec.eq.comp ht (const true)
  have h₂ : PrimrecRel fun t x => (cs x).all (fun u => test x u t) = true :=
    (h₁.forall_mem_list.comp (hc.comp snd) Primrec.id).of_eq
      (fun _ => List.all_eq_true.symm)
  simpa only [id_eq, Bool.decide_eq_true] using h₂.listFilter.comp hc Primrec.id

end

/-- Computability of the list of all winners. -/
theorem primrec_winners : Primrec₂ winners := by
  refine primrec_filter_all (test := fun x : ℕ × ℕ => compareLE x.1 x.2)
    (primrec_candidates.comp (primrec_threshold.comp fst snd)) ?_
  exact primrec_compareLE (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)) fst (fst.comp snd)

/-! ## Optimal value and decoder -/

theorem primrec_maximumPower : Primrec₂ maximumPower := by
  have hh : Primrec fun l : List RawTriple => l.headD (1, 1, 2) := by
    simp only [List.headD_eq_head?_getD]
    exact option_getD.comp list_head? (const _)
  exact primrec_powerCode fst snd (hh.comp (primrec_winners.comp fst snd))

theorem primrec_dyadic :
    Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2) := by
  have hu : Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => (2 ^ x.2.2) ^ x.1) :=
    primrec_pow.comp (primrec_pow.comp (const 2) (snd.comp snd)) fst
  exact primrec_nthRoot.comp fst (nat_div.comp
    (nat_mul.comp (fst.comp (fst.comp snd)) hu) (snd.comp (fst.comp snd)))

end OAI.NumberTheory.ABC.Effective
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finding the optimal multiplier and all maximizing triples

Ceiling division gives the Witt length exactly. Raising the ratios to
the denominator of the exponent allows integer comparisons that preserve
ties. The strict inequality beyond the cutoff ensures that the search
finds all maximizers.
-/

section

namespace OAI.NumberTheory.ABC.Effective

variable {p q : ℕ} {t : RawTriple}

/-! ## Inputs and threshold -/

theorem rat_pos_num_den (δ : ℚ) (hδ : 0 < δ) :
    0 < δ.num.natAbs ∧ 0 < δ.den ∧ (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den := by
  have h := Rat.num_pos.mpr hδ
  refine ⟨Int.natAbs_pos.mpr h.ne', δ.den_pos, ?_⟩
  rw [Rat.cast_def, ← Int.cast_natCast δ.num.natAbs, Int.natAbs_of_nonneg h.le]

private lemma ceil_div_eq (n : ℕ) (hp : 0 < p) :
    ⌈(n : ℝ) / p⌉₊ = (n + p - 1) / p := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀' (by positivity), ← Nat.cast_mul, Nat.cast_le,
    ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hp]

/-- Threshold computed exactly. Indeed, for δ = p/q, we have
64000/η = 64000 (q + 2p)/p. -/
theorem threshold_eq (hp : 0 < p) (hq : 0 < q) :
    threshold p q = cutoff ((p : ℝ) / q) := by
  have h : 64000 / eta ((p : ℝ) / q) = ((64000 * (q + 2 * p) : ℕ) : ℝ) / p := by
    unfold eta
    push_cast
    field_simp
  simp only [cutoff, heightThreshold, digitCount, wittLength, h, ceil_div_eq _ hp, threshold]

/-! ## Exact comparison -/

private lemma den_pos (p q : ℕ) (t : RawTriple) : 0 < (powerCode p q t).2 :=
  pow_pos (ABC.Rational.Probes.radical_pos _) _

lemma pow_ratio (p : ℕ) (hq : 0 < q) (t : RawTriple) :
    ratio ((p : ℝ) / q) t ^ q =
      ((powerCode p q t).1 : ℝ) / (powerCode p q t).2 := by
  have h : (1 + (p : ℝ) / q) * q = ((p + q : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    field_simp
    ring
  simp only [ratio, powerCode, div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    h, Real.rpow_natCast, Nat.cast_pow]

private lemma ratio_nonneg (δ : ℝ) (t : RawTriple) : 0 ≤ ratio δ t :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Exact comparison using q-th powers (in particular, ties are detectable). -/
theorem compareLE_iff (p : ℕ) (hq : 0 < q) (t u : RawTriple) :
    compareLE p q t u = true ↔ ratio ((p : ℝ) / q) t ≤ ratio ((p : ℝ) / q) u := by
  have hden (v : RawTriple) : 0 < ((powerCode p q v).2 : ℝ) :=
    Nat.cast_pos.mpr (den_pos p q v)
  rw [← pow_le_pow_iff_left₀ (ratio_nonneg _ _) (ratio_nonneg _ _) hq.ne',
    pow_ratio _ hq, pow_ratio _ hq, div_le_div_iff₀ (hden _) (hden _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact decide_eq_true_iff

/-! ## All maximizers -/

private lemma mem_winners_cut (hp : 0 < p) (hq : 0 < q) :
    t ∈ winners p q ↔
      t ∈ cut ((p : ℝ) / q) ∧ ratio ((p : ℝ) / q) t = optimum ((p : ℝ) / q) := by
  simp only [winners, threshold_eq hp hq, List.mem_filter, List.all_eq_true,
    mem_candidates_cutoff, compareLE_iff _ hq]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, e⟩ := (isGreatest_optimum ((p : ℝ) / q)).1
    refine ⟨ht, (ratio_le_optimum ht).antisymm ?_⟩
    rw [← e]
    exact h u hu
  · rintro ⟨ht, e⟩
    exact ⟨ht, fun _ hu => (ratio_le_optimum hu).trans_eq e.symm⟩

lemma winners_ne_nil (hp : 0 < p) (hq : 0 < q) : winners p q ≠ [] := by
  obtain ⟨t, ht, e⟩ := (isGreatest_optimum ((p : ℝ) / q)).1
  exact List.ne_nil_of_mem ((mem_winners_cut hp hq).mpr ⟨ht, e⟩)

/-- The logarithmic bound ensures that the search captures every triple attaining the optimum. -/
theorem mem_winners_global (hB : LogRadicalBound) (hp : 0 < p) (hq : 0 < q) :
    t ∈ winners p q ↔
      Admissible t ∧ ratio ((p : ℝ) / q) t = optimum ((p : ℝ) / q) := by
  rw [mem_winners_cut hp hq]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨ht, e⟩
    refine ⟨⟨ht, lt_of_not_ge ?_⟩, e⟩
    exact fun h => (ratio_lt_optimum hB (by positivity) ht h).ne e

/-! ## Decoding -/

/-- Dyadic decoding by an integer nth root of a floor. -/
theorem dyadic_eq (hq : 0 < q) (v : ℕ × ℕ) (hv : 0 < v.2)
    {x : ℝ} (hx : 0 ≤ x) (e : x ^ q = (v.1 : ℝ) / v.2) (n : ℕ) :
    dyadic q v n = ⌊x * 2 ^ n⌋₊ := by
  refine eq_of_forall_le_iff fun k => ?_
  have h : 0 ≤ x * 2 ^ n := by positivity
  rw [dyadic, Nat.le_nthRoot_iff hq.ne', Nat.le_div_iff_mul_le hv, Nat.le_floor_iff h,
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h hq.ne', mul_pow, e,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_cast

/-- `maximumPower` exactly represents the optimum. -/
theorem maximumPower_spec (hp : 0 < p) (hq : 0 < q) :
    let δ := (p : ℝ) / q
    let v := maximumPower p q
    0 < v.2 ∧
    optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
    optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
    ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊ := by
  intro δ v
  let t := (winners p q).headD (1, 1, 2)
  have ht : t ∈ winners p q := by
    dsimp only [t]
    rw [List.headD_eq_head?_getD, List.head?_eq_some_head (winners_ne_nil hp hq)]
    exact List.head_mem _
  have hv : 0 < v.2 := den_pos p q t
  have e : optimum δ ^ q = (v.1 : ℝ) / v.2 := by
    rw [← ((mem_winners_cut hp hq).mp ht).2]
    exact pow_ratio p hq t
  refine ⟨hv, e, ?_, dyadic_eq hq v hv (optimum_pos _).le e⟩
  rw [← e, Real.pow_rpow_inv_natCast (optimum_pos _).le hq.ne']

end OAI.NumberTheory.ABC.Effective
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_EffectiveBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective abc from the logarithmic radical bound
-/

namespace OAI.NumberTheory.ABC.Effective

/-- The large-height inequality implies Theorem A, including the optimal multiplier. -/
theorem effective_abc_of_log_radical_bound (hB : LogRadicalBound) : EffectiveBound where
  bound _ hδ a b c ha hb hadd hcop :=
    cutoff_mem_multipliers hB hδ a b c ⟨ha, hb, hadd, hcop⟩
  strict _ hδ _ _ _ ht := ratio_lt_seed_of_cutoff_le hB hδ ht
  optimal δ hδ :=
    ⟨finite_cut δ, optimum_pos δ, isLeast_optimum hB hδ, isGreatest_optimum δ⟩
  inputs := rat_pos_num_den
  threshold_eq _ _ := threshold_eq
  comparison p _ _ hq t u _ _ := compareLE_iff p hq t u
  enumeration _ _ hp hq := ⟨winners_ne_nil hp hq, fun _ => mem_winners_global hB hp hq⟩
  value _ _ := maximumPower_spec
  effective :=
    ⟨primrec_threshold, primrec_winners, primrec_maximumPower, primrec_dyadic⟩

end OAI.NumberTheory.ABC.Effective
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective abc

Theorem A of OpenAI, *Effective abc and exceptional hypersurfaces for
higher sums*. Nonvanishing on the line and the one-target obstruction
give a strict radical bound at each sufficiently large height. This
provides a stopping point for the search for the best multiplier.
-/

namespace OAI.NumberTheory.ABC.Effective

/-- Theorem A with its explicit inequality and optimal multiplier. For rational
exponent increments the optimum and all triples attaining it are computable. -/
theorem effective_abc : EffectiveBound :=
  effective_abc_of_log_radical_bound log_radical_bound

/-- For increment `p/q`, primitive recursive functions compute the rational
`q`-th power of the optimum and its dyadic approximations at every precision. -/
theorem primrec_optimum_oai :
    ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
        optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
        ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊ := by
  obtain ⟨_, _, hpower, hdyadic⟩ := effective_abc.effective
  refine ⟨maximumPower, fun x n => dyadic x.2 (maximumPower x.1 x.2) n,
    hpower, ?_, effective_abc.value⟩
  exact hdyadic.comp ((Primrec.snd.comp Primrec.fst).pair
    ((Primrec.comp hpower Primrec.fst).pair Primrec.snd))

end OAI.NumberTheory.ABC.Effective
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.primrec_optimum_oai := @OAI.NumberTheory.ABC.Effective.primrec_optimum_oai
