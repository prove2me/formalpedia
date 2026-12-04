-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:42:46.386514+00:00
-- url     : https://prove2.me/submissions/c5d7bdfa-40ed-4ffc-aba1-5295082c60f0

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_81.hex_88.Def_OAIQ684E012
import Definitions.hex_d0.hex_1a.Def_OAIQ684E013
import Definitions.hex_43.hex_b9.Def_OAIQ684E014
import Theorems.hex_27.hex_8c.Thm_OAI_Computability_MultitapeWeakETH_DyadicBudget_enumeration_bits
import Theorems.hex_eb.hex_2e.Thm_OAI_Computability_MultitapeWeakETH_FactorizedCompression_selected_degree
import Theorems.hex_ab.hex_c3.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_factorEval_poly
import Theorems.hex_76.hex_99.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_guarded_visitor

section
-- module Solutions.OAIQ684.SubexponentialSAT_SAT
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Concrete finite CNF syntax and semantics for the candidate SAT argument. -/

namespace SubexponentialSAT.SAT

universe u

variable {V : Type u}

variable [DecidableEq V]

section Decidable

section Finite

variable [Fintype V]

theorem count_eq_card_subtype (F : CNF V) :
    count F = Fintype.card {a : Assignment V // F.eval a = true} := by
  symm
  exact Fintype.card_of_subtype (satisfyingAssignments F)
    (fun a => mem_satisfyingAssignments a F)

end Finite
end Decidable
end SubexponentialSAT.SAT

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaRanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Naming finite formula objects by a scan of their syntax keys -/

namespace OAI.Computability.MultitapeWeakETH.FormulaRanks

open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] (key : α ↪ List ℕ)

omit [Fintype α] in
/-- Recover an indexing list with exactly the supplied syntax order. -/
theorem typed_list (xs : List (List ℕ)) (unique : xs.Nodup)
    (mem : ∀ x, x ∈ xs ↔ ∃ b, key b = x) :
    ∃ es : List α, es.Nodup ∧ (∀ e, e ∈ es) ∧ es.map key = xs := by
  let get (x : {x // x ∈ xs}) := ((mem x.val).mp x.property).choose
  have inv (x : {x // x ∈ xs}) : key (get x) = x.val := ((mem x.val).mp x.property).choose_spec
  let es := xs.attach.map get
  have code : es.map key = xs := by
    simp [es,List.map_map,Function.comp_def,inv]
  refine ⟨es,List.Nodup.of_map key (code ▸ unique),fun e => ?_,code⟩
  have h : key e ∈ es.map key := code ▸ (mem _).mpr ⟨e,rfl⟩
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
  rwa [← key.injective eq]

/-- A scan can use the concrete syntax list directly, in any order. -/
theorem ordinal_keys (xs : List (List ℕ)) (unique : xs.Nodup)
    (mem : ∀ x, x ∈ xs ↔ ∃ b, key b = x) (a : α) :
    (ordinal key a).val = (xs.filter fun x => decide (x < key a)).length := by
  change (earlier key a).card = _
  rw [← List.toFinset_card_of_nodup (unique.filter _),
    ← Finset.card_image_of_injective (earlier key a) key.injective]
  congr 1
  ext x
  simp [earlier,mem]
  grind

end
end OAI.Computability.MultitapeWeakETH.FormulaRanks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CNFNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A closed bit network for the width-three counting problem

Each variable has a cyclic equality wire through its occurrences and one
additional site. The added site retains both assignments of an unused
variable. One literal wire leads from each occurrence to its clause.
-/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT VPVNP VPVNP.WireTensor Finset
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} (F : SAT.CNF (Fin n))

private theorem cycle_constant {k : ℕ} (f : Fin (k+1) → Bool)
    (step : ∀ i, f i = f (finRotate _ i)) (i : Fin (k+1)) : f i = f 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have h := step j.castSucc
    rw [show finRotate _ j.castSucc = j.succ from finRotate_of_lt j.isLt] at h
    exact h.symm.trans ih

private theorem ring_constant (bits : Slot F → Bool) (step : ∀ s, bits s = bits (next F s)) (s : Slot F) :
    bits s = bits ⟨s.1,none⟩ := by
  obtain ⟨v,t⟩ := s
  let e := slotIndex F v
  let f (i : Fin (Fintype.card (Fiber F v)+1)) := bits ⟨v,e.symm i⟩
  have edges (i) : f i = f (finRotate _ i) := by
    simpa [f,e,next] using step ⟨v,e.symm i⟩
  have eq := (cycle_constant f edges (e t)).trans (cycle_constant f edges (e none)).symm
  simpa [f] using eq

theorem legal_iff (w : Wire F → Bool) :
    legal F w ↔ ∃ a : SAT.Assignment (Fin n), w = encode F a ∧ F.eval a = true := by
  constructor
  · intro ok
    let a (v : Fin n) := w (.inl ⟨v,none⟩)
    have step (s : Slot F) : w (.inl s) = w (.inl (next F s)) := (ok (.inl (next F s))).1 s rfl
    have same (s : Slot F) := ring_constant F _ step s
    have literal (p : Occ F) : w (.inr p) = a (varOf F p) :=
      ((ok (.inl (atOcc F p))).2 p rfl).trans (same (atOcc F p))
    refine ⟨a,funext (fun e => ?_),?_⟩
    · cases e with
      | inl s => exact same s
      | inr p => exact literal p
    · apply (SAT.CNF.eval_eq_true ..).mpr
      intro c hc
      obtain ⟨l,h⟩ := ok (.inr ⟨c,hc⟩)
      exact (SAT.Clause.eval_eq_true ..).mpr ⟨l.val,l.property,
        (SAT.Literal.eval_eq_true ..).mpr ((literal ⟨⟨c,hc⟩,l⟩).symm.trans h)⟩
  · rintro ⟨a,rfl,h⟩ v
    cases v with
    | inl s =>
      constructor
      · rintro t rfl
        rfl
      · rintro p rfl
        rfl
    | inr c =>
      obtain ⟨l,hl,hit⟩ := (SAT.Clause.eval_eq_true ..).mp ((SAT.CNF.eval_eq_true ..).mp h c.val c.property)
      exact ⟨⟨l,hl⟩,(SAT.Literal.eval_eq_true ..).mp hit⟩

theorem contract_count (R : Type) [CommSemiring R] :
    NetworkKernel.contract (network F) (tables F R) = (SAT.count F:R) := by
  have one (w : Wire F → Bool) :
      (∏ v, tables F R v (edgeAssignment (src F) (dst F) w v)) = if legal F w then 1 else 0 := by
    simp only [tables,Fintype.prod_boole,legal]
    split <;> rename_i h
    · exact (ite_eq_left h).symm
    · exact (ite_eq_right h).symm
  apply (NetworkKernel.contract_edgeSum (network F) (tables F R)).trans
  change (∑ w : Wire F → Bool, ∏ v, tables F R v (edgeAssignment (src F) (dst F) w v)) = _
  simp_rw [one]
  rw [sum_boole,SAT.count_eq_card_subtype]
  apply congrArg (Nat.cast : ℕ → R)
  let ok := univ.filter (legal F)
  let eqv : {a : SAT.Assignment (Fin n) // F.eval a = true} ≃ ↥ok :=
    { toFun a := ⟨encode F a.val,mem_filter.mpr ⟨mem_univ _,(legal_iff F _).mpr ⟨_,rfl,a.property⟩⟩⟩
      invFun w := ⟨fun v => w.val (.inl ⟨v,none⟩),by
        obtain ⟨a,eq,ha⟩ := (legal_iff F _).mp (mem_filter.mp w.property).2
        simpa only [eq,encode] using ha⟩
      left_inv _ := rfl
      right_inv w := by
        obtain ⟨a,eq,ha⟩ := (legal_iff F _).mp (mem_filter.mp w.property).2
        apply Subtype.ext
        simp only [eq,encode] }
  simpa only [ok,Fintype.card_coe] using (Fintype.card_congr eqv).symm

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CNFVolume
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degree and sparse volume of the formula network -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT Finset
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} (F : SAT.CNF (Fin n))

theorem volume : Fintype.card (Site F)+Fintype.card (Wire F) =
    2*n + 3*Fintype.card (Occ F) + F.card := by
  have sum : (∑ v, Fintype.card (Fiber F v)) = Fintype.card (Occ F) := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv (varOf F))
  simp only [Site,Wire,Slot,Fintype.card_sum,Fintype.card_sigma,Fintype.card_option,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.card_coe] at *
  norm_cast at *
  omega

private theorem empty_or_occ : F.card ≤ 1+Fintype.card (Occ F) := by
  let choose (c : ↥F) : Option (Occ F) := if h : c.val.Nonempty then some ⟨c,h.choose,h.choose_spec⟩ else none
  have inj : Function.Injective choose := by
    intro a b eq
    by_cases ha : a.val.Nonempty <;> by_cases hb : b.val.Nonempty
    · simpa [choose,ha,hb] using congrArg (Option.map Sigma.fst) eq
    · simp [choose,ha,hb] at eq
    · simp [choose,ha,hb] at eq
    · exact Subtype.ext ((not_nonempty_iff_eq_empty.mp ha).trans (not_nonempty_iff_eq_empty.mp hb).symm)
  simpa only [Fintype.card_coe,Fintype.card_option,add_comm 1] using Fintype.card_le_of_injective _ inj

private theorem literal_ext (a b : SAT.Literal (Fin n)) (h : a.variable = b.variable)
    (sign : a.positive = b.positive) : a = b := by
  cases a; cases b; congr

private theorem fiber_bound (v : Fin n) : Fintype.card (Fiber F v) ≤ 2*SAT.occurrences v F := by
  let clauses := F.filter fun c => ∃ l ∈ c, l.variable = v
  let key (i : Fiber F v) : Bool × ↥clauses :=
    (i.val.2.val.positive,⟨i.val.1.val,mem_filter.mpr ⟨i.val.1.property,i.val.2.val,i.val.2.property,i.property⟩⟩)
  have inj : Function.Injective key := by
    rintro ⟨⟨c,l⟩,hv⟩ ⟨⟨c',l'⟩,hv'⟩ eq
    have sameC := congrArg (fun k => k.2.val) eq
    change c.val = c'.val at sameC
    have eqc : c = c' := Subtype.ext sameC
    subst c'
    have sign := congrArg Prod.fst eq
    apply Subtype.ext
    apply congrArg (Sigma.mk c)
    apply Subtype.ext
    exact literal_ext _ _ (hv.trans hv'.symm) sign
  simpa [SAT.occurrences,clauses] using Fintype.card_le_of_injective _ inj

theorem sparse_volume {B : ℕ} (rare : SAT.OccurrenceAtMost B F) :
    Fintype.card (Site F)+Fintype.card (Wire F) ≤ 2*n + 8*(n*B) + 1 := by
  have bound := sum_le_sum (s:=univ) (fun v _ => (fiber_bound F v).trans (Nat.mul_le_mul_left 2 (rare v)))
  have sum := Fintype.card_congr (Equiv.sigmaFiberEquiv (varOf F))
  change Fintype.card ((v : Fin n) × Fiber F v) = Fintype.card (Occ F) at sum
  rw [Fintype.card_sigma] at sum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  rw [sum] at bound
  norm_cast at bound
  rw [show n*(2*B) = 2*(n*B) by ring] at bound
  rw [volume]
  have := empty_or_occ F
  omega

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Beneš routing for controlled local address permutations

The network uses a fixed sequence of target positions for each block width. At a switch
only the target changes, by XOR with a function of the remaining bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open Finset

/-- Input and output switches can separate the edges of a permutation into two lanes.
The Hall condition counts both edges at each port, so parallel edges cause no exception. -/
theorem exists_lane_controls {A : Type*} [Fintype A] (p : Equiv.Perm (Bool × A)) :
    ∃ l r : A → Bool, ∀ x : Bool × A, (x.1 ^^ l x.2) = ((p x).1 ^^ r (p x).2) := by
  classical
  let neigh (a : A) := (univ : Finset Bool).image fun b => (p (b,a)).2
  have hh (s : Finset A) : s.card ≤ (s.biUnion neigh).card := by
    have : (univ ×ˢ s : Finset (Bool × A)).card ≤ (univ ×ˢ (s.biUnion neigh) : Finset (Bool × A)).card :=
      card_le_card_of_injOn p (by
        rintro ⟨b,a⟩ hx
        apply mem_product.mpr
        exact ⟨mem_univ _, mem_biUnion.mpr ⟨a, (mem_product.mp hx).2, mem_image.mpr ⟨b, mem_univ _, rfl⟩⟩⟩)
        p.injective.injOn
    simpa using this
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' neigh).mp hh
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have pick (a : A) : ∃ b : Bool, (p (b,a)).2 = g a := by
    obtain ⟨b,_,hb⟩ := mem_image.mp (hm a)
    exact ⟨b,hb⟩
  choose l hl using pick
  let r (y : A) := (p (l (g.symm y),g.symm y)).1
  have matchPair (a : A) : p (l a,a) = (r (g a), g a) := by
    apply Prod.ext (by simp [r]) (hl a)
  refine ⟨l, r, ?_⟩
  rintro ⟨b,a⟩
  have test : b = l a ↔ (p (b,a)).1 = r (p (b,a)).2 := by
    constructor
    · rintro rfl
      rw [matchPair]
    · intro hb
      let y := (p (b,a)).2
      have he : p (b,a) = p (l (g.symm y),g.symm y) := by
        rw [matchPair, g.apply_symm_apply]
        exact Prod.ext hb rfl
      have h₁ : b = l (g.symm y) := congrArg Prod.fst (p.injective he)
      have h₂ : a = g.symm y := congrArg Prod.snd (p.injective he)
      rwa [← h₂] at h₁
  generalize h₁ : l a = c at *
  generalize h₂ : (p (b,a)).1 = z at *
  generalize h₃ : r (p (b,a)).2 = w at *
  cases b <;> cases c <;> cases z <;> cases w <;> simp_all

section Compile
variable {V : Type*} [DecidableEq V]

private theorem lookup_rows {A B : Type*} (T : List (V × A)) (f : A → B) (v : V) :
    ((T.map fun p => (p.1,f p.2)).lookup v) = (T.lookup v).map f := by
  induction T with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    by_cases h : v = a
    · subst v; simp
    · have hb : (v == a) = false := by simpa using h
      simp [List.lookup_cons, hb, ih]

private theorem label_join {t : Labels V} (full : ∀ v : V, v ∈ t.map Prod.fst)
    (e : Equation V) (v : V) :
    label (joinLabels e t) v = amend (label t e.left) (label t e.right) e.parity (label t v) := by
  simp only [label, joinLabels, lookup_rows]
  cases h : t.lookup v with
  | none => obtain ⟨row, hrow, hv⟩ := List.mem_map.mp (full v)
            have hn := List.lookup_eq_none_iff.mp h row hrow
            simp [hv] at hn
  | some _ => rfl

private theorem complete_join (e : Equation V) (t : Labels V) :
    (joinLabels e t).map Prod.fst = t.map Prod.fst := by simp [joinLabels, List.map_map]

/-- Joined ports have the same component name. -/
private theorem joined {t : Labels V} (ht : ∀ v : V, v ∈ t.map Prod.fst) (e : Equation V) :
    (label (joinLabels e t) e.left).1 = (label (joinLabels e t) e.right).1 := by
  simp only [label_join ht, amend, ite_true, if_true]
  split <;> rfl

private theorem keep_join {t : Labels V} (ht : ∀ v : V, v ∈ t.map Prod.fst)
    (e : Equation V) {u v : V} (h : (label t u).1 = (label t v).1) :
    (label (joinLabels e t) u).1 = (label (joinLabels e t) v).1 := by
  simp only [label_join ht, amend, h]
  split <;> simp_all

private theorem phase_shift_both (a b u v t : Bool) :
    (a ^^ u) = (b ^^ v) → (a ^^ t ^^ u) = (b ^^ t ^^ v) := by revert a b u v t; decide

private theorem phase_join (a b l r u v x y p : Bool) :
    (a ^^ u) = (r ^^ y) → (l ^^ x) = (b ^^ v) → (x ^^ y) = p →
    (a ^^ (l ^^ r ^^ p) ^^ u) = (b ^^ v) := by revert a b l r u v x y p; decide

private theorem phase_correct (a b u v p : Bool) :
    (a ^^ u) = (b ^^ v) → (u ^^ v) = p → (a ^^ b) = p := by revert a b u v p; decide

private theorem coherent_join {t : Labels V} (ht : ∀ v : V, v ∈ t.map Prod.fst)
    (w : V → Bool) (hc : Coherent t w) (e : Equation V) (he : e.Valid w) :
    Coherent (joinLabels e t) w := by
  intro u v
  simp only [label_join ht, amend]
  by_cases hu : (label t u).1 = (label t e.right).1 <;>
    by_cases hv : (label t v).1 = (label t e.right).1 <;>
    simp only [hu, hv, ite_true, if_true, ite_false, if_false] <;> intro hh
  · have h := hc u v (hu.trans hv.symm)
    exact phase_shift_both _ _ _ _ _ h
  · have h₁ := hc u e.right hu
    have h₂ := hc e.left v hh
    unfold Equation.Valid at he
    exact phase_join _ _ _ _ _ _ _ _ _ h₁ h₂ he
  · have h₁ := hc v e.right hv
    have h₂ := hc u e.left hh
    unfold Equation.Valid at he
    exact (phase_join _ _ _ _ _ _ _ _ _ h₁ h₂.symm he).symm
  · exact hc u v hh

private theorem compile_invariant (es : List (Equation V)) (w : V → Bool)
    (hw : ∀ e ∈ es, e.Valid w) (t : Labels V) (ht : ∀ v : V, v ∈ t.map Prod.fst)
    (hc : Coherent t w) :
    let t' := compileEquations es t
    Coherent t' w ∧ (∀ u v, Joined t u v → Joined t' u v) ∧
      ∀ e ∈ es, Joined t' e.left e.right := by
  induction es generalizing t with
  | nil => exact ⟨hc, fun _ _ h => h, by simp⟩
  | cons e es ih =>
    have hi := ih (fun f hf => hw _ (List.mem_cons_of_mem _ hf)) (joinLabels e t)
      (complete_join e t ▸ ht) (coherent_join ht w hc e (hw _ (by simp)))
    refine ⟨hi.1, fun u v h => hi.2.1 u v (keep_join ht e h), ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with h | h
    · subst f
      exact hi.2.1 _ _ (joined ht e)
    · exact hi.2.2 _ h

private theorem label_initial (ports : List V) (v : V) :
    label (initialLabels ports) v = (v,false) := by
  induction ports with
  | nil => rfl
  | cons w tl ih =>
    by_cases h : v = w
    · subst v; simp [initialLabels,label]
    · have hb : (v == w) = false := by simpa using h
      simpa only [initialLabels,List.map_cons,label,List.lookup_cons,hb] using ih

theorem compile_correct (ports : List V) (hports : ∀ v, v ∈ ports) (es : List (Equation V))
    (w : V → Bool) (hw : ∀ e ∈ es, e.Valid w) :
    ∀ e ∈ es, e.Valid (fun v => (label (compileEquations es (initialLabels ports)) v).2) := by
  have ht : ∀ v : V, v ∈ (initialLabels ports).map Prod.fst := by simpa [initialLabels] using hports
  have hc : Coherent (initialLabels ports) w := by
    intro u v h
    simpa only [label_initial] using congrArg (fun z => false ^^ w z) (show u = v by simpa only [label_initial] using h)
  have hi := compile_invariant es w hw (initialLabels ports) ht hc
  intro e he
  have hc' := hi.1 e.left e.right (hi.2.2 _ he)
  have he' := hw _ he
  unfold Equation.Valid at *
  exact phase_correct _ _ _ _ _ hc' he'

end Compile

private theorem lane_parity (a b c d : Bool) :
    ((b ^^ d) = (a ^^ c)) ↔ ((a ^^ b) = (c ^^ d)) := by revert a b c d; decide

theorem portTable_correct {A : Type*} [Fintype A] [DecidableEq A]
    (p : Equiv.Perm (Bool × A)) (ports : List (Bool × A)) (hports : ∀ v, v ∈ ports) :
    ∀ x : Bool × A, (x.1 ^^ (label (portTable p ports) (false,x.2)).2) =
      ((p x).1 ^^ (label (portTable p ports) (true,(p x).2)).2) := by
  obtain ⟨l,r,h⟩ := exists_lane_controls p
  let w (v : Bool × A) := if v.1 then r v.2 else l v.2
  have hw : ∀ e ∈ ports.map (portEquation p), e.Valid w := by
    intro _ he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact (lane_parity ..).mpr (h x)
  intro x
  exact (lane_parity ..).mp (compile_correct ports hports _ w hw _
    (List.mem_map.mpr ⟨x,hports x,rfl⟩))

section Tape

open IntegerMultiplication.Code
variable {V : Type} [Codec V] [DecidableEq V] (v₀ : V)
  (eqCost : Poly (fun t : V × V => decide (t.1 = t.2)))

section Rename
variable {A D : Type} [DecidableEq A] [DecidableEq D] (f : A → D) (hf : Function.Injective f)

include hf in
private theorem label_rename (t : Labels A) (v : A) :
    label (renameLabels f t) (f v) = (f (label t v).1,(label t v).2) := by
  induction t with
  | nil => rfl
  | cons row t ih =>
    rcases row with ⟨u,c,b⟩
    by_cases h : v = u
    · subst v; simp [renameLabels,label]
    · have hb : (v == u) = false := by simpa using h
      have hf' : (f v == f u) = false := by simpa [hf.eq_iff] using h
      simpa only [renameLabels, List.map_cons, label, List.lookup_cons, hb, hf'] using ih

include hf in
private theorem join_rename (t : Labels A) (e : Equation A) :
    joinLabels (renameEq f e) (renameLabels f t) = renameLabels f (joinLabels e t) := by
  simp only [joinLabels, renameEq, label_rename f hf]
  simp only [renameLabels,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro row _
  by_cases he : row.2.1 = (label t e.right).1 <;> simp [amend, he, hf.eq_iff]

include hf in
private theorem compile_rename (es : List (Equation A)) (t : Labels A) :
    compileEquations (es.map (renameEq f)) (renameLabels f t) =
      renameLabels f (compileEquations es t) := by
  induction es generalizing t with
  | nil => rfl
  | cons e l ih =>
    change compileEquations _ (joinLabels (renameEq f e) (renameLabels f t)) = _
    rw [join_rename f hf, ih]
    rfl

end Rename

/-- The polynomial-time coloring on unary-coded ports supplies exactly the lane
equations needed by the Beneš recursion on the finite logical address type. -/
theorem tapeColors_correct {A D : Type} [Fintype A] [DecidableEq A] [DecidableEq D] (num : A → D)
    (hn : Function.Injective num) (p : Equiv.Perm (Bool × A)) (ports : List (Bool × A))
    (hports : ∀ x, x ∈ ports) (x : Bool × A) :
    let entries := ports.map fun z => (indexedPort num z,indexedPort num (p z))
    let table := prepareControls entries
    (x.1 ^^ (label table (false,num x.2)).2) =
      ((p x).1 ^^ (label table (true,num (p x).2)).2) := by
  let f := indexedPort num
  have hf : Function.Injective f := by
    intro x y h
    have h₁ := congrArg (Prod.fst : Bool × D → Bool) h
    have h₂ := congrArg (Prod.snd : Bool × D → D) h
    exact Prod.ext h₁ (hn h₂)
  have H : prepareControls (ports.map (fun z => (f z,f (p z)))) =
      renameLabels f (portTable p ports) := by
    unfold prepareControls portTable
    rw [← compile_rename f hf]
    simp only [initialLabels, renameLabels, List.map_map, Function.comp_def]
    rfl
  change (x.1 ^^ (label (prepareControls _) (f (false,x.2))).2) =
    ((p x).1 ^^ (label (prepareControls _) (f (true,(p x).2))).2)
  rw [H,label_rename f hf,label_rename f hf]
  exact portTable_correct p ports hports x

end Tape
end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesSplit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instFiniteStateLabel _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of recursive splitting on raw Beneš tables

Filtering the physical table can change the enumeration order of the child addresses.
The table invariant accepts every complete duplicate-free order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

/-- Put the logical table enumeration into switch-bit/tail coordinates. -/
private theorem in_ports {d : ℕ} (p : Equiv.Perm (Word (d+1))) (t : RawTable)
    (h : RawRepresents p t) :
    let P := (consPort.trans p).trans consPort.symm
    ∃ zs : List (Bool × Word d), zs.Nodup ∧ (∀ z, z ∈ zs) ∧ t = zs.map (portGraph P) := by
  obtain ⟨ks,hk,ha,rfl⟩ := h
  refine ⟨ks.map consPort.symm, hk.map consPort.symm.injective, ?_, ?_⟩
  · intro z
    exact List.mem_map.mpr ⟨consPort z,ha _,consPort.symm_apply_apply z⟩
  · rw [List.map_map]
    apply List.map_congr_left
    intro v _
    change (List.ofFn v,List.ofFn (p v)) =
      ((consPort.symm v).1 :: List.ofFn (consPort.symm v).2,
        (consPort.symm (p (consPort (consPort.symm v)))).1 ::
          List.ofFn (consPort.symm (p (consPort (consPort.symm v)))).2)
    rw [Equiv.apply_symm_apply]
    exact Prod.ext List.ofFn_succ List.ofFn_succ

private theorem bool_lanes {A : Type} [Finite A] (p : Equiv.Perm (Bool × A))
    (l r : A → Bool) (h : ∀ x, (x.1 ^^ l x.2) = ((p x).1 ^^ r (p x).2)) :
    ∃ q : Bool → Equiv.Perm A, ∀ x,
      p x = port r (x.1 ^^ l x.2, q (x.1 ^^ l x.2) x.2) := by
  let q (b : Bool) (x : A) := (p (b ^^ l x,x)).2
  have first (b : Bool) (x : A) : (p (b ^^ l x,x)).1 = (b ^^ r (q b x)) := by
    have hc := h (b ^^ l x,x)
    change ((b ^^ l x) ^^ l x) = ((p (b ^^ l x,x)).1 ^^ r (q b x)) at hc
    have hf := congrArg (· ^^ r (q b x)) hc
    simpa using hf.symm
  have qi (b : Bool) : Function.Injective (q b) := by
    intro x y hxy
    have he : p (b ^^ l x,x) = p (b ^^ l y,y) := by
      apply Prod.ext _ hxy
      rw [first, first, hxy]
    exact congrArg Prod.snd (p.injective he)
  refine ⟨fun b => Equiv.ofBijective (q b) ⟨qi b,Finite.surjective_of_injective (qi b)⟩,?_⟩
  rintro ⟨b,x⟩
  apply Prod.ext
  · simpa [port,q] using first (b ^^ l x) x
  · simp [port,q,Equiv.ofBijective_apply]

private theorem selected_keys {A : Type*} (zs : List (Bool × A)) (hd : zs.Nodup)
    (ha : ∀ z, z ∈ zs) (c : A → Bool) (b : Bool) :
    let l := zs.filter fun z => decide ((z.1 ^^ c z.2) = b)
    (l.map Prod.snd).Nodup ∧ ∀ a, a ∈ l.map Prod.snd := by
  constructor
  · apply List.Nodup.map_on _ (hd.filter _)
    intro x hx y hy he
    have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
    have hy' := of_decide_eq_true (List.mem_filter.mp hy).2
    rw [he] at hx'
    exact Prod.ext (by simpa using congrArg (· ^^ c y.2) (hx'.trans hy'.symm)) he
  · intro a
    refine List.mem_map.mpr ⟨(b ^^ c a,a),List.mem_filter.mpr ⟨ha _,?_⟩,rfl⟩
    simp

/-- The filter/project procedure implements the two recursive permutations.
Its factorization reads the outer switches from the very same raw table. -/
theorem raw_split_correct {d : ℕ} (p : Equiv.Perm (Word (d+1))) (t : RawTable)
    (ht : RawRepresents p t) :
    ∃ q : Bool → Equiv.Perm (Word d),
      (∀ b, RawRepresents (q b) (childTable t b)) ∧
      ∀ (b : Bool) (x : Word d),
        let lane := b ^^ rawControl t false x
        let y := q lane x
        p (Fin.cons b x) = Fin.cons (lane ^^ rawControl t true y) y := by
  let P := (consPort.trans p).trans consPort.symm
  obtain ⟨zs,hd,ha,hz⟩ := in_ports p t ht
  change t = zs.map (portGraph P) at hz
  let left := rawControl (d:=d) t false
  let right := rawControl (d:=d) t true
  have hentries : t.map unconsRow = zs.map (fun z =>
      (indexedPort List.ofFn z, indexedPort List.ofFn (P z))) := by
    rw [hz, List.map_map]
    rfl
  have hcolor (z : Bool × Word d) : (z.1 ^^ left z.2) = ((P z).1 ^^ right (P z).2) := by
    have H := tapeColors_correct List.ofFn List.ofFn_injective P zs ha z
    unfold left right rawControl rawLabels
    rw [hentries]
    exact H
  obtain ⟨q,hq⟩ := bool_lanes P left right hcolor
  refine ⟨q,?_,?_⟩
  · intro b
    let pick (z : Bool × Word d) := decide ((z.1 ^^ left z.2) = b)
    let sel := zs.filter pick
    have H := selected_keys zs hd ha left b
    refine ⟨sel.map Prod.snd, H.1,H.2, ?_⟩
    let test (row : List Bool × List Bool) :=
      decide ((row.1.headD false ^^ (label (rawLabels t) (false,row.1.tail)).2) = b)
    change (t.filter test).map _ = _
    rw [hz]
    simp only [List.filter_map, List.map_map]
    change (zs.filter pick).map _ = (zs.filter pick).map _
    apply List.map_congr_left
    intro z h
    have hz' := of_decide_eq_true (List.mem_filter.mp h).2
    change (z.1 ^^ left z.2) = b at hz'
    have ho := congrArg Prod.snd (hq z)
    change (P z).2 = q (z.1 ^^ left z.2) z.2 at ho
    rw [hz'] at ho
    change (List.ofFn z.2, List.ofFn (P z).2) = (List.ofFn z.2, List.ofFn (q b z.2))
    rw [ho]
  · intro b x
    have he := congrArg consPort (hq (b,x))
    change consPort (consPort.symm (p (consPort (b,x)))) = _ at he
    rw [Equiv.apply_symm_apply] at he
    exact he

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesCompiler
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniformly charged preparation of the Beneš switch tables

A switch is located by a depth, the bits above it and the remaining bits below it.
Descend along those upper bits, recomputing only the requested child subtable. Subtables
never grow. This bounds the complete traversal by one polynomial with fixed exponent,
independently of depth. Enumerating all addresses and depths then gives all switch
decisions in both halves of the network.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

theorem generatedLayer (t : RawTable) {d j : ℕ} (hj : j < d) :
    (generateTables (tally d,t))[j]? = some (switchLayer (t,tally j)) := by
  simp [generateTables,Iter.lineup,hj]

private theorem lookup_generated_rows {t : RawTable} {j : Tally} (L : RawTable) (x : Key)
    (hx : x ∈ L.map Prod.fst) :
    (L.map (fun r => switchRow ((t,j),r.1))).lookup x = some (switchRow ((t,j),x)).2 := by
  induction L with
  | nil => simp at hx
  | cons r l ih =>
    by_cases h : x = r.1
    · subst x; simp [switchRow]
    · have hb : (x == r.1) = false := by simpa using h
      have hx' := (List.mem_cons.mp (show x ∈ r.1::l.map Prod.fst from hx)).resolve_left h
      simpa only [List.map_cons,switchRow,List.lookup_cons,hb] using ih hx'

/-- Reading the actual table at any depth and occupied input address returns exactly
the two switch decisions of the corresponding residual subproblem. -/
theorem generated_lookup (t : RawTable) {d j : ℕ} (hj : j < d) (x : Key) (hx : x ∈ t.map Prod.fst) :
    ((generateTables (tally d,t))[j]?.bind (fun rows => rows.lookup x)) =
      some (switchRow ((t,tally j),x)).2 := by
  rw [generatedLayer t hj]
  exact lookup_generated_rows t x hx

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the switch decisions produced by the charged table compiler

The first column is consumed from the root to the leaves. The second is consumed
in the opposite order. At each layer the row is indexed by the current address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

private theorem fold_succ (t : RawTable) (side b : Bool) (x : List Bool) (js : List ℕ) :
    (js.map Nat.succ).foldl (fun w j => applyRawStage t side j w) (b::x) =
      b :: js.foldl (fun w j => applyRawStage (childTable t b) side j w) x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.foldl_cons,stage_succ,ih]

/-- Peeling the global ascending/descending schedule makes exactly one recursive
call on the selected lane. -/
theorem rawStages_cons (t : RawTable) (d : ℕ) (b : Bool) (x : List Bool) :
    rawStages t (d+1) (b::x) =
      let lane := b ^^ (label (rawLabels t) (false,x)).2
      let y := rawStages (childTable t lane) d x
      (lane ^^ (label (rawLabels t) (true,y)).2) :: y := by
  simp only [rawStages,runDepths,List.range_succ_eq_map (n:=d),List.reverse_cons,
    ← List.map_reverse,List.foldl_append,List.foldl_cons,List.foldl_nil,stage_zero,fold_succ]

theorem rawStages_run {d : ℕ} (p : Equiv.Perm (Word d)) (t : RawTable)
    (h : RawRepresents p t) (x : Word d) :
    rawStages t d (List.ofFn x) = List.ofFn (p x) := by
  induction d generalizing t with
  | zero => simp [rawStages,runDepths]
  | succ d ih =>
    obtain ⟨q,hq,hp⟩ := raw_split_correct p t h
    let b := x 0
    let z : Word d := Fin.tail x
    let lane := b ^^ rawControl t false z
    have ex : Fin.cons b z = x := Fin.cons_self_tail x
    rw [← ex,List.ofFn_cons,rawStages_cons,hp,List.ofFn_cons]
    change ((_ ^^ (label _ (true,rawStages (childTable t lane) d (List.ofFn z))).2) ::
      rawStages (childTable t lane) d (List.ofFn z)) = _
    rw [ih (q lane) (childTable t lane) (hq lane) z]
    rfl

theorem ofFn_stagePerm {d : ℕ} (t : RawTable) (side : Bool) (j : ℕ) (x : Word d) :
    List.ofFn (stagePerm t side j x) = applyRawStage t side j (List.ofFn x) :=
  ofFn_stageWord t side j x

theorem stagePerm_selfInverse {d : ℕ} (t : RawTable) (side : Bool) (j : ℕ) :
    (stagePerm (d:=d) t side j).symm = stagePerm t side j := rfl

private theorem ofFn_foldPerm {d : ℕ} (t : RawTable) (l : List (Bool × ℕ)) (x : Word d) :
    List.ofFn (l.foldl (fun w a => stagePerm t a.1 a.2 w) x) =
      l.foldl (fun w a => applyRawStage t a.1 a.2 w) (List.ofFn x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons,ih,ofFn_stagePerm]

theorem stagesPerm_run {d : ℕ} (p : Equiv.Perm (Word d)) (t : RawTable)
    (h : RawRepresents p t) (x : Word d) :
    (executionOrder d).foldl (fun w a => stagePerm t a.1 a.2 w) x = p x := by
  apply List.ofFn_injective
  rw [ofFn_foldPerm]
  simpa only [executionOrder,List.foldl_append,List.foldl_map,rawStages,runDepths]
    using rawStages_run p t h x

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IncidenceRouting
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing the incidences of a trivalent formula network

A site owns four addresses with the same prefix. The ends of every wire
occupy distinct ports, even for loops. Exchanging the ends is one permutation
of all addresses, to which the verified Beneš table compiler applies.
-/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot.Benes Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (F : SAT.CNF (Fin n))

theorem address_prefix {k : ℕ} (fit : Fintype.card (Site F) ≤ 2^k) (width : SAT.WidthAtMost 3 F)
    (e : End F) (j : Fin k) : addresses F fit width e (j.castAdd 2) = siteCode F fit (host F e) j :=
  Fin.append_left ..

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRead
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged switch-bit lookup in the emitted Beneš tables

The program selects a layer by its unary depth, then looks up the current bit
string in that layer. An absent layer or address yields the clear control bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

private theorem represented_key {d : ℕ} {p : Equiv.Perm (Word d)} {t : RawTable}
    (h : RawRepresents p t) (x : Word d) : List.ofFn x ∈ t.map Prod.fst := by
  obtain ⟨ks,_,ha,rfl⟩ := h
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x,ha _,rfl⟩,rfl⟩

/-- A missing depth is the identity stage even for synchronized variable-width blocks. -/
theorem switchBit_generated {d : ℕ} {p : Equiv.Perm (Word d)} {t : RawTable}
    (h : RawRepresents p t) (side : Bool) (j : ℕ) (x : Word d) :
    switchBit (generateTables (tally d,t),side,tally j,List.ofFn x) =
      let c := rawSetting t j (List.ofFn x)
      if j < d then (if side then c.2 else c.1) else false := by
  by_cases hj : j < d
  · simp only [switchBit,rawSetting,tally_length,generated_lookup t hj _ (represented_key h x),Option.getD_some,ite_eq_left hj]
  · have he : (generateTables (tally d,t))[j]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)
    simp only [switchBit,tally_length,he,Option.bind_none,Option.getD_none,ite_eq_right hj,ite_self]

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaSwitchProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation of the padded permutation and all its switch bits -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot NearSquareRoot.Benes IntegerMultiplication.Code
open scoped Classical
noncomputable section

private theorem label_rows {A : Type} (items : List A) (key : A ↪ Key) (image : A → Key) (x : Key)
    (next : Key) (hit : ∀ a ∈ items, x = key a → image a = next)
    (miss : (∀ a ∈ items, x ≠ key a) → x = next) :
    (label (withFlag (items.map fun a => (key a,image a))) x).1 = next := by
  induction items with
  | nil => exact miss (by simp)
  | cons a items ih =>
    by_cases h : x = key a
    · subst x
      simpa [withFlag,label] using hit a (List.mem_cons_self) rfl
    · simp only [withFlag,List.map_cons,label,List.lookup_cons,Bool.beq_eq_decide_eq,decide_eq_false h]
      exact ih (fun i hi => hit i (List.mem_cons_of_mem _ hi)) (fun absent =>
        miss (by simpa [h] using absent))

variable {n k : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^k) (width : SAT.WidthAtMost 3 F)

/-- The padding program reconstructs exactly the signed-end permutation for
any enumeration of the endpoints and any complete ordering of all addresses. -/
theorem filledTable_represents (ends : List (End F)) (he : ∀ e, e ∈ ends)
    (keys : List (_root_.OAI.Computability.NearSquareRoot.Benes.Word (k+2))) (unique : keys.Nodup) (complete : ∀ x, x ∈ keys) :
    RawRepresents (exchange F fit width) (filledTable (endRows F fit width ends,keys.map List.ofFn)) := by
  refine ⟨keys,unique,complete,?_⟩
  simp only [filledTable,List.map_map]
  apply List.map_congr_left
  intro x _
  apply Prod.mk.injEq _ _ _ _ |>.mpr
  refine ⟨rfl,?_⟩
  let addr := addresses F fit width
  let key : End F ↪ Key := addr.trans ⟨List.ofFn,List.ofFn_injective⟩
  apply label_rows ends key (fun e => List.ofFn (addr e.swap))
  · intro e _ eq
    have same : x = addr e := List.ofFn_injective eq
    subst x
    exact congrArg List.ofFn (Equiv.Perm.viaEmbedding_apply (Equiv.sumComm (Wire F) (Wire F)) addr e).symm
  · intro absent
    apply congrArg List.ofFn
    symm
    apply Equiv.Perm.viaEmbedding_apply_of_notMem
    rintro ⟨e,rfl⟩
    exact absent e (he e) rfl

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RankProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time rank computation for bounded-length syntax keys -/

namespace OAI.Computability.MultitapeWeakETH.FormulaRanks

open IntegerMultiplication.Code

private theorem cmp_encode (d : ℕ) (x y : List ℕ) (hx : x.length ≤ d) (hy : y.length ≤ d) :
    cmp d (encodeKey x,encodeKey y) = decide (x < y) := by
  induction d generalizing x y with
  | zero =>
    have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)
    have h' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hy)
    simp [h,h',cmp]
  | succ d ih =>
    cases x with
    | nil =>
      cases y with
      | nil => simpa [cmp,encodeKey,first,rest,Iter.small] using ih [] [] (by simp) (by simp)
      | cons b y => simp [cmp,encodeKey,first,Iter.small]
    | cons a x =>
      cases y with
      | nil => simp [cmp,encodeKey,first,Iter.small]
      | cons b y =>
        have tail := ih x y (by simpa using hx) (by simpa using hy)
        by_cases lt : a < b
        · simp [cmp,encodeKey,first,Iter.small,List.cons_lt_cons_iff,lt]
        by_cases gt : b < a
        · simp [cmp,encodeKey,first,Iter.small,List.cons_lt_cons_iff,lt,gt,ne_of_gt gt]
        obtain rfl : a=b := by omega
        simpa [cmp,encodeKey,first,rest,Iter.small] using tail

theorem sameKey_encode (d : ℕ) (x y : List ℕ) (hx : x.length ≤ d) (hy : y.length ≤ d) :
    sameKey d (encodeKey x, encodeKey y) = decide (x = y) := by
  simp only [sameKey,Prod.swap,cmp_encode d x y hx hy,cmp_encode d y x hy hx]
  rcases lt_trichotomy x y with lt | rfl | gt
  · simp [lt,ne_of_lt lt]
  · simp
  · simp [gt,ne_of_gt gt]

theorem countKeys_length (d : ℕ) (xs : List (List ℕ)) (a : List ℕ) (ha : a.length ≤ d)
    (lengths : ∀ x ∈ xs, x.length ≤ d) :
    (countKeys d (encodeKey a,xs.map encodeKey)).length = (xs.filter fun x => decide (x<a)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have prev :=  ih fun y hy => lengths y (List.mem_cons_of_mem _ hy)
    have test := cmp_encode d x a (lengths _ List.mem_cons_self) ha
    by_cases lt : x < a <;> simpa [countKeys,test,lt,Nat.add_comm] using prev

end OAI.Computability.MultitapeWeakETH.FormulaRanks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SyntaxLists
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit syntax-key lists for the trivalent site and wire tables -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

variable {n : ℕ} (F : SAT.CNF (Fin n))

private theorem clause_mem {c : List ℕ} : c ∈ Encoding.cnfNumbers F ↔ ∃ b : ↥F, Encoding.clauseNumbers b.val = c := by
  simp [Encoding.cnfNumbers]

private theorem literal_mem (b : SAT.Clause (Fin n)) {l : ℕ} :
    l ∈ Encoding.clauseNumbers b ↔ ∃ a : ↥b, Encoding.literalCode a.val = l := by
  simp [Encoding.clauseNumbers]

/-- Complete and duplicate-free listing of occurrence keys in the concrete
formula body. The statement includes zero-length clauses. -/
theorem occurrence_list :
    (occurrences (Encoding.cnfNumbers F)).Nodup ∧ ∀ x, x ∈ occurrences (Encoding.cnfNumbers F) ↔
      ∃ p : Occ F, occKey F p = x := by
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro c hc
      obtain ⟨b,rfl⟩ := (clause_mem F).mp hc
      exact (Finset.sort_nodup ..).map (fun x y h => (List.cons.inj h).1)
    · apply List.Pairwise.imp _ (Finset.sort_nodup ..)
      intro c d ne
      apply List.disjoint_left.mpr
      intro z hz hw
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨y,_,eq⟩ := List.mem_map.mp hw
      exact ne (List.cons.inj eq).2.symm
  · intro x
    constructor
    · intro hx
      obtain ⟨c,hc,hw⟩ := List.mem_flatMap.mp hx
      obtain ⟨b,rfl⟩ := (clause_mem F).mp hc
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
      obtain ⟨a,rfl⟩ := (literal_mem b.val).mp hl
      exact ⟨⟨b,a⟩,rfl⟩
    · rintro ⟨⟨b,a⟩,rfl⟩
      exact List.mem_flatMap.mpr ⟨_,(clause_mem F).mpr ⟨b,rfl⟩,
        List.mem_map.mpr ⟨_,(literal_mem b.val).mpr ⟨a,rfl⟩,rfl⟩⟩

theorem realSlot_occ (p : Occ F) : realSlot (occKey F p) = slotKey F (atOcc F p) := by
  change Encoding.literalCode p.2.val / 2 :: _ = p.2.val.variable.val :: _
  rw [show Encoding.literalCode p.2.val / 2 = p.2.val.variable.val by
    unfold Encoding.literalCode
    split <;> omega]
  rfl

theorem slot_list :
    (slots n (Encoding.cnfNumbers F)).Nodup ∧ ∀ x, x ∈ slots n (Encoding.cnfNumbers F) ↔
      ∃ s : Slot F, slotKey F s = x := by
  obtain ⟨nd,mem⟩ := occurrence_list F
  constructor
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_range.map (fun _ _ h => (List.cons.inj h).1),nd.map ?_,?_⟩
    · exact fun _ _ h => (List.cons.inj (List.cons.inj h).2).2
    · intro z hz _ hw same
      subst_vars
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hw
      simp [realSlot] at eq
  · intro x
    constructor
    · intro hx
      rcases List.mem_append.mp hx with l | r
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp l
        exact ⟨⟨⟨v,List.mem_range.mp hv⟩,none⟩,rfl⟩
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp r
        obtain ⟨p,rfl⟩ := (mem w).mp hw
        exact ⟨atOcc F p,(realSlot_occ F p).symm⟩
    · rintro ⟨⟨v,o⟩,rfl⟩
      cases o with
      | none => exact List.mem_append_left _ (List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩)
      | some p =>
        apply List.mem_append_right
        refine List.mem_map.mpr ⟨occKey F p.val,(mem _).mpr ⟨_,rfl⟩,?_⟩
        obtain ⟨p,rfl⟩ := p
        exact realSlot_occ F p

private theorem joinKeys_spec {A B : Type} (a b : List (List ℕ)) (keyA : A → List ℕ) (keyB : B → List ℕ)
    (ha : a.Nodup ∧ ∀ x, x ∈ a ↔ ∃ v, keyA v = x) (hb : b.Nodup ∧ ∀ x, x ∈ b ↔ ∃ v, keyB v = x) :
    (joinKeys a b).Nodup ∧ ∀ x, x ∈ joinKeys a b ↔
      ∃ v : A ⊕ B, Sum.elim (fun v => 0 :: keyA v) (fun v => 1 :: keyB v) v = x := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨ha.1.map (fun _ _ h => (List.cons.inj h).2),hb.1.map (fun _ _ h => (List.cons.inj h).2),?_⟩
    simp
  · intro x
    simp [joinKeys,ha.2,hb.2,Sum.exists]

theorem site_list :
    (siteKeys n (Encoding.cnfNumbers F)).Nodup ∧ ∀ x, x ∈ siteKeys n (Encoding.cnfNumbers F) ↔
      ∃ s : Site F, siteKey F s = x :=
  joinKeys_spec _ _ _ _ (slot_list F) ⟨Finset.sort_nodup ..,fun _ => clause_mem F⟩

theorem end_list :
    (endKeys n (Encoding.cnfNumbers F)).Nodup ∧ ∀ x, x ∈ endKeys n (Encoding.cnfNumbers F) ↔
      ∃ e : End F, endKey F e = x := by
  have wires := joinKeys_spec _ _ _ _ (slot_list F) (occurrence_list F)
  exact joinKeys_spec _ _ _ _ wires wires

private theorem occ_length (width : SAT.WidthAtMost 3 F) (p : Occ F) :
    ((occKey F) p).length ≤ 4 := by
  change (_ :: Encoding.clauseNumbers p.1.val).length ≤ 4
  exact Nat.succ_le_succ ((Encoding.length_clauseNumbers _).trans_le (width _ p.1.property))

theorem slot_length (width : SAT.WidthAtMost 3 F) (s : Slot F) :
    ((slotKey F) s).length ≤ 6 := by
  obtain ⟨v, _ | p⟩ := s
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact Nat.succ_le_succ (Nat.succ_le_succ (occ_length F width p.val))

theorem site_length (width : SAT.WidthAtMost 3 F) (v : Site F) :
    ((siteKey F) v).length ≤ 7 := by
  cases v with
  | inl s => exact Nat.succ_le_succ (slot_length F width s)
  | inr c =>
    change (_ :: Encoding.clauseNumbers c.val).length ≤ 7
    simp only [List.length_cons, Encoding.length_clauseNumbers]
    have := width _ c.property
    omega

theorem end_length (width : SAT.WidthAtMost 3 F) (e : End F) :
    ((endKey F) e).length ≤ 8 := by
  rcases e with (s | p) | (s | p)
  all_goals first
    | exact Nat.succ_le_succ (Nat.succ_le_succ (slot_length F width s))
    | exact Nat.succ_le_succ (Nat.succ_le_succ ((occ_length F width p).trans (by decide : 4 ≤ 6)))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SyntaxProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged formula-site and signed-end key generation -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication IntegerMultiplication.Code
open FormulaRanks

private theorem occurrence_encode (cs : List (List ℕ)) :
    occurrenceKeys (cs.map encodeKey) = (occurrences cs).map encodeKey := by
  simp [occurrenceKeys,occurrences,List.map_flatMap,List.flatMap_map,Function.comp_def,encodeKey]

theorem asSlot_encode (x : List ℕ) : asSlot (encodeKey x) = encodeKey (realSlot x) := by
  cases x <;> simp [asSlot,variableDigit,realSlot,encodeKey,predecessor,Carry.half_v,tally_succ] <;> rfl

theorem slot_encode (n : ℕ) (cs : List (List ℕ)) :
    slotKeys (tally n,cs.map encodeKey) = (slots n cs).map encodeKey := by
  have line : (Iter.lineup (tally n)).map (fun v => [() :: v]) =
      (List.range n).map (fun v => encodeKey [v]) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp [Iter.lineup,encodeKey,tally_succ]
  simp only [slotKeys,slots,occurrence_encode,List.map_append,List.map_map,Function.comp_def,asSlot_encode,line]

private theorem join_encode (a b : List (List ℕ)) :
    join (a.map encodeKey,b.map encodeKey) = (joinKeys a b).map encodeKey := by
  simp [join,joinKeys,List.map_map,Function.comp_def,encodeKey,tally]

theorem sites_encode (n : ℕ) (cs : List (List ℕ)) :
    sites (tally n,cs.map encodeKey) = (siteKeys n cs).map encodeKey := by
  simpa only [sites,siteKeys,slot_encode] using join_encode (slots n cs) cs

theorem ends_encode (n : ℕ) (cs : List (List ℕ)) :
    ends (tally n,cs.map encodeKey) = (endKeys n cs).map encodeKey := by
  simp only [ends,wires,slot_encode,occurrence_encode,join_encode,endKeys,wireKeys]

/-- The output is the exact site ordinal used by the permutation compiler. -/
theorem number_site {n} (F : SAT.CNF (Fin n)) (width : SAT.WidthAtMost 3 F) (s : Site F) :
    (countKeys 7 (encodeKey (siteKey F s),sites (tally n,(Encoding.cnfNumbers F).map encodeKey))).length =
      (ordinal (siteKey F) s).val := by
  obtain ⟨unique,mem⟩ := site_list F
  rw [sites_encode,countKeys_length _ _ _ (site_length F width s),ordinal_keys _ _ unique mem]
  intro x hx
  obtain ⟨v,rfl⟩ := (mem x).mp hx
  exact site_length F width v

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CyclicKeys
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the next equality-wire address by a bounded-key scan -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication.Code FormulaRanks
open scoped Classical
noncomputable section

private theorem head_slot {n} (F : SAT.CNF (Fin n)) (s : Slot F) :
    ((encodeKey (slotKey F s)).headD []).length = s.1.val+1 := by
  change (tally (s.1.val+1)).length = _
  simp

private theorem slot_head {n} (F : SAT.CNF (Fin n)) (s : Slot F) :
    (slotKey F s).headD n = s.1.val := rfl

private theorem fiber_spec {n} (F : SAT.CNF (Fin n)) (v : Fin n) :
    (fiberList F v).Nodup ∧ ∀ x, x ∈ fiberList F v ↔ ∃ o, variableKey F v o = x := by
  obtain ⟨nd,mem⟩ := slot_list F
  refine ⟨nd.filter _,fun x => ?_⟩
  simp only [fiberList,List.mem_filter,decide_eq_true_eq,mem]
  constructor
  · rintro ⟨⟨⟨w,o⟩,rfl⟩,eq⟩
    obtain rfl : w=v := Fin.ext eq
    exact ⟨o,rfl⟩
  · rintro ⟨o,rfl⟩
    exact ⟨⟨⟨v,o⟩,rfl⟩,rfl⟩

private theorem variableSlots_eq {n} (F : SAT.CNF (Fin n)) (s : Slot F) :
    variableSlots (encodeKey (slotKey F s),(slots n (Encoding.cnfNumbers F)).map encodeKey) =
      (fiberList F s.1).map encodeKey := by
  simp only [variableSlots,selectWith,List.filter_map,fiberList,Function.comp_def]
  congr 1
  apply List.filter_congr
  intro x hx
  obtain ⟨t,rfl⟩ := ((slot_list F).2 x).mp hx
  unfold sameVariable
  dsimp only
  rw [head_slot,head_slot,slot_head]
  simp [eq_comm]

/-- On well-formed input the search returns precisely the successor in the
variable's equality cycle, including the self-loop at an unused variable. -/
theorem advance_eq {n} (F : SAT.CNF (Fin n)) (width : SAT.WidthAtMost 3 F) (s : Slot F) :
    advance (encodeKey (slotKey F s),(slots n (Encoding.cnfNumbers F)).map encodeKey) =
      encodeKey (slotKey F (next F s)) := by
  obtain ⟨v,t⟩ := s
  let key := variableKey F v
  let e := slotIndex F v
  let xs := fiberList F v
  let list := xs.map encodeKey
  let target := e.symm (finRotate _ (e t))
  have nd := (fiber_spec F v).1
  have mem : ∀ x, x ∈ xs ↔ ∃ o, key o = x := (fiber_spec F v).2
  have num (o : Option (Fiber F v)) :
      (countKeys 6 (encodeKey (key o),list)).length = (e o).val := by
    change _ = (ordinal key o).val
    rw [ordinal_keys key xs nd mem,countKeys_length]
    · exact slot_length F width ⟨v,o⟩
    · intro x hx
      obtain ⟨b,rfl⟩ := (mem x).mp hx
      exact slot_length F width ⟨v,b⟩
  have size : list.length = Fintype.card (Fiber F v)+1 := by
    change (xs.map _).length = _
    rw [List.length_map,← List.toFinset_card_of_nodup nd]
    have eq : xs.toFinset = Finset.univ.image key := by
      ext x
      simp [mem]
    rw [eq,Finset.card_image_of_injective _ key.injective,Finset.card_univ,Fintype.card_option]
  let r := nextRank (countKeys 6 (encodeKey (key t),list),list)
  have want : r.length = (e target).val := by
    change (nextRank _).length = (e (e.symm _)).val
    rw [Equiv.apply_symm_apply,coe_finRotate]
    simp only [nextRank,Iter.small,List.length_cons,num,size]
    by_cases last : e t = Fin.last _
    · simp [last]
    · have lt := Fin.val_lt_last last
      simp [last,show (e t).val+1 < Fintype.card (Fiber F v)+1 by omega,num]
  let picked := selectWith (matchesRank 6) ((r,list),list)
  have contains (o : Option (Fiber F v)) : encodeKey (key o) ∈ list :=
    List.mem_map.mpr ⟨key o,(mem _).mpr ⟨o,rfl⟩,rfl⟩
  have valid (o : Option (Fiber F v)) :
      matchesRank 6 ((r,list),encodeKey (key o)) = true ↔ o = target := by
    simp only [matchesRank,num,want,decide_eq_true_eq]
    exact ⟨fun h => e.injective (Fin.ext h),fun h => congrArg (fun x => (e x).val) h⟩
  have witness : encodeKey (key target) ∈ picked :=
    List.mem_filter.mpr ⟨contains _,(valid _).mpr rfl⟩
  have atHead : picked.headD [] ∈ picked := by
    cases eq : picked with
    | nil => simp [eq] at witness
    | cons _ _ => simp
  obtain ⟨present,ok⟩ := List.mem_filter.mp atHead
  obtain ⟨x,hx,h⟩ := List.mem_map.mp present
  obtain ⟨o,rfl⟩ := (mem x).mp hx
  rw [← h] at ok
  have same := (valid o).mp ok
  subst o
  unfold advance
  rw [variableSlots_eq]
  exact h.symm

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.NearSquareRoot_SynchronizedBitAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric action of an arbitrary physical bit permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open IntegerMultiplication

theorem value_bit (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (Bits.value w).testBit i = w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    have h : Bits.value (b::w) = Nat.bit b (Bits.value w) := by
      cases b <;> simp [Nat.bit_val, Nat.add_comm]
    rw [h]
    cases i with
    | zero => simp
    | succ i => simpa only [Nat.testBit_bit_succ, List.getElem_cons_succ] using ih i (by simpa using hi)

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EndpointProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing signed wire endpoints and their address fields -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication IntegerMultiplication.Code FormulaRanks

theorem owner_eq {n} (F : SAT.CNF (Fin n)) (wd : SAT.WidthAtMost 3 F) (e : End F) :
    owner ((slots n (Encoding.cnfNumbers F)).map encodeKey,encodeKey (endKey F e)) =
      encodeKey (siteKey F (host F e)) := by
  rcases e with (s | l) | (s | l)
  · rfl
  · change [()] :: asSlot (encodeKey (occKey F l)) = [()] :: encodeKey (slotKey F (atOcc F l))
    rw [asSlot_encode,realSlot_occ]
  · exact congrArg ([()] :: ·) (advance_eq F wd s)
  · rfl

theorem field_eq (w : ℕ) (i : Fin (2^w)) :
    field (tally w,tally i.val) = List.ofFn (VPVNP.RAMSerialization.wordBits w i) := by
  change Bits.sized w (Carry.born _) = _
  rw [tally_length]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hv : Bits.value (Bits.sized w (Carry.born i.val)) = i.val := by
      rw [Bits.sized_low,Carry.birthValue,Nat.mod_eq_of_lt i.isLt]
    rw [← NearSquareRoot.BoxFin.value_bit _ j hj,hv,List.getElem_ofFn]
    exact VPVNP.LiveHeader.testBit_wordBits i ⟨j, by simpa using hj⟩

theorem swap_encode {n} (F : SAT.CNF (Fin n)) (e : End F) :
    swapEnd (encodeKey (endKey F e)) = encodeKey (endKey F e.swap) := by
  cases e <;> rfl

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_AddressProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the permuted address of every half-wire from the formula -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication.Code FormulaRanks NearSquareRoot.Benes
open scoped Classical
noncomputable section

variable {n k : ℕ} (F : SAT.CNF (Fin n)) (wd : SAT.WidthAtMost 3 F)

include wd in
private theorem local_ends (v : Site F) :
    let cs := Encoding.cnfNumbers F
    let sl := (slots n cs).map encodeKey
    ∃ xs : List (List ℕ), xs.Nodup ∧ (∀ x, x ∈ xs ↔ ∃ e : {e // host F e = v}, endKey F e.val = x) ∧
      selectWith atOwner ((sl,encodeKey (siteKey F v)),(endKeys n cs).map encodeKey) = xs.map encodeKey := by
  let ks := endKeys n (Encoding.cnfNumbers F)
  obtain ⟨es,unique,all,code⟩ := typed_list (endKey F) ks (end_list F).1 (end_list F).2
  let es' := es.filter fun e => decide (host F e = v)
  refine ⟨es'.map (endKey F),(unique.filter _).map (endKey F).injective,?_,?_⟩
  · intro x
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact ⟨⟨e,of_decide_eq_true (List.mem_filter.mp he).2⟩,rfl⟩
    · rintro ⟨⟨e,eq⟩,rfl⟩
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨all _,decide_eq_true eq⟩,rfl⟩
  · change selectWith _ (_,ks.map encodeKey) = _
    rw [← code]
    simp only [selectWith,List.filter_map,List.map_map,Function.comp_def,es']
    congr 1
    apply List.filter_congr
    intro e _
    simp only [atOwner,owner_eq F wd,sameKey_encode 7 _ _ (site_length F wd _) (site_length F wd _),
      (siteKey F).injective.eq_iff]

theorem address_eq (fit : Fintype.card (Site F) ≤ 2^k) (e : End F) :
    address (formulaContext k F,encodeKey (endKey F e)) = List.ofFn (addresses F fit wd e) := by
  let v := host F e
  let pk := (Function.Embedding.subtype (fun t => host F t = v)).trans (endKey F)
  let site := ordinal (siteKey F) v
  let port := ordinal pk ⟨e,rfl⟩
  let siteNum : Fin (2^k) := site.castLE fit
  let portNum : Fin (2^2) := port.castLE ((ends_per_site F wd v).trans (by decide))
  change _ = List.ofFn (Fin.append (VPVNP.RAMSerialization.wordBits k siteNum)
    (VPVNP.RAMSerialization.wordBits 2 portNum))
  rw [List.ofFn_fin_append,← field_eq,← field_eq]
  unfold address formulaContext context
  dsimp only
  rw [slot_encode,owner_eq F wd,ends_encode]
  obtain ⟨xs,nd,mem,eq⟩ := local_ends F wd v
  rw [eq]
  congr 2
  · rw [← recover_tally (countKeys 7 _),number_site F wd]
    rfl
  · have h : (countKeys 8 (encodeKey (endKey F e),xs.map encodeKey)).length = port.val := by
      rw [countKeys_length 8 _ _ (end_length F wd e),ordinal_keys pk xs nd mem]
      · rfl
      · intro x hx
        obtain ⟨t,rfl⟩ := (mem x).mp hx
        exact end_length F wd t.val
    rw [← recover_tally (countKeys 8 _),h]
    rfl

theorem rows_eq (fit : Fintype.card (Site F) ≤ 2^k) :
    ∃ es : List (End F), (∀ e, e ∈ es) ∧
      rows (tally k,tally n,(Encoding.cnfNumbers F).map encodeKey) = endRows F fit wd es := by
  obtain ⟨es,_,all,code⟩ := typed_list _ _ (end_list F).1 (end_list F).2
  refine ⟨es,all,?_⟩
  change (ends _).map (fun e => (address (formulaContext k F,e),address (formulaContext k F,swapEnd e))) = _
  rw [ends_encode,← code]
  simp only [List.map_map,Function.comp_def,endRows,swap_encode,address_eq F wd fit]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RoutedFormula
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact counting after one simultaneous permutation of the incidence bits -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot.Benes VPVNP Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (F : SAT.CNF (Fin n))

/-- Count from the two layers of site data, where the second layer is
obtained by routing the first according to the compiler's address permutation. -/
theorem routed_count {A R : Type} [Fintype A] [CommSemiring R] (addr : End F ↪ A)
    (p : Equiv.Perm A) (correct : ∀ e, p (addr (.inl e)) = addr (.inr e)) :
    let source := Function.Embedding.inl.trans addr
    (∑ x : A → Bool, if Padded F source x then
      ∏ v, tables F R v (routedHalf F addr x (x ∘ p.symm) v) else 0) = (SAT.count F:R) := by
  intro source
  let value (x : A → Bool) := ∏ v, tables F R v (routedHalf F addr x (x ∘ p.symm) v)
  change (∑ x, if Padded F source x then value x else 0) = _
  rw [← sum_filter, sum_subtype (p := Padded F source) _ (by simp) value]
  rw [← contract_count F R, NetworkKernel.contract_edgeSum (network F) (tables F R)]
  symm
  apply Fintype.sum_equiv (paddedWords F source)
  intro w
  let x := (paddedWords F source w).val
  have src (e) : x (addr (.inl e)) = w e := source.injective.extend_apply w (fun _ => false) e
  have dst (e) : x (p.symm (addr (.inr e))) = w e := by rw [← correct e,p.symm_apply_apply,src]
  apply prod_congr rfl
  intro v _
  apply congrArg (tables F R v)
  exact Prod.ext (funext fun e => funext fun _ => (src e).symm)
    (funext fun e => funext fun _ => (dst e).symm)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchFlow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unique Boolean flows through the successive stages of a permutation -/

namespace OAI.Computability.MultitapeWeakETH.SwitchFlow

open NearSquareRoot.Benes
open scoped Classical

variable {m : ℕ} {A : Type} (p : Fin (m+1) → Equiv.Perm A)

private theorem partialPerm_fold (i : Fin (m+1)) (x : A) :
    partialPerm p i x = (List.ofFn (fun j : Fin i.val => p ⟨j.val,by omega⟩)).foldl (fun w f => f w) x := by
  induction i using Fin.induction with
  | zero => simp [partialPerm]
  | succ j ih =>
    change _ = (List.ofFn (fun i : Fin (j.val+1) => p ⟨i.val,by omega⟩)).foldl _ _
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
    simp only [partialPerm,Fin.induction_succ,Equiv.trans_apply,List.foldl_cons,List.foldl_nil]
    exact congrArg (p j.castSucc) ih

theorem finish_fold (x : A) : finish p x = (List.ofFn p).foldl (fun w f => f w) x := by
  rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
  simp only [finish,Equiv.trans_apply,List.foldl_cons,List.foldl_nil]
  exact congrArg (p (Fin.last m)) (partialPerm_fold p (Fin.last m) x)

/-- Plug the physical switch schedule into the generic flow, including
both ascending and descending halves of the Beneš execution order. -/
theorem finish_benes {d : ℕ} (t : RawTable) (permutation : Equiv.Perm (_root_.OAI.Computability.NearSquareRoot.Benes.Word d))
    (repr : RawRepresents permutation t) (stages : Fin (m+1) → Bool × ℕ)
    (order : List.ofFn stages = executionOrder d) (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word d) :
    finish (fun i => stagePerm t (stages i).1 (stages i).2) x = permutation x := by
  rw [finish_fold]
  have mapped := congrArg (List.map (fun a : Bool × ℕ => stagePerm (d:=d) t a.1 a.2)) order
  rw [List.map_ofFn] at mapped
  rw [show List.ofFn (fun i => stagePerm (d:=d) t (stages i).1 (stages i).2) = _ from mapped]
  exact (List.foldl_map ..).trans (stagesPerm_run permutation t repr x)

end OAI.Computability.MultitapeWeakETH.SwitchFlow
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchContraction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.MotifSelector.halfAgrees_edgeAssignment _root_.OAI.Computability.VPVNP.MotifSelector.readAnchor_edgeAssignment _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contraction of the packed lifted switch state -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel Finset
open scoped Classical
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
variable {R : Type} [CommSemiring R]

private theorem weight (f : Validator g l R) (z : Payloads stages a g l) :
    (∏ v, factors stages t ha f v (shared stages z v)) =
      if Legal stages t ha z then rootProduct stages t ha f z else 0 := by
  by_cases h : Legal stages t ha z
  · rw [ite_eq_left h]
    unfold factors
    change (∏ v : Fin (m+2) × BitWord g, _) = _
    rw [Fintype.prod_prod_type]
    rw [prod_eq_single 0]
    · apply prod_congr rfl
      intro v _
      rw [ite_eq_left (h (0,v))]
      exact ite_eq_left rfl
    · intro i _ hi
      apply prod_eq_one
      intro v _
      rw [ite_eq_left (h (i,v))]
      exact ite_eq_right hi
    · simp
  · rw [ite_eq_right h]
    obtain ⟨v,hv⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

/-- The full tensor contraction is one product of validators per input
bank. Each receives the final bank pulled through the complete permutation. -/
theorem contract_state (f : Validator g l R) :
    contract (state stages a g l).network (factors stages t ha f) =
      ∑ x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l) → Bool, ∏ v, f v (localBank x v)
        (localBank (x ∘ (SwitchFlow.finish (switchAt stages t)).symm) v) := by
  rw [contract_edgeSum]
  change (∑ z : Payloads stages a g l, ∏ v, factors stages t ha f v (shared stages z v)) = _
  simp_rw [weight]
  rw [← sum_filter, sum_subtype (p := Legal stages t ha) _ (by simp) (rootProduct stages t ha f)]
  symm
  apply Fintype.sum_equiv (legalEquiv stages t ha)
  intro x
  apply prod_congr rfl
  intro v _
  apply congrArg₂ (f v)
  · funext s
    rw [emit_shared]
    change _ = read stages t ha (write stages t ha (SwitchFlow.lift _ x)) 0 _
    rw [read_write]; rfl
  · funext s
    rw [receive_shared]
    change _ = read stages t ha (write stages t ha (SwitchFlow.lift _ x)) _ _
    rw [read_write]
    have prev : (finRotate (m+2)).symm 0 = Fin.last (m+1) :=
      (finRotate _).symm_apply_eq.mpr (finRotate_last' (n:=m+1)).symm
    rw [prev]
    rfl

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaLanes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formula validation at the input and output banks of the packed lanes -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot.Benes VPVNP VPVNP.Compression
open PackedSwitches Finset
open scoped Classical
noncomputable section

variable {n g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r))
    (width : SAT.WidthAtMost 3 F)

theorem end_lane (e : End F) :
    lane (g:=g) (l:=r+2) (addresses F fit width e) = siteLane F fit (host F e) := by
  funext i
  apply congrArg finTwoEquiv.symm
  exact address_prefix F fit width e (i.castAdd r)

theorem address_offset (e : End F) :
    addressAt (siteLane F fit (host F e)) (portOffset F fit width e) = addresses F fit width e := by
  rw [← end_lane F fit width e]; exact (packed g (r+2)).symm_apply_apply _

theorem validator_product (R : Type) [CommSemiring R] (x y : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+(r+2)) → Bool) :
    (∏ v, validator F fit width R v (localBank x v) (localBank y v)) =
      if Padded F (Function.Embedding.inl.trans (addresses F fit width)) x then
        ∏ u, tables F R u (routedHalf F (addresses F fit width) x y u) else 0 := by
  let source := Function.Embedding.inl.trans (addresses F fit width)
  let ok (v : BitWord g) := ∀ s, addressAt (g:=g) (l:=r+2) v s ∉ Set.range source → localBank x v s = false
  have allOk : (∀ v, ok v) ↔ Padded F source x := by
    constructor
    · intro h i hi
      have heq : addressAt (g:=g) (l:=r+2) (lane (g:=g) (l:=r+2) i) (packed g (r+2) i).2 = i := (packed g (r+2)).symm_apply_apply _
      simpa only [localBank,heq] using h (lane (g:=g) (l:=r+2) i) (packed g (r+2) i).2 (heq.symm ▸ hi)
    · exact fun h v s => h _
  by_cases good : Padded F source x
  · rw [ite_eq_left good]
    have goodLane := allOk.mpr good
    let entry (v : BitWord g) (u : Site F) := tables F R u
      (fun e _ => localBank x v (portOffset F fit width (.inl e)),
       fun e _ => localBank y v (portOffset F fit width (.inr e)))
    trans ∏ v, ∏ u, if siteLane F fit u = v then entry v u else 1
    · apply prod_congr rfl
      intro v _
      exact ite_eq_left (goodLane v)
    rw [prod_comm]
    apply prod_congr rfl
    intro u _
    rw [prod_eq_single (siteLane F fit u)]
    · simp only [ite_true, if_true]
      apply congrArg (tables F R u)
      apply Prod.ext
      · funext e he
        change x (addressAt (siteLane F fit u) (portOffset F fit width (.inl e))) = _
        exact congrArg x (he.symm ▸ address_offset F fit width (.inl e))
      · funext e he
        change y (addressAt (siteLane F fit u) (portOffset F fit width (.inr e))) = _
        exact congrArg y (he.symm ▸ address_offset F fit width (.inr e))
    · intro v _ ne; simp [Ne.symm ne]
    · simp
  · rw [ite_eq_right good]
    obtain ⟨v,hv⟩ := not_forall.mp (fun h => good (allOk.mp h))
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PackedFormula
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realization of the formula count on a state of the iterated compressor -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot.Benes VPVNP VPVNP.Compression
open PackedSwitches Finset
open scoped Classical
noncomputable section

private theorem stages_order (d : ℕ) (hd : 1 ≤ d) : List.ofFn (stages d hd) = executionOrder d := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hi'
    simp only [List.getElem_ofFn,stages]

private theorem sum_instances {J R : Type} [AddCommMonoid R] {a b : Fintype J}
    {f g : J → R} (h : ∀ j, f j = g j) :
    (@Finset.univ J a).sum f = (@Finset.univ J b).sum g := by
  cases Subsingleton.elim a b
  exact sum_congr rfl fun j _ => h j

set_option maxHeartbeats 1200000 in
/-- Every width-three formula fitting in the available site addresses has a
packed, bounded-width realization at the required base degree. The position
and width bounds do not depend on its literal incidence pattern. -/
theorem packed_formula_with {n a g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r))
    (width : SAT.WidthAtMost 3 F) (ha : 2 ≤ 2^a) (table : RawTable)
    (repr : RawRepresents (exchange F fit width) table) :
    let X := inputState a g r
    X.positions = (2*(g+(r+2)))*2^g ∧ X.maxWireWidth ≤ 2^(r+2) ∧
      ∀ (R : Type) [CommSemiring R], let A := inputFactors (g:=g) (r:=r) F fit width ha table R
        (∀ v b, A v b = 0 ∨ A v b = 1) ∧ NetworkKernel.contract X.network A = (SAT.count F : R) := by
  let d := g+(r+2)
  have hd : 1 ≤ d := by dsimp [d]; omega
  let s := stages d hd
  let X := state s a g (r+2)
  refine ⟨?_,width_bound s a g (r+2),?_⟩
  · change X.positions = _
    rw [show X.positions = _ from positions s a g (r+2)]
    have : 2*d-2+2 = 2*d := by omega
    rw [this]
  intro R _
  let A := factors s table ha (validator F fit width R)
  change (∀ v b, A v b = 0 ∨ A v b = 1) ∧ NetworkKernel.contract X.network A = _
  constructor
  · intro v b
    unfold A factors validator
    split <;> try exact Or.inl rfl
    split <;> try exact Or.inr rfl
    dsimp only
    split <;> try exact Or.inl rfl
    by_cases h : ∀ u, siteLane F fit u = v.2 →
        localOK F u (fun e _ => emit s table ha v b (portOffset F fit width (.inl e)),
          fun e _ => receive s table ha v b (portOffset F fit width (.inr e)))
    · right
      apply prod_eq_one
      intro u _
      split_ifs with eq
      · exact ite_eq_left (h u eq)
      · rfl
    · left
      obtain ⟨u,hu⟩ := not_forall.mp h
      have ⟨eq,bad⟩ := Classical.not_imp.mp hu
      apply prod_eq_zero (mem_univ u)
      rw [ite_eq_left eq]
      exact ite_eq_right bad
  · rw [show NetworkKernel.contract X.network A = _ from contract_state s table ha _]
    have perm : SwitchFlow.finish (switchAt (g:=g) (l:=r+2) s table) = exchange F fit width := by
      ext x : 1
      exact SwitchFlow.finish_benes table _ repr s (stages_order d hd) x
    rw [perm]
    apply Eq.trans _ (routed_count (R:=R) F (addresses F fit width) (exchange F fit width) (fun e =>
      Equiv.Perm.viaEmbedding_apply (Equiv.sumComm (Wire F) (Wire F)) (addresses F fit width) (.inl e)))
    exact sum_instances (J := _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+(r+2)) → Bool) (fun x =>
      validator_product (g:=g) (r:=r) F fit width R x (x ∘ (exchange F fit width).symm))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InitialIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Six numeric incidence columns of the packed formula network -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords PackedSwitches
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
open scoped Classical
noncomputable section

private theorem stages_axis {d : ℕ} (hd : 1 ≤ d) (i : Fin (2*d-2+2)) :
    (stages d hd i).2 = axis d i.val := by
  simp only [stages,NearSquareRoot.Benes.executionOrder,List.getElem_append,List.length_map,List.length_range,axis]
  split
  · simp
  · simp
    omega

private theorem stage_prev {d : ℕ} (hd : 1 ≤ d) (i : Fin (2*d-2+2)) :
    ((finRotate _).symm i).val = prevStage d i.val := by
  by_cases h : i=0
  · subst i
    rw [show (finRotate (2*d-2+2)).symm 0 = Fin.last _ from
      (finRotate _).symm_apply_eq.mpr finRotate_last.symm]
    simp [prevStage]
    omega
  · rw [coe_finRotate_symm_of_ne_zero h,prevStage,ite_eq_right (by exact fun e => h (Fin.ext e))]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelCounts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizes of the actual arrays scanned at a selected compressor level

Shrinking indexes motifs by old arcs and refresh indexes motifs by port blocks.
The bounds here follow the chosen term through its original state pass. They
control the base, site, arc, motif and resulting slot scans uniformly along
the execution, as well as the largest input field of every intermediate level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (shrinkMotif_count)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable (B f hf)

private theorem collect_count {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses f) (r : ExecutionReaders E W) (o : PassOrigins B f hf E)
    (rec : E.Records) (z : E.Choices) :
    (collectLevels B f hf E W r o z).length = (E.termChain rec z).length := by
  induction E with
  | done => rfl
  | more p tail ih =>
    rw [StateExecution.length_more]
    exact congrArg Nat.succ (ih z.1 (W.2 z.1) (r.2 z.1) (o.2 z.1) (rec.2 z.1) z.2)

/-- The level directory needs one header for each elementary substep on this branch. -/
theorem executeLevels_length {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) :
    (executeLevels B f hf T h X z).length ≤ (S.steps+1)*T :=
  (collect_count B f hf _ _ _ _ (B.records f hf T h X) z).le.trans
    ((Procedure.repeat_recordBounds (B.recordBounds f hf) _ T n (Nat.add_sub_of_le h).symm X).2 z)

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationFinalBits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of the final arc bits

After the compression descriptors have supplied the total width, the burst
starts at the exclusive upper address of the final bit array. Each data call
decrements this cursor, makes one binary choice, writes its value at the new
cursor and returns that cursor. The lower address is fixed public data, so
the same instruction table works for every selection of compression terms.
The reads at the two incident positions use the same prefix-sum address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.FinalBits

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM
open scoped Fin.CommRing

variable {w p r k : ℕ} {M : Machine w p r k} {pc : Fin 10 → Fin p}
  {reg : Fin 2 ↪ Fin r} {base : Fin k} {done : Fin p}

variable {E : ℕ} (width : Fin E → ℕ)

theorem index_val (e : Fin E) (j : Fin (width e)) :
    (index width e j).val = (∑ i : Fin e, width (Fin.castLE e.isLt.le i)) + j :=
  finSigmaFinEquiv_apply _

end PairSimulation.FinalBits

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationEndpointBits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a final arc inside a vertex call

The five-opcode loop reads a contiguous final arc from external memory and
copies its bits into the private tape of the current vertex. It can be entered
at each source or target incidence with new interval bounds. Its continuation
keeps all private cells outside that interval, and the external memory and
branch stream are available to the rest of the vertex expansion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.EndpointBits

open BurstRAM BurstRAM.PrivateRAM FinalBits PrimedInputRAM
open scoped Fin.CommRing

variable {w p r k : ℕ}

variable {M : Machine w p r k} {pc : Fin 5 → Fin p} {reg : Fin 5 ↪ Fin r} {done : Fin p}

variable {E : ℕ} (width : Fin E → ℕ)

theorem arc_fits (e : Fin E) : offset width e + width e ≤ ∑ t, width t := by
  have h := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map (Fin.castLEEmb e.isLt))
    (fun t ↦ Nat.zero_le (width t))
  rw [Finset.sum_map, Fin.sum_univ_castSucc] at h
  exact h

end PairSimulation.EndpointBits

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order of the selected compressor levels

The native calendar repeats a fixed list of pass types. Choices alter the
data of the next level but preserve the scheduled order. The first indices
in a block enumerate shrinking transitions in increasing order, and the
last index is its refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (passOriginsOfPass)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

private theorem order_bind {a g b n b' n' : ℕ} {X : State a g} (E : StateExecution R b n X)
    (next : (z : E.Choices) → StateExecution R b' n' (E.finalState z)) (o : PassOrigins B f hf E)
    (after : ∀ z, PassOrigins B f hf (next z)) {js ks : List ℕ}
    (h : OrderMatches E o js) (h' : ∀ z, OrderMatches (next z) (after z) ks) :
    OrderMatches (E.bind next) (bindOrigins B f hf E next o after) (js++ks) := by
  induction E generalizing js with
  | done => change js = [] at h; subst js; exact h' ()
  | more p tail ih =>
    obtain ⟨t,rfl,ht⟩ := h
    exact ⟨t++ks,rfl,fun i ↦ ih i _ (o.2 i) _ (ht i) (fun z ↦ h' ⟨i,z⟩)⟩

variable {a b l d : ℕ} {μ : ℝ}

private theorem order_id (a : ℕ) : ProcedureOrder (idOrigins B f hf a) [] := by
  intro g n h X
  have hn := h.trans (Nat.zero_add g)
  subst g; rfl

private theorem order_seq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {Q : Procedure R b c l' d' ν}
    {o : ProcedureOrigins B f hf P} {p : ProcedureOrigins B f hf Q} {js ks : List ℕ}
    (ho : ProcedureOrder o js) (hp : ProcedureOrder p ks) : ProcedureOrder (ProcedureOrigins.seq B f hf o p) (js++ks) :=
  fun g n h X ↦
    let E := P.run (l'+g) n (h.trans (Nat.add_assoc l l' g)) X
    order_bind E _ _ _ (ho _ _ _ X) (fun z ↦ hp _ _ _ (E.finalState z))

private theorem order_reindex {a' b' l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ}
    {o : ProcedureOrigins B f hf P} {js : List ℕ} (ho : ProcedureOrder o js)
    {ha : a=a'} {hb : b=b'} {hl : l=l'} {hd : d=d'} {hμ : μ=ν} :
    ProcedureOrder (ProcedureOrigins.reindex B f hf o (ha := ha) (hb := hb) (hl := hl) (hd := hd) (hμ := hμ)) js := by
  subst a' b' l' d' ν; exact ho

variable (B f hf)

private theorem order_shrink (i : Fin S.steps) : ProcedureOrder (shrinkOrigins B f hf i) [i.val] := by
  intro g n h X; subst n
  exact ⟨[],rfl,fun _ ↦ rfl⟩

private theorem order_refresh : ProcedureOrder (refreshOrigins B f hf) [S.steps] := by
  intro g n h X; subst n
  exact ⟨[],rfl,fun _ ↦ rfl⟩

private theorem order_prefix (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureOrder (prefixOrigins B f hf j hj) (List.range j) := by
  induction j with
  | zero => rw [prefixOrigins]; exact order_reindex (order_id _)
  | succ j ih =>
    rw [prefixOrigins,List.range_succ]
    exact order_reindex (order_seq (ih _) (order_reindex (order_shrink B f hf ⟨j,hj⟩)))

private theorem order_block : ProcedureOrder (blockOrigins B f hf) (List.range (S.steps+1)) := by
  rw [List.range_succ]
  exact order_reindex (order_seq (order_reindex (order_prefix B f hf S.steps le_rfl)) (order_refresh B f hf))

private theorem order_repeat (g T n : ℕ) (h : n=T*S.laneBits+g) (X : State (S.degreeExponent 0) n) :
    OrderMatches _ (repeatOrigins B f hf g T n h X) (List.replicate T (List.range (S.steps+1))).flatten := by
  induction T generalizing n with
  | zero => exact order_id _ _ _ _ _
  | succ t ih =>
    let E := (B.procedure f hf).run (t*S.laneBits+g) n (by rw [h,Nat.succ_mul]; omega) X
    exact order_bind E _ _ _ (order_block B f hf _ _ _ X) (fun z ↦ ih _ rfl (E.finalState z))

private theorem collect_ordinals {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses f) (r : ExecutionReaders E W) (o : PassOrigins B f hf E) {js : List ℕ}
    (ho : OrderMatches E o js) (z : E.Choices) :
    (collectLevels B f hf E W r o z).map (fun v ↦ v.origin.ordinal) = js := by
  induction E generalizing js with
  | done => exact ho.symm
  | more p tail ih =>
    obtain ⟨t,rfl,ht⟩ := ho
    exact congrArg (o.1.ordinal :: ·) (ih z.1 (W.2 z.1) (r.2 z.1) (o.2 z.1) (ht z.1) z.2)

/-- On every branch, the exact chronological kernel sequence is the fixed
calendar block repeated the prescribed number of times. -/
theorem executeLevels_order {n : ℕ} (T : ℕ) (h : T*S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) :
    (executeLevels B f hf T h X z).map (fun v ↦ v.origin.ordinal) =
      (List.replicate T (List.range (S.steps+1))).flatten :=
  collect_ordinals B f hf _ _ _ _ (order_repeat B f hf _ T n (Nat.add_sub_of_le h).symm X) z

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairVertexLevelSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The level locator on the selected compression branch

Each block has one shrinking pass at each index, followed by its refresh.
The locator returns the ordinal of the pass producing the popped row. Its
remainder within the block selects the degree of the actual kernel reader.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.VertexLevel

open BurstRAM BurstRAM.PrivateRAM CompressorRecords Compression LocalHistory CursorNetwork
open TraversalRoles TraversalRows NodeArguments.ChildScan
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable {lanes : ℕ} (T : ℕ) (hT : T * S.laneBits ≤ lanes) (X : State (S.degreeExponent 0) lanes)
variable (z : (B.execute f hf T hT X).Choices)
local notation "passes" => executeLevels B f hf T hT X z

/-- Every block contributes exactly its shrinking passes and one refresh. -/
theorem selected_pass_count : (passes).length = T * (S.steps + 1) := by
  simpa [List.length_flatten] using congrArg List.length (executeLevels_order B f hf T hT X z)

end PairSimulation.VertexLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_GridProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the full Beneš table from the volume and the formula -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication IntegerMultiplication.Code
open IntegerMultiplication.Staff IntegerMultiplication.Strip IntegerMultiplication.Carry
open NearSquareRoot NearSquareRoot.Benes FormulaRanks DyadicBudget
open scoped Classical
noncomputable section

private theorem allFields_eq (d h : ℕ) (fit : 2^d ≤ 2*h) :
    allFields (tally d,tally h) =
      (List.ofFn (VPVNP.RAMSerialization.wordBits d)).map List.ofFn := by
  simp only [allFields,CRTTable.padded,tally_length,min_eq_left fit,Iter.lined,List.map_ofFn,Function.comp_def]
  exact congrArg List.ofFn (funext (field_eq d))

attribute [local irreducible] rows filledTable allFields capHint siteWidth widthWithPorts

set_option maxHeartbeats 1200000 in
theorem prepare_represents {n b N : ℕ} (hb : 0 < b) (hN : 1 < N) (F : SAT.CNF (Fin n))
    (wd : SAT.WidthAtMost 3 F) (fit : Fintype.card (Site F) ≤ 2^(b*index b N)) :
    RawRepresents (exchange F fit wd)
      (prepare b (tally N,tally n,(Encoding.cnfNumbers F).map encodeKey)) := by
  let k := b*index b N
  have bound := (grid_cover hb hN).2
  have cap : 2^(k+2) ≤ 2*(2^(b+2)*(N+1)) := by
    dsimp [k]
    rw [pow_add,pow_add]
    norm_num
    nlinarith
  simp only [prepare,siteWidth,capHint,tally_length,widthWithPorts,← tally_succ]
  change RawRepresents _ (filledTable (rows (tally k,_,_),allFields (tally (k+2),tally (2^(b+2)*(N+1)))))
  obtain ⟨es,all,h⟩ := rows_eq F wd fit
  rw [h,allFields_eq (k+2) _ cap]
  let num := VPVNP.RAMSerialization.wordBits (k+2)
  exact filledTable_represents F fit wd es all (List.ofFn num) (List.nodup_ofFn.mpr num.injective)
    (fun x => List.mem_ofFn.mpr (num.surjective x))

theorem prepare_at_width {n b N k : ℕ} (hb : 0 < b) (hN : 1 < N) (hk : k = b*index b N)
    (F : SAT.CNF (Fin n)) (wd : SAT.WidthAtMost 3 F) (fit : Fintype.card (Site F) ≤ 2^k) :
    RawRepresents (exchange F fit wd) (prepare b (tally N,tally n,(Encoding.cnfNumbers F).map encodeKey)) := by
  subst k
  exact prepare_represents hb hN F wd fit

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial-time tape reader for nested binary frames -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

open IntegerMultiplication Code Algorithms.SubexponentialSAT Encoding

private theorem walk_append (xs ys : Word) (s : State) : walk (xs++ys) s = walk ys (walk xs s) :=
  List.foldl_append

private theorem frame_complete (bits : Word) (rs : List Word) (cur tail : Word) :
    walk (frame bits) ((true,false),rs,cur,tail) = ((false,false),rs++[cur++bits],[],tail) := by
  induction bits generalizing cur with
  | nil => simp [walk,step]
  | cons b bs ih =>
    change walk (frame bs) ((true,false),rs,cur++[b],tail) = _
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (cur++[b])

private theorem list_complete (rs done : List Word) (tail : Word) :
    walk (ProgramEncoding.encodeRecords rs) ((false,false),done,[],tail) =
      ((false,true),done++rs,[],tail) := by
  induction rs generalizing done with
  | nil => simp [ProgramEncoding.encodeRecords,encodeList,walk,step]
  | cons b bs ih =>
    change walk (frame b++ProgramEncoding.encodeRecords bs) ((true,false),done,[],tail) = _
    rw [walk_append,frame_complete,List.nil_append,ih,List.append_assoc,List.singleton_append]

private theorem tail_complete (xs : Word) (rs : List Word) (cur tail : Word) :
    walk xs ((false,true),rs,cur,tail) = ((false,true),rs,cur,tail++xs) := by
  induction xs generalizing tail with
  | nil => simp [walk]
  | cons b bs ih =>
    change walk bs ((false,true),rs,cur,tail++[b]) = _
    simpa only [List.append_assoc,List.singleton_append] using ih (tail++[b])

theorem read_records (records : List Word) (tail : Word) :
    read (ProgramEncoding.encodeRecords records ++ tail) = (true,records,tail) := by
  simp [read,base,walk_append,list_complete,tail_complete]

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameDecoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness and zero-padding checks for the physical history reader -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

open IntegerMultiplication.Code Algorithms.SubexponentialSAT Encoding
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (State)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (base)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (step)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (walk)

private theorem zeros_iff (bits : Word) : zeros bits = true ↔ bits = List.replicate bits.length false := by
  induction bits with
  | nil => simp [zeros]
  | cons b bs ih => cases b <;> simp_all [zeros,List.replicate_succ]

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReaderEnumeration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic enumeration of the compressor's self-delimiting choices

Parse each fixed-length candidate once and accept only zero padding. This
gives a streaming sum even when valid codes have different lengths. The
canonical-padding check prevents repeated contributions to an exact count.
-/

namespace OAI.Computability.MultitapeWeakETH.ReaderEnumeration

open VPVNP.CompressorRecords Finset
variable {J R : Type} (parser : ChoiceReader J)

theorem decode_iff {bits : List Bool} {j : J} :
    decode parser bits = some j ↔ (parser.encode j).length ≤ bits.length ∧
      bits = padded parser bits.length j := by
  unfold decode
  cases h : parser.read bits with
  | none =>
    simp only [Option.bind_none,reduceCtorEq,false_iff,not_and]
    intro _ eq
    have parse := (parser.read_iff bits j _).mpr eq
    rw [h] at parse
    contradiction
  | some pair =>
    obtain ⟨i,tail⟩ := pair
    have eq := (parser.read_iff _ _ _).mp h
    have len := congrArg List.length eq
    rw [List.length_append] at len
    constructor
    · intro ok
      simp only [Option.bind_some] at ok
      split at ok
      · rename_i zeros
        obtain rfl := Option.some.inj ok
        refine ⟨by omega,?_⟩
        unfold padded
        rw [show bits.length-(parser.encode i).length = tail.length by omega]
        exact eq.trans (congrArg (parser.encode i ++ ·) zeros)
      · contradiction
    · rintro ⟨_,matchBits⟩
      have read := (parser.read_iff bits j _).mpr matchBits
      rw [h] at read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      simp

end OAI.Computability.MultitapeWeakETH.ReaderEnumeration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DescriptorReplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded binary enumeration of the compiled sparse graph histories -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords CursorBounds DyadicBudget Filter
open ScheduledTrace DescriptorSpace PairSimulation.LocalHistory PairSimulation.TraversalRoles PairSimulation.TraversalRows
open FactorizedCompression
open scoped Classical Fin.CommRing
noncomputable section

variable {k R V : Type} [Field k] [CommRing R] [AddCommMonoid V] {S : BlockSchedule k} (B : S.Templates)

private theorem index_tends {b : ℕ} (hb : 0 < b) : Tendsto (index b) atTop atTop := by
  apply tendsto_atTop.2
  intro q
  filter_upwards [eventually_ge_atTop ((2^b)^q+1)] with N h
  exact ((Nat.lt_clog_iff_pow_lt (Nat.one_lt_two_pow hb.ne')).mpr (by omega : (2^b)^q < N)).le

attribute [local irreducible] BlockProgram.script BlockProgram.layout BlockClock.small

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalPrefix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing final arc offsets and total bit width

The terminal prefix worker reads the final state's outgoing widths in physical
base, lane and slot order. The running total before each arc is precisely the
offset expected by the endpoint reader. The accumulator after the last arc
holds the exclusive end of the shared bit array, relative to its base.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TerminalPrefix

open BurstRAM BurstRAM.PrivateRAM CompressorRecords Compression LocalHistory PrimedStackRAM
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (actualWidth)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (scanWidth)

variable {a g w : ℕ}

private theorem take_sum {n : ℕ} (values : Fin n → ℕ) (j : Fin n) :
    ((List.ofFn values).take j.val).sum = EndpointBits.offset values j := by
  have h : (List.ofFn values).take j.val =
      List.ofFn (fun i : Fin j.val => values (i.castLE j.isLt.le)) := by
    apply List.ext_getElem
    · simp [j.isLt.le]
    · intro i hi hi'
      simp
  rw [h, List.sum_ofFn, EndpointBits.offset]

end PairSimulation.TerminalPrefix

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalGatherGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Terminal site arguments from the shared final-arc array

The physical source of each outgoing field is its own port. Incoming fields
follow the actual inverse slot permutation. Both copies of a loop therefore
use the same shared payload, at their separate positions in the root argument.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TerminalGatherGeometry

open BurstRAM BurstRAM.PrivateRAM Compression CompressorRecords LocalHistory
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (actualWidth)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (payloadBits)

variable {a g w : ℕ} (X : State a g)

theorem slot_width (v : X.network.Site) (dir : Bool) (j : Fin (2 ^ a)) :
    TerminalPrefix.width X (number X (arc X v dir j)) = X.halfWidth v dir j := by
  rw [scan_width]
  cases dir <;> rfl

private theorem transportedBit {s t : ℕ} (h : s = t) (z : Fin t → Bool) (i : Fin s) :
    ((congrArg (fun n ↦ (Fin t → Bool) ≃ (Fin n → Bool)) h).mpr (Equiv.refl _)) z i =
      z (Fin.cast h i) := by
  cases h
  rfl

private theorem payload_bit (f : Fin (∑ i, TerminalPrefix.width X i) → Bool)
    (e : X.network.Edge) (i : Fin (actualWidth X e)) :
    payload X f e i = f (FinalBits.index (TerminalPrefix.width X) (number X e)
      (Fin.cast (scan_width X e).symm i)) := by
  let j := Fin.cast (scan_width X e).symm i
  have hs := FinalBits.payloads_bit (TerminalPrefix.width X) X.network (number X) (payloadBits X) f e j
  exact (transportedBit (scan_width X e) (payload X f e) j).symm.trans hs

end PairSimulation.TerminalGatherGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gathering the two ends of the terminal wires from a shared assignment -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression PairSimulation TerminalGatherGeometry
open _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix (take_sum)
open _root_.OAI.Computability.VPVNP.PairSimulation.TerminalGatherGeometry (payload_bit)
noncomputable section

theorem slice_widths {a g : ℕ} (X : State a g) (i : Fin (TerminalPrefix.arcCount X))
    (bits : Bits.Word) :
    slice ((widths X,bits),tally i.val) =
      (bits.drop (EndpointBits.offset (TerminalPrefix.width X) i)).take (TerminalPrefix.width X i) := by
  have start : ((widths X).take i.val).flatten.length = EndpointBits.offset (TerminalPrefix.width X) i := by
    rw [List.length_flatten,List.map_take]
    simp only [widths,List.map_ofFn,Function.comp_def,tally_length,take_sum]
  simp [slice,widths,cutLists,Iter.entry,tally_length] at *
  exact congrArg (fun n => (bits.drop n).take _) start

theorem slice_field {a g : ℕ} (X : State a g) (v : X.network.Site) (b : Bool) (j : Fin (2^a))
    (f : Fin (∑ i, TerminalPrefix.width X i) → Bool) :
    slice ((widths X,List.ofFn f),tally (number X (arc X v b j)).val) =
      List.ofFn (NodeArguments.fieldBits X v (half X f v) b j) := by
  let e := number X (arc X v b j)
  let w := TerminalPrefix.width X
  have eq : w e = X.halfWidth v b j := slot_width X v b j
  have fit := EndpointBits.arc_fits w e
  rw [slice_widths]
  change ((List.ofFn f).drop (EndpointBits.offset w e)).take (w e) = _
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    exact (Nat.min_eq_left (by omega : w e ≤ (∑ i,w i)-EndpointBits.offset w e)).trans eq
  · intro k _ hk
    have h : k < X.halfWidth v b j := by simpa only [List.length_ofFn] using hk
    let idx := FinalBits.index w e (Fin.cast eq.symm ⟨k,h⟩)
    have loc : EndpointBits.offset w e + k = idx.val := (FinalBits.index_val w e (Fin.cast eq.symm ⟨k,h⟩)).symm
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    have addr : (⟨EndpointBits.offset w e+k,by omega⟩ : Fin (∑ i,w i)) = idx := Fin.ext loc
    rw [addr]
    cases b with
    | false => exact (payload_bit X f (v,j) ⟨k,h⟩).symm
    | true => exact (payload_bit X f (X.slots.actualGraph.target.symm (v,j)) ⟨k,h⟩).symm

theorem gather_eq {a g : ℕ} (X : State a g) (v : X.network.Site)
    (f : Fin (∑ i, TerminalPrefix.width X i) → Bool) :
    gather ((widths X,List.ofFn f),edges X v false ++ edges X v true) =
      NodeArguments.packed X v (half X f v) := by
  simp [gather,edges,List.map_ofFn,Function.comp_def,slice_field,NodeArguments.packed,NodeArguments.fields]

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the actual endpoint slots of a terminal vertex -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation
open TerminalGatherGeometry LocalHistory
noncomputable section

theorem slots_eq {a g : ℕ} (X : State a g) (v : X.network.Site) :
    slots ((tally (firstSlot X v),tally (2^a)),inverse X) = edges X v false ++ edges X v true := by
  have pos (j : Fin (2^a)) : firstSlot X v + j.val = (number X (v,j)).val := by
    change _ * _ + _ = j.val + 2^a * ((siteOrder X).entries.symm v).val
    ring
  have out : ((Iter.lineup (tally (2^a))).map fun j => tally (firstSlot X v) ++ j) = edges X v false := by
    simp [Iter.lined,List.map_ofFn,Function.comp_def,Strip.Dims.mergeTally,pos,edges,arc]
  simp only [slots,out]
  congr 1
  simp [edges,List.map_ofFn,Function.comp_def,arc,inverse,Iter.entry,number]
  funext j
  exact congrArg (fun e : X.network.Edge => tally (number X (X.slots.actualGraph.target.symm e)).val)
    ((edgeOrder X).entries.apply_symm_apply (v,j))

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SiteCheck
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Boolean checks at variable slots and clause sites -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code Carry FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (tail)

private theorem check_slot (ls : List Row) :
    check (true,ls) = true ↔ ∃ b : Bool, ∀ r ∈ ls, r.1=b := by
  simp only [check,Bool.cond_true,Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true]
  cases e : ls.any Prod.fst <;> cases f : ls.any (fun r : Row => !r.1) <;>
    simp_all [List.any_eq_false,List.any_eq_true,Bool.exists_bool]
  grind

private theorem check_clause (ls : List Row) :
    check (false,ls) = true ↔ ∃ r ∈ ls, r.1=r.2 := by simp [check]

variable {n : ℕ} (F : SAT.CNF (Fin n))

private theorem sign_literal (p : Occ F) : sign (encodeKey (endKey F (.inr (.inr p)))) = p.2.val.positive := by
  change (!(half (tally (Encoding.literalCode p.2.val+1))).2) = _
  rw [half_v,tally_length]
  cases b : p.2.val.positive <;> simp [parity,Encoding.literalCode,b,Nat.add_mod]

/-- The cyclic equality checks use every incident endpoint. A self-loop
gives two independent inputs to the test. -/
private theorem uniform_slot (s : Slot F) (bits : End F → Bool) :
    (∃ b : Bool, ∀ e, host F e=.inl s → bits e=b) ↔ localOK F (.inl s) (halfAt F bits (.inl s)) := by
  constructor
  · rintro ⟨b,all⟩
    have same := all (.inl (.inl s)) rfl
    constructor
    · intro t h
      exact (all (.inr (.inl t)) (congrArg Sum.inl h.symm)).trans same.symm
    · intro p h
      exact (all (.inl (.inr p)) (congrArg Sum.inl h.symm)).trans same.symm
  · intro ok
    refine ⟨bits (.inl (.inl s)),?_⟩
    rintro ((t|p)|(t|p)) h
    · exact congrArg (fun t => bits (.inl (.inl t))) (Sum.inl.inj h)
    · exact ok.2 p (Sum.inl.inj h).symm
    · exact ok.1 t (Sum.inl.inj h).symm
    · contradiction

/-- A clause succeeds precisely when an incident input equals its polarity,
including the case of a clause with no literals. -/
private theorem satisfied_clause (c : ↥F) (bits : End F → Bool) :
    (∃ e, host F e=.inr c ∧ bits e=sign (encodeKey (endKey F e))) ↔
    localOK F (.inr c) (halfAt F bits (.inr c)) := by
  constructor
  · rintro ⟨((s|p)|(s|⟨cc,l⟩)),h,hit⟩ <;> try contradiction
    obtain rfl := Sum.inr.inj h
    exact ⟨l,hit.trans (sign_literal F _)⟩
  · rintro ⟨l,hit⟩
    exact ⟨.inr (.inr ⟨c,l⟩),rfl,hit.trans (sign_literal F ⟨c,l⟩).symm⟩

/-- The Boolean record test agrees with the formula tensor on the observed
endpoints. Only the membership of the rows matters. -/
theorem check_eq (v : Site F) (bits : End F → Bool) (rows : List Row)
    (listed : ∀ r, r∈rows ↔ ∃ e, host F e=v ∧ (bits e,sign (encodeKey (endKey F e)))=r) :
    check (left (encodeKey (siteKey F v)),rows) = true ↔ localOK F v (halfAt F bits v) := by
  cases v with
  | inl s =>
    change check (true,rows) = true ↔ _
    rw [check_slot,← uniform_slot]
    constructor
    · rintro ⟨b,all⟩
      exact ⟨b,fun e he => all _ ((listed _).mpr ⟨e,he,rfl⟩)⟩
    · rintro ⟨b,all⟩
      refine ⟨b,fun r hr => ?_⟩
      obtain ⟨e,he,rfl⟩ := (listed r).mp hr
      exact all e he
  | inr c =>
    change check (false,rows) = true ↔ _
    rw [check_clause,← satisfied_clause]
    constructor
    · rintro ⟨r,hr,eq⟩
      obtain ⟨e,he,rfl⟩ := (listed r).mp hr
      exact ⟨e,he,eq⟩
    · rintro ⟨e,he,eq⟩
      exact ⟨_,(listed _).mpr ⟨e,he,rfl⟩,eq⟩

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SyntaxSort
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time sorting of the raw leaf's clauses and literals -/

namespace OAI.Computability.MultitapeWeakETH.SyntaxSort

open IntegerMultiplication.Code
open scoped List

variable {X : Type} (lt : X × X → Bool)

private theorem splice_perm (xs : List X) (x : X) : splice lt xs x ~ x::xs :=
  List.perm_middle.trans ((List.filter_append_perm (fun y => lt (y,x)) xs).cons x)

private theorem fold_perm (xs acc : List X) : xs.foldl (splice lt) acc ~ acc++xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    exact (ih (splice lt acc x)).trans (((splice_perm lt acc x).append_right xs).trans List.perm_middle.symm)

variable {A : Type} [LinearOrder A]

private theorem insert_sorted {xs : List A} (h : xs.Pairwise (·≤·)) (x : A) :
    (insertNum xs x).Pairwise (·≤·) := by
  unfold insertNum splice
  apply List.pairwise_append.mpr
  refine ⟨h.filter _,List.pairwise_cons.mpr ⟨?_,h.filter _⟩,?_⟩
  · intro y hy
    simpa using (List.mem_filter.mp hy).2
  · intro y hy z hz
    have low : y < x := of_decide_eq_true (List.mem_filter.mp hy).2
    rcases List.mem_cons.mp hz with rfl | hz
    · exact low.le
    · exact low.le.trans (by simpa using (List.mem_filter.mp hz).2)

private theorem num_sort (xs : List A) (nodup : xs.Nodup) :
    xs.foldl insertNum [] = xs.toFinset.sort (·≤·) := by
  have order (ys acc : List A) (h : acc.Pairwise (·≤·)) : (ys.foldl insertNum acc).Pairwise (·≤·) := by
    induction ys generalizing acc with
    | nil => exact h
    | cons y ys ih => exact ih _ (insert_sorted h y)
  have p : xs.foldl insertNum [] ~ xs := by
    change xs.foldl (splice (fun q : A×A => decide (q.1<q.2))) [] ~ xs
    simpa only [List.nil_append] using fold_perm (fun q : A×A => decide (q.1<q.2)) xs []
  have e := (List.toFinset_sort (r:=(·≤·)) (p.nodup_iff.mpr nodup)).mpr (order xs [] .nil)
  have same : (xs.foldl insertNum []).toFinset = xs.toFinset := by
    ext a
    simpa only [List.mem_toFinset] using p.mem_iff (a := a)
  rw [same] at e
  exact e.symm

/-- Correctness only needs the comparison to agree on this input's keys.
At width three the comparison may stop after three literal codes. -/
theorem arrange_map (enc : A → X) (ok : A → Prop) (cmp : ∀ a b, ok a → ok b → lt (enc a,enc b)=decide (a<b))
    (xs : List A) (all : ∀ a ∈ xs, ok a) (nodup : xs.Nodup) :
    arrange lt (xs.map enc) = (xs.toFinset.sort (·≤·)).map enc := by
  have insert (acc : List A) (x : A) (hx : ok x) (ha : ∀ a ∈ acc, ok a) :
      splice lt (acc.map enc) (enc x) = (insertNum acc x).map enc := by
    unfold splice insertNum
    simp only [splice,List.map_append,List.map_cons,List.filter_map]
    have left : acc.filter ((fun y => lt (y,enc x)) ∘ enc) =
        acc.filter (fun y => decide (y<x)) :=
      List.filter_congr fun y hy => cmp y x (ha y hy) hx
    have right : acc.filter ((fun y => !(lt (y,enc x))) ∘ enc) =
        acc.filter (fun y => !(decide (y<x))) :=
      List.filter_congr fun y hy => congrArg Bool.not (cmp y x (ha y hy) hx)
    rw [left,right]
  have go (ys acc : List A) (hy : ∀ a ∈ ys, ok a) (ha : ∀ a ∈ acc, ok a) :
      (ys.map enc).foldl (splice lt) (acc.map enc) = (ys.foldl insertNum acc).map enc := by
    induction ys generalizing acc with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,List.foldl_cons,insert acc y (hy y List.mem_cons_self) ha]
      refine ih _ (fun _ h => hy _ (List.mem_cons_of_mem _ h)) ?_
      intro q h
      rcases List.mem_cons.mp ((splice_perm _ acc y).mem_iff.mp h) with rfl|h
      · exact hy _ List.mem_cons_self
      · exact ha _ h
  exact (go xs [] all (by simp)).trans (congrArg (List.map enc) (num_sort xs nodup))

end OAI.Computability.MultitapeWeakETH.SyntaxSort
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_VisitedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Passive absolute-coordinate instrumentation for the primitive machine.
The interval on every tape includes its initial input cells and every visited
head coordinate. The instrumentation never changes a primitive transition. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

open OAI.Algorithms.SubexponentialSAT.Computation
open scoped BigOperators

@[simp] theorem LocatedCfg.monitor_config {machine : PrimitiveMachine}
    (c : LocatedCfg machine) (config : machine.Cfg) :
    (c.monitor config).config = config := by
  cases hs : c.config.state with
  | inl answer => simp [LocatedCfg.monitor, hs]
  | inr q =>
      cases ht : machine.transition q (c.config.tapes (machine.scan q)).head with
      | inl answer => simp [LocatedCfg.monitor, hs, ht]
      | inr result =>
          obtain ⟨next, action⟩ := result
          simp [LocatedCfg.monitor, hs, ht]


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LeafSyntax
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the sparse traversal's retained formula into grid input -/

namespace OAI.Computability.MultitapeWeakETH.LeafSyntax

open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open IntegerMultiplication.Code Encoding FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks (cmp)
open _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks (cmp_encode)

private theorem records_encode {X : Type} (enc : X → Word) (xs : List X) :
    records (encodeList enc xs) = xs.map enc := by
  have eq : encodeList enc xs = ProgramEncoding.encodeRecords (xs.map enc) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ProgramEncoding.encodeRecords,encodeList,ih]
  simpa [records,eq] using congrArg (fun s => s.2.1) (FrameProgram.read_records (xs.map enc) [])

private theorem clause_eq {n : ℕ} (C : List (SAT.Literal (Fin n))) (hn : C.Nodup) :
    clause (encodeList encodeNat (C.map literalCode)) = encodeKey (clauseNumbers (ExecCNF.clauseSet C)) := by
  let tag := fun a : ℕ => tally (a+1)
  have tags (a : ℕ) : ruler (encodeNat a) = tag a := by
    rw [← recover_tally (ruler _),ruler_length,length_encodeNat]
  have ordered := SyntaxSort.arrange_map Iter.small tag (fun _ => True)
    (fun a b _ _ => by simp [Iter.small,tag]) (C.map literalCode) (by simp) (hn.map literalCode_injective)
  have same : (C.map literalCode).toFinset = (ExecCNF.clauseSet C).image literalCode := by
    ext a
    simp [ExecCNF.clauseSet]
  unfold clause
  rw [records_encode,List.map_map]
  simpa only [Function.comp_def,tags,same,encodeKey,clauseNumbers] using ordered

theorem body_eq {n : ℕ} (F : RawCNF n) (valid : Valid 3 F) :
    body (SparseCountProgram.encodeBody F) = (cnfNumbers (ExecCNF.formulaSet F)).map encodeKey := by
  let keys := (F.map ExecCNF.clauseSet).map clauseNumbers
  have lengths : ∀ k ∈ keys, k.length ≤ 3 := by
    intro k hk
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hk
    obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp hC
    simpa [ExecCNF.clauseSet,List.toFinset_card_of_nodup (valid.literal_nodup _ hr)] using valid.width raw hr
  have ordered := SyntaxSort.arrange_map (cmp 3) encodeKey (fun k => k.length ≤ 3)
    (fun a b ha hb => by rw [cmp_encode 3 a b ha hb]; by_cases h : a < b <;> simp [h])
    keys lengths (valid.clause_nodup.map clauseNumbers_injective)
  have eq : ((records (SparseCountProgram.encodeBody F)).map clause) = keys.map encodeKey := by
    simp only [SparseCountProgram.encodeBody,records_encode,keys,List.map_map,Function.comp_def]
    exact List.map_congr_left fun C hC => clause_eq C (valid.literal_nodup _ hC)
  unfold body cnfNumbers
  rw [eq,ordered]
  apply congrArg (fun s : Finset (List ℕ) => (s.sort (· ≤ ·)).map encodeKey)
  ext k
  simp [keys,ExecCNF.formulaSet]

end OAI.Computability.MultitapeWeakETH.LeafSyntax
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lane and offset lookup in the packed formula endpoint addresses -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open IntegerMultiplication Code VPVNP Compression NearSquareRoot.Benes PackedSwitches
open TerminalWords NativeGrid

theorem laneBytes_injective {g : ℕ} : Function.Injective (laneBytes (g:=g)) := by
  intro x y h
  have e := List.ofFn_injective h
  exact funext fun i => finTwoEquiv.injective (congrFun e i)

theorem bytes_addressAt {g l : ℕ} (v : BitWord g) (s : Fin (2^l)) :
    List.ofFn (addressAt v s) = laneBytes v ++ BurstRAM.wordBits s := by
  change List.ofFn (Fin.append _ _) = _
  rw [List.ofFn_fin_append]
  rfl

theorem address_halves {g l : ℕ} (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
    cutLists (tally g,List.ofFn x) = (laneBytes (lane x),BurstRAM.wordBits ((packed g l x).2)) := by
  have e : addressAt (lane x) ((packed g l x).2) = x := (packed g l).symm_apply_apply x
  have bytes := (congrArg List.ofFn e).symm.trans (bytes_addressAt ..)
  have len : (laneBytes (lane x)).length=g := List.length_ofFn
  have cut (xs ys : Bits.Word) : cutLists (tally xs.length,xs++ys) = (xs,ys) := by simp [cutLists]
  rw [bytes]
  exact (congrArg (fun k => cutLists (tally k,laneBytes (lane x) ++ BurstRAM.wordBits ((packed g l x).2))) len.symm).trans (cut ..)

theorem atOffset_eq {g l : ℕ} (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) (bank : Fin (2^l) → Bool) :
    atOffset ((tally g,List.ofFn x),List.ofFn bank) = bank ((packed g l x).2) := by
  rw [atOffset,address_halves]
  simp only [capped,value_native,ruler_length,List.length_ofFn,
    Nat.min_eq_left (packed g l x).2.isLt.le,Iter.entry]

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SiteRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the endpoint observations of a formula site -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code FormulaRanks SyntaxProgram
open VPVNP NearSquareRoot.Benes
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (formulaContext)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (atOwner)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (local_ends)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
noncomputable section

variable {n g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r)) (wd : SAT.WidthAtMost 3 F)
    (input output : Fin (2^(r+2)) → Bool)

private theorem row_eq (e : End F) :
    row ((formulaContext (g+r) F,obs (g:=g) input output),encodeKey (endKey F e)) =
      (portBit F fit wd input output e,sign (encodeKey (endKey F e))) := by
  refine Prod.ext ?_ rfl
  simp only [row,address_eq F wd fit]
  cases e with
  | inl e => exact atOffset_eq (g:=g) (l:=r+2) (addresses F fit wd (.inl e)) input
  | inr e => exact atOffset_eq (g:=g) (l:=r+2) (addresses F fit wd (.inr e)) output

/-- Every local row comes from an actual incident end, and all ends
of this site are present, including separate incidences of the same wire. -/
theorem atSite_eq (v : Site F) :
    atSite ((formulaContext (g+r) F,obs (g:=g) input output),encodeKey (siteKey F v)) = true ↔
      localOK F v (halfAt F (portBit F fit wd input output) v) := by
  unfold atSite
  apply check_eq
  intro val
  obtain ⟨xs,_,mem,repr⟩ := local_ends F wd v
  let ctx := formulaContext (g+r) F
  have loc : selectWith atOwner ((ctx.2.1,encodeKey (siteKey F v)),ctx.2.2.2) = xs.map encodeKey := by
    simpa only [ctx,formulaContext,context,slot_encode,ends_encode] using repr
  rw [loc]
  simp only [List.mem_map]
  constructor
  · rintro ⟨key,⟨ns,hn,rfl⟩,eq⟩
    obtain ⟨⟨e,he⟩,rfl⟩ := (mem _).mp hn
    exact ⟨e,he,(row_eq F fit wd input output e).symm.trans eq⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨_,⟨_,(mem _).mpr ⟨⟨e,he⟩,rfl⟩,rfl⟩,row_eq F fit wd input output e⟩

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneClamp
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checking exactly the unused source bits of a packed formula lane -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code FormulaRanks SyntaxProgram
open NearSquareRoot NearSquareRoot.Benes VPVNP Compression PackedSwitches
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (formulaContext)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
noncomputable section

theorem sourceAddresses_mem {n k : ℕ} (F : SAT.CNF (Fin n)) (wd : SAT.WidthAtMost 3 F)
    (fit : Fintype.card (Site F) ≤ 2^k) (x : Bits.Word) :
    x ∈ sourceAddresses (formulaContext k F) ↔ ∃ e : Wire F, List.ofFn (addresses F fit wd (.inl e))=x := by
  obtain ⟨es,_,all,ids⟩ := typed_list _ _ (end_list F).1 (end_list F).2
  let ctx := formulaContext k F
  have keys : ctx.2.2.2 = es.map (fun e => encodeKey (endKey F e)) := by
    simp only [ctx,formulaContext,context,ends_encode,← ids,List.map_map,Function.comp_def]
  change x ∈ ((ctx.2.2.2.filter left).map (fun e => address (ctx,e))) ↔ _
  rw [keys]
  constructor
  · rintro h
    obtain ⟨key,hk,eq⟩ := List.mem_map.mp h
    obtain ⟨member,source⟩ := List.mem_filter.mp hk
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    cases e with
    | inr e => contradiction
    | inl e => exact ⟨e,(address_eq F wd fit _).symm.trans eq⟩
  · rintro ⟨e,rfl⟩
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨.inl e,all _,rfl⟩,rfl⟩,address_eq F wd fit _⟩

theorem clamped_eq {g l : ℕ} (v : BitWord g) (xs : List Bits.Word) (input : Fin (2^l) → Bool) :
    clamped ((laneBytes v,tally l),xs,List.ofFn input) = true ↔
      ∀ i, List.ofFn (addressAt v i) ∉ xs → input i = false := by
  have line : ruler (List.ofFn input) = tally (2^l) := by
    rw [← recover_tally (ruler _),ruler_length,List.length_ofFn]
  simp only [clamped,line,Iter.lined,List.map_ofFn,Function.comp_def,Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro h i hi
    have q := h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [bytes_addressAt] at hi
    change laneBytes v ++ List.ofFn (RAMSerialization.wordBits l i) ∉ xs at hi
    simpa [bad,Iter.entry,field_eq,hi] using q
  · intro h b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    by_cases member : List.ofFn (addressAt v i) ∈ xs
    · rw [bytes_addressAt] at member
      change laneBytes v ++ List.ofFn (RAMSerialization.wordBits l i) ∈ xs at member
      exact (by simpa [bad,Iter.entry,field_eq] using (fun _ : input i=true => member))
    · simp [bad,Iter.entry,h i member]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneValidator
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial tape computation for the formula layer's local validator -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code FormulaRanks SyntaxProgram
open NearSquareRoot NearSquareRoot.Benes VPVNP Compression PackedSwitches
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (formulaContext)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck (obs)
open scoped Classical
noncomputable section

private theorem siteWord_eq {n k : ℕ} (F : SAT.CNF (Fin n)) (wd : SAT.WidthAtMost 3 F)
    (fit : Fintype.card (Site F) ≤ 2^k) (v : Site F) :
    siteWord (formulaContext k F,encodeKey (siteKey F v)) = List.ofFn (siteCode F fit v) := by
  let id := ordinal (siteKey F) v
  let i : Fin (2^k) := id.castLE fit
  change field (tally k,countKeys 7 _) = List.ofFn (RAMSerialization.wordBits k i)
  rw [← field_eq]
  congr 1
  rw [← recover_tally (countKeys 7 _)]
  exact congrArg (fun j => (tally k,tally j)) (number_site F wd v)

variable {n g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r)) (wd : SAT.WidthAtMost 3 F)
    (v : BitWord g) (input output : Fin (2^(r+2)) → Bool)

private theorem rejected (u : Site F) :
    tested (query F v input output,encodeKey (siteKey F u)) = false ↔
    siteLane F fit u = v → localOK F u (halfAt F (portBit F fit wd input output) u) := by
  have addr := address_halves (g:=g) (l:=r) (siteCode F fit u)
  change ((decide ((cutLists (tally g,siteWord (formulaContext (g+r) F,encodeKey (siteKey F u)))).1=laneBytes v))
    && !atSite ((formulaContext (g+r) F,obs (g:=g) input output),encodeKey (siteKey F u)))=false ↔ _
  rw [siteWord_eq F wd fit,addr]
  simp only [laneBytes_injective.eq_iff,Bool.and_eq_false_imp,decide_eq_true_eq,Bool.not_eq_false']
  exact imp_congr_right fun _ => atSite_eq F fit wd input output u

/-- The physical bit on a single lane gives its actual formula tensor
entry over any nontrivial commutative semiring. -/
theorem validate_eq (R : Type) [CommSemiring R] [Nontrivial R] :
    validator F fit wd R v input output = if validate (query F v input output) then 1 else 0 := by
  let src := Function.Embedding.inl.trans (addresses F fit wd)
  let ok := ∀ i, addressAt (g:=g) (l:=r+2) v i ∉ Set.range src → input i=false
  let checks := ∀ u, siteLane F fit u = v → localOK F u (halfAt F (portBit F fit wd input output) u)
  have clamp : clamped ((laneBytes v,tally (r+2)),sourceAddresses (formulaContext (g+r) F),List.ofFn input)=true ↔ ok := by
    rw [clamped_eq]
    have present (i : Fin (2^(r+2))) : List.ofFn (addressAt v i) ∈ sourceAddresses (formulaContext (g+r) F) ↔
        addressAt v i ∈ Set.range src := by
      rw [sourceAddresses_mem F wd fit]
      simp only [List.ofFn_injective.eq_iff]
      rfl
    simp_rw [present]
    rfl
  have sites_ok : ((query F v input output).1.1.2.2.1.map (fun key => tested (query F v input output,key))).any id = false ↔ checks := by
    obtain ⟨vs,_,all,names⟩ := typed_list _ _ (site_list F).1 (site_list F).2
    have keys : (query F v input output).1.1.2.2.1 = vs.map (fun u => encodeKey (siteKey F u)) := by
      simp only [query,formulaContext,context,sites_encode,← names,List.map_map,Function.comp_def]
    simp only [keys,List.any_eq_false,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,id_eq]
    simp only [all,forall_true_left,Bool.not_eq_true,rejected F fit wd v input output]
    rfl
  have valid : validate (query F v input output)=true ↔ ok ∧ checks := by
    rw [validate,Bool.and_eq_true,Bool.not_eq_true',sites_ok]
    exact and_congr_left fun _ => clamp
  by_cases h : ok
  · rw [validator,ite_eq_left h]
    by_cases c : checks
    · rw [ite_eq_left (valid.mpr ⟨h,c⟩)]
      apply Finset.prod_eq_one
      intro u _
      split <;> rename_i eq
      · exact ite_eq_left (c u eq)
      · rfl
    · rw [ite_eq_right (by simpa only [valid,h,true_and] using c)]
      obtain ⟨u,hu⟩ := not_forall.mp c
      obtain ⟨atLane,fails⟩ := Classical.not_imp.mp hu
      apply Finset.prod_eq_zero (Finset.mem_univ u)
      rw [ite_eq_left atLane]
      exact ite_eq_right fails
  · rw [validator,ite_eq_right h,ite_eq_right (fun hit => h (valid.mp hit).1)]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchBanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Four physical banks in an original switch's half-wire packet -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code VPVNP Compression PairSimulation NearSquareRoot.Benes
noncomputable section

private theorem first_two {D : ℕ} (enough : 2 ≤ D) (rows : Fin D → Bits.Word)
    (empty : ∀ j, 2 ≤ j.val → rows j = []) :
    (List.ofFn rows).flatten = rows ⟨0,by omega⟩ ++ rows ⟨1,by omega⟩ := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le enough
  have e : D = k+2 := by omega
  clear hk
  subst D
  rw [List.ofFn_succ,List.ofFn_succ]
  have nil : (List.ofFn fun j : Fin k => rows j.succ.succ).flatten = [] := by
    apply List.flatten_eq_nil_iff.mpr
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact empty _ (by simp)
  simp only [List.flatten_cons,nil,List.append_nil]
  rfl

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (ha : 2 ≤ 2^a)
variable (v : site m g)
variable (h : (state stages a g l).network.Half v)

private theorem banks_eq (dir : Bool) :
    (NodeArguments.fields (state stages a g l) v h dir).flatten =
      List.ofFn (bank stages ha v h dir false) ++ List.ofFn (bank stages ha v h dir true) := by
  unfold NodeArguments.fields
  rw [first_two ha]
  · congr 1 <;> apply List.ext_getElem
    all_goals simp [fieldWidth,bank,selected] <;> intros <;> rfl
  · intro j hj
    apply List.length_eq_zero_iff.mp
    simp [fieldWidth,Nat.not_lt.mpr hj]

/-- The positional representation supplied by the recursive reader at a leaf. -/
theorem packet_banks : NodeArguments.packed (state stages a g l) v h =
    (List.ofFn (bank stages ha v h false false) ++ List.ofFn (bank stages ha v h false true)) ++
    (List.ofFn (bank stages ha v h true false) ++ List.ofFn (bank stages ha v h true true)) := by
  simp only [NodeArguments.packed,banks_eq stages ha v h]

theorem splitPacket_eq :
    splitPacket (tally (2^l),NodeArguments.packed (state stages a g l) v h) =
    ((List.ofFn (bank stages ha v h false false),List.ofFn (bank stages ha v h false true)),
     (List.ofFn (bank stages ha v h true false),List.ofFn (bank stages ha v h true true))) := by
  rw [packet_banks stages ha]
  have cut (b : Fin (2^l) → Bool) (rest : Bits.Word) :
      cutLists (tally (2^l),List.ofFn b ++ rest) = (List.ofFn b,rest) := by
    simp [cutLists]
  simp only [splitPacket,List.append_assoc,cut]

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchBankReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the selected and discarded bits on a packed switch -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open VPVNP Compression PairSimulation NearSquareRoot.Benes
noncomputable section

private theorem read_congr {E : Type} {P : E → Prop} {width : E → ℕ}
    (f : (e : E) → P e → Fin (width e) → Bool)
    {e e' : E} {p : P e} {p' : P e'} {i : Fin (width e)} {j : Fin (width e')}
    (he : e=e') (hi : i.val=j.val) : f e p i = f e' p' j := by
  subst e'
  rw [Fin.ext hi]

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
variable (v : site m g) (h : (state stages a g l).network.Half v)

private theorem offset_address (v : BitWord g) (i : Fin (2^l)) :
    (packed g l (addressAt v i)).2=i := congrArg Prod.snd ((packed g l).apply_symm_apply (v,i))

theorem emit_bank (i : Fin (2^l)) :
    emit stages t ha v h i =
      bank stages ha v h false (control stages t v.1 (addressAt v.2 i)) i := by
  apply read_congr h.1
  · exact Prod.ext (Prod.ext rfl (lane_addressAt ..)) rfl
  · exact congrArg (fun j : Fin (2^l) => j.val) (offset_address v.2 i)

theorem receive_bank (i : Fin (2^l)) :
    let prev := (finRotate _).symm v.1
    let x := (switchAt stages t prev).symm (addressAt v.2 i)
    receive stages t ha v h i = bank stages ha v h true (control stages t prev x) ((packed g l x).2) := by
  intro prev x
  apply read_congr h.2
  · change edgeAt stages t ha prev x = (state stages a g l).slots.actualGraph.target.symm (v,portAt stages t ha prev x)
    apply ((state stages a g l).slots.actualGraph.target.eq_symm_apply).mpr
    refine Prod.ext ?_ rfl
    change (state stages a g l).network.dst (edgeAt stages t ha prev x) = v
    rw [edgeAt_dst]
    simp only [prev,x,Equiv.apply_symm_apply,lane_addressAt,Prod.mk.eta]
    rfl
  · rfl

private theorem port_ne (b : Bool) : selected ha (!b) ≠ selected ha b := by
  cases b <;> intro eq <;> have contra := congrArg Fin.val eq <;> simp [selected] at contra

private theorem other_port {s : Fin (2^a)} (hs : s.val < 2) (b : Bool) (ne : s ≠ selected ha b) :
    s = selected ha (!b) := by
  cases b with
  | false =>
    have hn : s.val ≠ 0 := fun eq => ne (Fin.ext eq)
    apply Fin.ext
    change s.val = 1
    omega
  | true =>
    have hn : s.val ≠ 1 := fun eq => ne (Fin.ext eq)
    apply Fin.ext
    change s.val = 0
    omega

/-- It suffices to check the opposite slot for every offset in the current lane. -/
theorem clamped_bank :
    Clamped stages t ha v h ↔
      ∀ i : Fin (2^l), bank stages ha v h false (!(control stages t v.1 (addressAt v.2 i))) i = false := by
  constructor
  · intro ok i
    let x := addressAt v.2 i
    let b := control stages t v.1 x
    let s := selected ha (!b)
    have hs : s.val < 2 := by dsimp [s,selected]; split <;> simp
    have eq := ok x (lane_addressAt ..) s hs (port_ne ha b)
    refine Eq.trans ?_ eq
    apply read_congr h.1 (he:=rfl)
    exact (congrArg Fin.val (offset_address ..)).symm
  · intro ok x hx s hs ne
    let i := (packed g l x).2
    have eq : addressAt v.2 i = x := by rw [← hx]; exact (packed g l).symm_apply_apply x
    have ho := other_port ha hs (control stages t v.1 x) ne
    have accepted := ok i
    rw [eq] at accepted
    refine Eq.trans ?_ accepted
    apply read_congr h.1
    · exact Prod.ext rfl ho
    · rfl

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchWord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape lookup of a switch port and its inverse address -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code NearSquareRoot NearSquareRoot.Benes
open CNFNetwork.SiteCheck VPVNP
noncomputable section

private theorem toggle_eq (j : ℕ) (xs : Bits.Word) :
    toggle (tally j,xs) = xs.modify j Bool.not := by
  change xs.take (tally j).length ++ (xs.drop (tally j).length).modifyHead Bool.not = _
  rw [tally_length]
  induction j generalizing xs with
  | zero => cases xs <;> rfl
  | succ j ih => cases xs with
    | nil => rfl
    | cons x xs => simp [ih]

variable {g l : ℕ}
  {t : RawTable}
  {p : Equiv.Perm (_root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l))}
  (repr : RawRepresents p t)
  (side : Bool)
  (j : ℕ)
  (hj : j < g+l)

include repr hj

theorem port_eq (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
    port (key (g+l) t side j,List.ofFn x) = flips t side j x := by
  simp only [port,key,flips,switchBit_generated repr,ite_eq_left hj]

theorem move_eq (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
    move (key (g+l) t side j,List.ofFn x) = List.ofFn ((stagePerm t side j).symm x) := by
  rw [stagePerm_selfInverse,ofFn_stagePerm]
  unfold move
  rw [port_eq repr side j hj]
  change (bif flips t side j x then toggle (tally j,List.ofFn x) else List.ofFn x) =
    (List.ofFn x).modify j (fun b => b ^^ flips t side j x)
  cases e : flips t side j x
  · simp
    exact (List.modify_id j _).symm
  · simp [toggle_eq]

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the two observations and the unused outgoing bit at each switch offset -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code CNFNetwork CNFNetwork.SyntaxProgram CNFNetwork.SiteCheck
open NearSquareRoot.Benes VPVNP Compression
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
variable (v : site m g) (h : (state stages a g l).network.Half v)

private theorem choose_eq (b : Bool) (f : Bool → Fin (2^l) → Bool) :
    chooseBank (b,List.ofFn (f false),List.ofFn (f true)) = List.ofFn (f b) := by cases b <;> rfl

variable {p : Equiv.Perm (_root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l))}
  (repr : RawRepresents p t)
  (bound : ∀ j, (stages j).2 < g+l)

include repr bound

theorem rowAt_eq (i : Fin (2^l)) :
    rowAt (physicalColumn stages t v h,tally i.val) =
      (emit stages t ha v h i,bank stages ha v h false (!(control stages t v.1 (addressAt v.2 i))) i,
        receive stages t ha v h i) := by
  let prev := (finRotate _).symm v.1
  let x := addressAt v.2 i
  let y := (switchAt stages t prev).symm x
  let q := physicalColumn stages t v h
  have addr : addressBytes (q,tally i.val) = List.ofFn x := by
    rw [bytes_addressAt]
    change laneBytes v.2 ++ field (tally l,tally i.val) = _
    rw [field_eq]
    rfl
  have pre : move (q.1.2,List.ofFn x) = List.ofFn y := move_eq repr _ _ (bound prev) x
  have pc (u : Fin (m+2)) (z : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l)) :
      port (key (g+l) t (stages u).1 (stages u).2,List.ofFn z) = control stages t u z :=
    port_eq repr _ _ (bound u) z
  have col : q.2.2 = _ := splitPacket_eq stages ha v h
  change rowAt (q,tally i.val) = _
  simp only [rowAt,addr,pre,col]
  change (Iter.pick false (chooseBank (port (key _ _ _ _,_),_),_),
    Iter.pick false (chooseBank (!(port (key _ _ _ _,_)),_),_),
    atOffset ((tally g,List.ofFn y),chooseBank (port (key _ _ _ _,_),_))) = _
  rw [pc,pc]
  simp only [choose_eq,Iter.entry,atOffset_eq,emit_bank,receive_bank]
  rfl

theorem rows_eq : rows (physicalColumn stages t v h) =
    List.ofFn fun i => (emit stages t ha v h i,bank stages ha v h false (!(control stages t v.1 (addressAt v.2 i))) i,
      receive stages t ha v h i) := by
  have len : ruler (physicalColumn stages t v h).2.2.1.1 = tally (2^l) := by
    rw [← recover_tally (ruler _),ruler_length]
    change tally (splitPacket _).1.1.length = _
    rw [splitPacket_eq stages ha,List.length_ofFn]
  simp only [rows,len,Iter.lined,List.map_ofFn,Function.comp_def,rowAt_eq stages t ha v h repr bound]

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchFactor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.mem_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.cleanLiterals_set _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranch.mem_selected _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_candidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_violatingCandidates _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.count_empty _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.eval_renameLiteral _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_allLiterals _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_appearing _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.mem_pullClause _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.prepareCode_length _root_.OAI.Algorithms.SubexponentialSAT.SubexpFrontend.renameLiteral_negate _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.Sunflower.ofClauses_selected _root_.OAI.Algorithms.SubexponentialSAT.SunflowerBranch.literalMass_singleton _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.length_orderedClauses _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority.mem_orderedClauses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering an original factor's Boolean value from its physical switch rows -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open Algorithms.SubexponentialSAT IntegerMultiplication Code NearSquareRoot NearSquareRoot.Benes
open VPVNP Compression PackedSwitches SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (formulaContext)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck (query)
open scoped Classical
noncomputable section

variable {n m a g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r)) (wd : SAT.WidthAtMost 3 F)
  (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
  (repr : RawRepresents (exchange F fit wd) t) (bound : ∀ i, (stages i).2 < g+(r+2))
  (v : site m g) (h : (state stages a g (r+2)).network.Half v)

include repr bound in
theorem evaluate_eq (R : Type) [CommSemiring R] [Nontrivial R] :
    factors stages t ha (validator F fit wd R) v h =
      if evaluate (physicalInput F stages t v h) then 1 else 0 := by
  let e := emit stages t ha v h
  let i := receive stages t ha v h
  let unused := fun k : Fin (2^(r+2)) => bank stages ha v h false (!(control stages t v.1 (addressAt v.2 k))) k
  have cols : columns (physicalColumn stages t v h) = (List.ofFn e,List.ofFn unused,List.ofFn i) := by
    simp only [columns,rows_eq stages t ha v h repr bound,List.map_ofFn,Function.comp_def]
    rfl
  have clr : (!(List.ofFn unused).any id)=true ↔ Clamped stages t ha v h := by
    rw [clamped_bank]
    simp only [Bool.not_eq_true',List.any_eq_false,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,id_eq,Bool.not_eq_true]
    rfl
  have val := validate_eq F fit wd v.2 e i R
  unfold evaluate
  change factors stages t ha _ v h = if inspect (_,columns (physicalColumn stages t v h)) then 1 else 0
  rw [cols]
  change factors stages t ha _ v h =
    if (!(List.ofFn unused).any id && (bif decide (v.1=0) then validate (query F v.2 e i) else decide (List.ofFn e=List.ofFn i))) then 1 else 0
  simp only [Bool.and_eq_true,clr,List.ofFn_injective.eq_iff]
  by_cases hc : Clamped stages t ha v h
  · by_cases hz : v.1=0
    · simpa [factors,Checks,hc,hz] using val
    · simp [factors,Checks,hc,hz,e,i]
  · simp [factors,Checks,hc]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationLeafCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding a cursor processor from its initial traversal row -/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LeafCoordinates

open CursorNetwork CursorRouting Compression LocalHistory TraversalRows

variable {b l a p : ℕ} {S : Type} [Fintype S]

/-- The compressor encodes its first binary coordinate at the most
significant bit of the integer. -/
theorem index_bit {n : ℕ} (x : BitWord n) (i : Fin n) :
    (bitWordFinEquiv n x).val.testBit i.val = finTwoEquiv (x i.rev) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [bitWordFinEquiv_val, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (bitWordFinEquiv n (Fin.tail x)).isLt]
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last,Nat.lt_irrefl,↓reduceIte,Nat.sub_self,Fin.rev_last]
      generalize x 0 = bit
      fin_cases bit <;> decide
    | cast i =>
      simpa [i.isLt,Fin.rev_castSucc,Fin.tail] using ih (Fin.tail x) i

end PairSimulation.LeafCoordinates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding the stage, side, and lane of an original traversal row -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open IntegerMultiplication Code NearSquareRoot.Benes VPVNP Compression PackedSwitches
open SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence (stages_axis)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence (stage_prev)

private theorem tail_length (s : Tally) : (tail s).length = s.length-1 := by cases s <;> rfl

private theorem last_eq (d : ℕ) : lastIndex (tally d) = tally (2*d-1) := by
  rw [← recover_tally (lastIndex _)]
  simp only [lastIndex,tail_length,List.length_append,tally_length,two_mul]

theorem sideAxis_eq {d : ℕ} (hd : 1 ≤ d) (i : Fin (2*d-2+2)) :
    sideAxis (tally d,tally i.val) = ((stages d hd i).1,tally (stages d hd i).2) := by
  have side : (stages d hd i).1 = decide (d ≤ i.val) := by
    simp only [stages,executionOrder,List.getElem_append,List.length_map,List.length_range]
    split <;> rename_i h <;> simp [h]
    omega
  simp only [sideAxis,Iter.small,Prod.swap,tally_length,stages_axis,InitialIncidence.axis,side]
  by_cases lt : i.val < d
  · simp [lt,Nat.not_le.mpr lt]
  · simp only [lt,decide_false,Bool.cond_false,ite_false, if_false,Nat.le_of_not_gt lt,decide_true,last_eq,cutLists,tally_length]
    rw [← recover_tally ((tally (2*d-1)).drop i.val)]
    simp

theorem prevIndex_eq {d : ℕ} (hd : 1 ≤ d) (i : Fin (2*d-2+2)) :
    prevIndex (tally d,tally i.val) = tally ((finRotate _).symm i).val := by
  rw [stage_prev hd i]
  by_cases e : i.val=0
  · simp [prevIndex,Iter.small,e,last_eq,InitialIncidence.prevStage]
  · simp only [prevIndex,Iter.small,tally_length,List.length_singleton,Nat.lt_one_iff,decide_eq_false e,Bool.cond_false,
      InitialIncidence.prevStage,ite_eq_right e]
    rw [← recover_tally (tail _),tail_length,tally_length]

theorem axis_bound {d : ℕ} (hd : 1 ≤ d) (i : Fin (2*d-2+2)) : (stages d hd i).2 < d := by
  rw [stages_axis,InitialIncidence.axis]
  split <;> omega

theorem laneField_eq {g : ℕ} (v : BitWord g) :
    (field (tally g,tally (bitWordFinEquiv g v).val)).reverse = laneBytes v := by
  rw [field_eq]
  change (List.ofFn _).reverse = List.ofFn _
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have h : j<g := by simpa using hj'
    let i : Fin g := ⟨j,h⟩
    simp only [List.getElem_reverse,List.length_ofFn,List.getElem_ofFn]
    let k : Fin g := ⟨g-1-j,by omega⟩
    have ek : k = i.rev := Fin.ext (by simp [k,i,Fin.val_rev]; omega)
    change RAMSerialization.wordBits g (bitWordFinEquiv g v) k = finTwoEquiv (v i)
    rw [ek,← LiveHeader.testBit_wordBits,PairSimulation.LeafCoordinates.index_bit,Fin.rev_rev]

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchOrdinal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation of the switch column from its traversal ordinal and packet -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open IntegerMultiplication Code Staff Carry Strip NearSquareRoot.Benes VPVNP Compression PairSimulation
open PackedSwitches SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
noncomputable section

theorem coordinates_eq {a g r : ℕ} (v : (inputState a g r).network.Site) :
    coordinates (tally g,tally (((LocalHistory.siteOrder (inputState a g r)).entries.symm v).val)) =
      (tally v.1.val,laneBytes v.2) := by
  let k := bitWordFinEquiv g v.2
  have e : ((LocalHistory.siteOrder (inputState a g r)).entries.symm v).val = k.val+2^g*v.1.val := rfl
  simp only [coordinates,e,tally_length,Nat.add_mul_div_left _ _ (Nat.two_pow_pos g),Nat.div_eq_of_lt k.isLt,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]
  exact congrArg (fun w => (tally v.1.val,w)) (laneField_eq v.2)

private theorem quarter_eq {m a g l : ℕ} (ss : Fin (m+2) → Bool × ℕ) (ha : 2 ≤ 2^a)
    (v : site m g) (h : (state ss a g l).network.Half v) :
    quarter (NodeArguments.packed (state ss a g l) v h) = tally (2^l) := by
  rw [quarter,half_v,half_v]
  simp only [tally_length,ruler_length,packet_banks ss ha v h,List.length_append,List.length_ofFn]
  congr 1
  omega

theorem columnAt_eq {a g r : ℕ} (ha : 2 ≤ 2^a) (t : RawTable)
    (v : (inputState a g r).network.Site) (h : (inputState a g r).network.Half v) :
    let d := g+(r+2)
    let ss := stages d (by omega)
    let idx := ((LocalHistory.siteOrder (inputState a g r)).entries.symm v).val
    columnAt (((tally g,tally (r+2)),generateTables (tally d,t)),tally idx,NodeArguments.packed (inputState a g r) v h) =
      (decide (v.1.val=0),physicalColumn ss t v h) := by
  intro d ss idx
  simp only [columnAt,idx,coordinates_eq (a:=a) (g:=g) (r:=r) v]
  have depth : tally g ++ tally (r+2)=tally d := by
    rw [← recover_tally (tally g ++ tally (r+2))]
    simp [d]
  let s : Fin (2*d-2+2) := v.1
  rw [depth,prevIndex_eq (d:=d) (by omega) s,sideAxis_eq (d:=d) (by omega) s,sideAxis_eq (d:=d) (by omega) ((finRotate _).symm s)]
  have bits : quarter (NodeArguments.packed (inputState a g r) v h) = tally (2^(r+2)) := quarter_eq ss ha v h
  rw [bits]
  simp only [Iter.small,tally_length,List.length_singleton,Nat.lt_one_iff]
  rfl

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SourceProgram
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Original factors on the actual sparse traversal and compression tapes -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open IntegerMultiplication Code Carry Staff Strip NearSquareRoot.Benes
open VPVNP Compression PairSimulation PackedSwitches SyntaxProgram DyadicBudget FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (formulaContext)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (regime)
open scoped Classical
noncomputable section

/-- At the leaf of the compression parser, the charged tape program decides the
actual input tensor entry from the enumeration ordinal and the two-sided private packet. -/
theorem sourceCheck_eq {n a K N : ℕ} (hK : 0<K) (hN : 1<N) (ha : 2 ≤ 2^a)
    (F : RawCNF n) (valid : Valid 3 F) :
    let u := K*index (4*K) N
    let g := 3*u
    let X := inputState a g u
    let f := ExecCNF.formulaSet F
    let wd := formulaSet_width_le F valid.width
    let q : LeafSyntax.Query := (tally N,tally n,SparseCountProgram.encodeBody F)
    ∀ (fit : Fintype.card (Site f) ≤ 2^(g+u)) (R : Type) [CommSemiring R] [Nontrivial R]
      (v : X.network.Site) (h : X.network.Half v),
      inputFactors (g:=g) (r:=u) f fit wd ha (LeafSyntax.prepare (4*K) q) R v h =
        if sourceCheck K (q,tally ((LocalHistory.siteOrder X).entries.symm v).val,NodeArguments.packed X v h)
        then 1 else 0 := by
  intro u g X f wd q fit R _ _ v h
  let d := g+(u+2)
  let ss := stages d (by omega)
  let t := LeafSyntax.prepare (4*K) q
  have eq : g+u = (4*K)*index (4*K) N := by dsimp [g,u] <;> ring
  have repr : RawRepresents (exchange f fit wd) t := by
    unfold t LeafSyntax.prepare
    simp only [q,LeafSyntax.body_eq F valid]
    exact prepare_at_width (by omega) hN eq f wd fit
  have e := evaluate_eq f fit wd ss t ha repr (axis_bound (by omega)) v h R
  change inputFactors f fit wd ha t R v h = _
  rw [show inputFactors f fit wd ha t R v h = _ from e]
  let z : SourceQuery := (q,tally ((LocalHistory.siteOrder X).entries.symm v).val,NodeArguments.packed X v h)
  have same : sourceInput K z = physicalInput f ss t v h := by
    have col := columnAt_eq ha t v h
    unfold sourceInput
    change (context (tally (3*(K*index (4*K) (tally N).length)+K*index (4*K) (tally N).length),tally n,
      LeafSyntax.body (SparseCountProgram.encodeBody F)),_) = _
    have len : z.1.1.length = N := tally_length N
    simp only [len,tally_length,LeafSyntax.body_eq F valid]
    change (_,columnAt (((tally g,tally (u+2)),generateTables (tally d,t)),z.2)) = _
    rw [col]
    unfold physicalInput
    let stage : Fin (2*d-2+2) := v.1
    have hz : stage.val = 0 ↔ stage=0 := by rw [Fin.ext_iff,Fin.val_zero]
    dsimp only [stage] at hz
    simp only [hz]
    by_cases head : stage=0 <;> dsimp only [stage] at head <;> simp only [head,decide_true,decide_false] <;> rfl
  change (if evaluate (physicalInput f ss t v h) then (1:R) else 0) = if evaluate (sourceInput K z) then 1 else 0
  rw [same]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SourceReader
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zero-bit source readers in the same expansion that counts the DFS leaf -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open IntegerMultiplication Code VPVNP Compression PairSimulation LocalHistory NetworkKernel
open NearSquareRoot.Benes DyadicBudget FactorizedCompression
open _root_.OAI.Computability.MultitapeWeakETH.FactorizedCompression (optionalReader)
open scoped Classical
noncomputable section

theorem source_parsers {k R : Type} [Field k] [Field R] {S : BlockSchedule k} (B : S.Templates) (κ : B.Entry → R)
    {N n bound : ℕ} (hN : 1<N) (F : RawCNF n) (valid : Valid 3 F)
    (sparse : SAT.OccurrenceAtMost bound (ExecCNF.formulaSet F)) (small : 2*n+8*(n*bound)+1 ≤ N) :
    let K := stepSize B
    let u := K*index (4*K) N
    let X := inputState (S.degreeExponent 0) (3*u) u
    let q : LeafSyntax.Query := (tally N,tally n,SparseCountProgram.encodeBody F)
    ∃ P : SiteParsers κ X.network,
      contract X.network P.factors = (SAT.count (ExecCNF.formulaSet F) : R) ∧
      (∀ v h c, ((P.read v h).encode c) = []) ∧
      (∀ v h c j, (P.witnesses v h).exponents c j = 0) ∧
      ∀ v h bits, ((P.read v h).read bits).map Prod.snd =
        sourceRead K ((q,tally ((siteOrder X).entries.symm v).val,NodeArguments.packed X v h),bits) := by
  intro K u X q
  let f := ExecCNF.formulaSet F
  let wd := formulaSet_width_le F valid.width
  let t := LeafSyntax.prepare (4*K) q
  have pos : 0<K := step_pos B
  have degree : 2≤2^S.degreeExponent 0 := by rw [S.initial,pow_succ]; have := Nat.two_pow_pos S.expanderExponent; omega
  have fit : Fintype.card (Site f) ≤ 2^(3*u+u) := by
    have eq : 3*u+u = (4*K)*index (4*K) N := by dsimp [u] <;> ring
    rw [eq]
    exact (Nat.le_add_right ..).trans ((sparse_volume f sparse).trans (small.trans (grid_cover (by omega) hN).1))
  have repr : RawRepresents (exchange f fit wd) t := by
    unfold t LeafSyntax.prepare
    simp only [q,LeafSyntax.body_eq F valid]
    exact SyntaxProgram.prepare_at_width (by omega) hN (by dsimp [u] <;> ring) f wd fit
  let A := inputFactors (g:=3*u) (r:=u) f fit wd degree t R
  have H := (packed_formula_with f fit wd degree t repr).2.2 R
  let P := indicatorParsers κ A H.1
  refine ⟨P,H.2,(fun _ _ _ => rfl),(fun _ _ _ _ => rfl),?_⟩
  intro v h bits
  let z : SourceQuery := (q,tally ((siteOrder X).entries.symm v).val,NodeArguments.packed X v h)
  have eq : A v h = if sourceCheck K z then 1 else 0 := sourceCheck_eq pos hN degree F valid fit R v h
  change ((optionalReader (A v h=1)).read bits).map Prod.snd = sourceRead K (z,bits)
  cases hit : sourceCheck K z with
  | false =>
    have zero : A v h=0 := by simpa only [hit,Bool.false_eq_true,ite_false, if_false] using eq
    simp [optionalReader,sourceRead,hit,zero]
  | true =>
    have one : A v h=1 := by simpa only [hit,ite_true, if_true] using eq
    simp [optionalReader,sourceRead,hit,one]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Depth-first tape traversal of the placed child packets in a local witness -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

variable {D : Type} (visit : Visit D)

theorem advance_cons (ctx : D) (j : Job) (jobs : List Job) (bits : Bits.Word) (labels : List Tally) :
    advance visit ctx (some ((j::jobs,bits),labels)) =
      (visit ((ctx,j),bits)).map (fun a => ((a.1.1 ++ jobs,a.1.2),labels ++ a.2)) := by
  let answer := visit ((ctx,j),bits)
  change (bif present answer then some (((data? answer).1.1 ++ jobs,(data? answer).1.2),labels ++ (data? answer).2) else none) =
    answer.map _
  cases answer <;> rfl

theorem Parses.run {ctx : D} {jobs bits steps tail labels} (h : Parses visit ctx jobs bits steps tail labels)
    (pending : List Job) (prefixLabels : List Tally) :
    (advance visit ctx)^[steps] (some ((jobs ++ pending,bits),prefixLabels)) =
      some ((pending,tail),prefixLabels ++ labels) := by
  induction h generalizing pending prefixLabels with
  | nil => simp
  | @cons j js bits children next localLabels childSteps tail childLabels steps finalBits siblingLabels node _ _ child siblings =>
    rw [show 1+childSteps+steps = steps+(childSteps+1) by omega,Function.iterate_add_apply,
      Function.iterate_succ_apply, List.cons_append,advance_cons,node,Option.map_some]
    simp only [List.append_assoc] at *
    rw [child,siblings]
    simp only [List.append_assoc]

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkExact
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact recognition of depth-first witness forests -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
variable {D : Type} {visit : Visit D} {ctx : D}

/-- Splitting the initial pending forest also splits the consumed time and
coefficient sequence, with the same intermediate suffix on the two sides. -/
private theorem split_forest {jobs bits steps tail labels}
    (h : Parses visit ctx jobs bits steps tail labels) (left right : List Job) (he : jobs = left ++ right) :
    ∃ k₁ k₂ middle l₁ l₂, Parses visit ctx left bits k₁ middle l₁ ∧
      Parses visit ctx right middle k₂ tail l₂ ∧ steps = k₁+k₂ ∧ labels = l₁++l₂ := by
  induction h generalizing left right with
  | nil bits =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨0,0,bits,[],[],.nil _,.nil _,rfl,rfl⟩
  | @cons j js bits children next own kc afterChild lc ks final ls node child siblings ihc ihs =>
    cases left with
    | nil =>
      change j::js = right at he
      subst right
      exact ⟨0,_,bits,[],_,.nil _,.cons node child siblings,(Nat.zero_add _).symm,rfl⟩
    | cons v vs =>
      obtain ⟨rfl,eq⟩ := List.cons.inj he
      obtain ⟨k₁,k₂,middle,l₁,l₂,first,second,time,words⟩ := ihs vs right eq
      exact ⟨_,k₂,middle,_,l₂,.cons node child first,second,by omega,by simp only [words,List.append_assoc]⟩

private theorem none_iter (fuel : ℕ) : (advance visit ctx)^[fuel] none = none := by
  induction fuel with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,advance_none]

/-- Reaching an empty frontier certifies a parse of precisely the starting
forest. Padding the clock after the last site introduces no choices or labels. -/
theorem run_sound (fuel : ℕ) (jobs : List Job) (bits tail : Bits.Word) (prefixLabels out : List Tally)
    (accept : (advance visit ctx)^[fuel] (some ((jobs,bits),prefixLabels)) = some (([],tail),out)) :
    ∃ steps ≤ fuel, ∃ labels, Parses visit ctx jobs bits steps tail labels ∧ out = prefixLabels ++ labels := by
  induction fuel generalizing jobs bits prefixLabels with
  | zero =>
    change some ((jobs,bits),prefixLabels) = some (([],tail),out) at accept
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj (Option.some.inj accept) |>.imp_left Prod.mk.inj
    exact ⟨0,le_rfl,[],.nil _,(List.append_nil _).symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at accept
    cases jobs with
    | nil =>
      rw [advance_done] at accept
      obtain ⟨steps,time,labels,parse,endLabels⟩ := ih _ _ _ accept
      exact ⟨steps,time.trans (Nat.le_succ _),labels,parse,endLabels⟩
    | cons j js =>
      rw [advance_cons] at accept
      cases e : visit ((ctx,j),bits) with
      | none =>
        simp only [e,Option.map_none,none_iter] at accept
        contradiction
      | some v =>
        rcases v with ⟨⟨children,next⟩,own⟩
        simp only [e,Option.map_some] at accept
        obtain ⟨steps,time,labels,parse,endLabels⟩ := ih _ _ _ accept
        obtain ⟨kc,ks,middle,lc,ls,child,siblings,eqK,eqL⟩ := split_forest parse children js rfl
        exact ⟨_,by omega,_,.cons e child siblings,by simp only [endLabels,eqL,List.append_assoc]⟩

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform space and fuel cutoffs for the private witness traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)

private theorem fits_iff (cap n : Tally) : fits (cap,n) = true ↔ n.length ≤ cap.length := by
  simp [fits,cutLists,List.isEmpty_iff]

theorem clip_some (cap : Tally) (q : Store) :
    clip (cap,some q) = some q ↔ size q ≤ cap.length := by
  have h := fits_iff cap (stored.count q)
  rw [stored.length] at h
  change (bif fits (cap,stored.count q) then some q else none) = some q ↔ _
  cases hit : fits (cap,stored.count q) <;> simp_all

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkResult
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acceptance of the polynomially clocked witness traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (present)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (empty)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (fits)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (stored)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.count)

private theorem clip_none (cap : Tally) : clip (cap,none) = none := by
  unfold clip
  cases fits (cap,Meter.count stored (data? none)) <;> rfl

private theorem clip_refines (cap : Tally) (x : Option Store) (st : Store) (ok : clip (cap,x) = some st) :
    x = some st := by
  cases x with
  | none => rw [clip_none] at ok; contradiction
  | some s =>
    unfold clip at ok
    cases p : fits (cap,Meter.count stored (data? (some s)))
    · rw [p,Bool.cond_false] at ok; contradiction
    · simpa only [p,Bool.cond_true] using ok

variable {D : Type} (visit : Visit D) (ctx : D) (cap : Tally)

private theorem finish_eq (q : Option Store) (tail : Bits.Word) (labels : List Tally) :
    finish q = some (tail,labels) ↔ q = some (([],tail),labels) := by
  rcases q with _ | ⟨⟨jobs,bits⟩,out⟩
  · simp [finish,present]
  · cases jobs <;> simp [finish,present,empty,data?]

private theorem run_limited [Codec D] (fuel : Tally) (st : Option Store) :
    clockRun visit (fuel,(ctx,cap),st) = ((ctx,cap),(limited visit ctx cap)^[fuel.length] st) := by
  unfold clockRun
  generalize fuel.length = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih]; rfl

private theorem limited_refines (n : ℕ) (q : Option Store) :
    (limited visit ctx cap)^[n] q = none ∨ (limited visit ctx cap)^[n] q = (advance visit ctx)^[n] q := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases ih with h | h
    · exact Or.inl (by rw [h]; exact clip_none _)
    · rw [h]
      cases hit : limited visit ctx cap ((advance visit ctx)^[n] q) with
      | none => exact Or.inl rfl
      | some x => exact Or.inr (clip_refines cap _ _ hit).symm

private theorem limited_complete (n : ℕ) (q : Option Store)
    (room : ∀ j ≤ n, ∀ st, (advance visit ctx)^[j] q = some st → size st ≤ cap.length) :
    (limited visit ctx cap)^[n] q = (advance visit ctx)^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (fun j hj => room j (hj.trans (Nat.le_succ _)))]
    change clip (cap,advance visit ctx _) = _
    cases hit : advance visit ctx ((advance visit ctx)^[n] q) with
    | none => exact clip_none _
    | some st => exact (clip_some _ _).mpr (room _ le_rfl _ (by rw [Function.iterate_succ_apply',hit]))

/-- A successful physical run is always a syntactic witness of this exact forest,
even if the supplied budgets are too small for other candidates. -/
theorem evaluate_sound [Codec D] (fuel : Tally) (jobs : List Job) (bits tail : Bits.Word) (labels : List Tally)
    (hit : evaluate visit (fuel,(ctx,cap),some ((jobs,bits),[])) = some (tail,labels)) :
    ∃ n ≤ fuel.length, Parses visit ctx jobs bits n tail labels := by
  unfold evaluate at hit
  rw [run_limited] at hit
  have accepted := (finish_eq _ _ _).mp hit
  dsimp only [Prod.snd] at accepted
  rcases limited_refines visit ctx cap fuel.length (some ((jobs,bits),[])) with bad | agree
  · rw [accepted] at bad; contradiction
  · rw [agree] at accepted
    obtain ⟨n,time,l,parse,eq⟩ := run_sound fuel.length jobs bits tail [] labels accepted
    simp only [List.nil_append] at eq
    exact ⟨n,time,eq.symm ▸ parse⟩

/-- Every forest witness passes at each sufficiently large time cutoff, provided
its intermediate frontiers fit the supplied space budget. -/
theorem evaluate_complete [Codec D] (fuel : Tally) {jobs : List Job} {bits tail : Bits.Word} {labels : List Tally}
    {steps : ℕ} (h : Parses visit ctx jobs bits steps tail labels) (time : steps ≤ fuel.length)
    (room : ∀ j ≤ fuel.length, ∀ st, (advance visit ctx)^[j] (some ((jobs,bits),[])) = some st → size st ≤ cap.length) :
    evaluate visit (fuel,(ctx,cap),some ((jobs,bits),[])) = some (tail,labels) := by
  unfold evaluate
  rw [run_limited]
  apply (finish_eq _ _ _).mpr
  dsimp only [Prod.snd]
  rw [limited_complete visit ctx cap _ _ room]
  have actual := Parses.run visit h [] []
  simp only [List.append_nil,List.nil_append] at actual
  have extra (n : ℕ) : (advance visit ctx)^[n] (some (([],tail),labels)) = some (([],tail),labels) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,advance_done]
  rw [show fuel.length = (fuel.length-steps)+steps by omega,Function.iterate_add_apply,actual,extra]

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space used on an accepted depth-first traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

variable {D : Type} (visit : Visit D) (ctx : D)

variable {visit ctx}

private theorem sublist_size {A : Type} [Codec A] {xs ys : List A} (h : xs.Sublist ys) : size xs ≤ size ys := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [size_cons]; omega
  | cons_cons _ _ ih => rw [size_cons,size_cons]; omega

theorem Transcript.pending {s jobs tail labels} (t : Transcript visit ctx s jobs tail labels) :
    s.1.1.Sublist jobs := by
  induction t with
  | done => exact .slnil
  | @step j pending bits prior children next names jobs tail labels _ _ _ ih =>
    exact .cons_cons j ((List.sublist_append_right children pending).trans ih)

theorem Transcript.labels {s jobs tail labels} (t : Transcript visit ctx s jobs tail labels) :
    s.2.Sublist labels := by
  induction t with
  | done => exact List.Sublist.refl _
  | step _ _ _ ih => exact (List.sublist_append_left ..).trans ih

theorem Transcript.run {s jobs tail labels} (t : Transcript visit ctx s jobs tail labels) :
    (advance visit ctx)^[jobs.length] (some s) = some (([],tail),labels) := by
  induction t with
  | done => rfl
  | step call _ _ ih => rw [List.length_cons,Function.iterate_succ_apply,advance_cons,call,Option.map_some]; exact ih

/-- Every intermediate frontier is contained in the jobs still to run. The
complete trace therefore bounds even a cutoff padded beyond its last visit. -/
theorem Transcript.space {s jobs tail labels} (t : Transcript visit ctx s jobs tail labels) :
    ∀ n st, (advance visit ctx)^[n] (some s) = some st →
      size st ≤ size jobs + size s.1.2 + size labels + 2 := by
  induction t with
  | done tail labels =>
    intro n st
    have fixed : (advance visit ctx)^[n] (some (([],tail),labels)) = some (([],tail),labels) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,advance_done]
    rintro h
    obtain rfl := Option.some.inj (h.symm.trans fixed)
    simp [size_prod]
    omega
  | @step j pending bits prior children next names jobs tail labels call consumed rest ih =>
    intro n st h
    cases n with
    | zero =>
      obtain rfl := Option.some.inj h
      have p := sublist_size (Transcript.pending (Transcript.step call consumed rest))
      have l := sublist_size (Transcript.labels (Transcript.step call consumed rest))
      dsimp only [Prod.fst,Prod.snd] at *
      simp only [size_prod]
      omega
    | succ n =>
      rw [Function.iterate_succ_apply,advance_cons,call,Option.map_some] at h
      have sub := ih n st h
      simp only [Bits.size_word,size_cons] at *
      omega

private theorem size_list_le {A : Type} [Codec A] (xs : List A) (b : ℕ) (room : ∀ x ∈ xs, size x ≤ b) :
    size xs ≤ (b+1)*xs.length+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have small := room x List.mem_cons_self
    have rest := ih (fun y hy => room y (List.mem_cons_of_mem _ hy))
    rw [size_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Convert the mathematical job, packet and label bounds into the code-tree
space required by the actual interpreter. -/
theorem Transcript.evaluate [Codec D] {jobs init bits tail labels} (t : Transcript visit ctx ((init,bits),[]) jobs tail labels)
    (fuel cap : Tally) (time : jobs.length ≤ fuel.length) (jobSize labelSize : ℕ)
    (bounded : ∀ j ∈ jobs, size j ≤ jobSize) (small : ∀ l ∈ labels, l.length ≤ labelSize)
    (room : (jobSize+1)*jobs.length + 2*bits.length + (2*labelSize+2)*labels.length + 5 ≤ cap.length) :
    evaluate visit (fuel,(ctx,cap),some ((init,bits),[])) = some (tail,labels) := by
  obtain ⟨n,steps,ds,parses,eq⟩ := run_sound jobs.length init bits tail [] labels t.run
  simp only [List.nil_append] at eq
  apply evaluate_complete visit ctx cap fuel (eq.symm ▸ parses) (steps.trans time)
  intro j _ st reached
  have bound := t.space j st reached
  have packed := size_list_le jobs jobSize bounded
  have tags := size_list_le labels (2*labelSize+1) (fun l hl => by rw [size_tally]; have := small l hl; omega)
  rw [show 2*labelSize+1+1 = 2*labelSize+2 by omega] at tags
  simp only [Bits.size_word] at bound
  omega

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkRank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding every accepted traversal by a decreasing row weight -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (none_iter)

variable {D : Type} {visit : Visit D} {ctx : D}

variable {ok : Job → Prop} {weight : Job → ℕ} (h : Descent visit ctx ok weight)

include h in
private theorem trace_of_run (n : ℕ) (jobs : List Job) (bits : Bits.Word) (prior : List Tally)
    (tail : Bits.Word) (labels : List Tally) (good : ∀ j ∈ jobs, ok j)
    (accepted : (advance visit ctx)^[n] (some ((jobs,bits),prior)) = some (([],tail),labels)) :
    ∃ seen, Transcript visit ctx ((jobs,bits),prior) seen tail labels ∧
      (∀ j ∈ seen, ok j) ∧ seen.length ≤ (jobs.map weight).sum := by
  induction n generalizing jobs bits prior with
  | zero =>
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := (Prod.mk.inj (Option.some.inj accepted)).imp_left Prod.mk.inj
    exact ⟨[],.done _ _,by simp,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at accepted
    cases jobs with
    | nil => exact ih [] bits prior good accepted
    | cons j js =>
      rw [advance_cons] at accepted
      cases e : visit ((ctx,j),bits) with
      | none => simp only [e,Option.map_none,none_iter,reduceCtorEq] at accepted
      | some ans =>
        obtain ⟨⟨children,next⟩,names⟩ := ans
        obtain ⟨child,less,shrunk⟩ := h j (good _ List.mem_cons_self) _ _ _ _ e
        simp only [e,Option.map_some] at accepted
        obtain ⟨seen,trace,legal,budget⟩ := ih (children++js) next (prior++names)
          (fun x hx => (List.mem_append.mp hx).elim (child x) (fun hx => good _ (List.mem_cons_of_mem _ hx))) accepted
        refine ⟨j::seen,.step e shrunk trace,?_,?_⟩
        · intro x hx
          exact (List.mem_cons.mp hx).elim (fun eqn => eqn ▸ good j List.mem_cons_self) (legal x)
        · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.length_cons] at *
          omega

include h in
/-- Sufficient unary cutoffs for an accepted code, uniformly over all traversal
prefixes. The parameters bound the complete label list and individual packets. -/
theorem evaluate_of_descent [Codec D] {jobs : List Job} {bits tail : Bits.Word} {labels : List Tally}
    (accept : Accepts visit ctx jobs bits tail labels) (good : ∀ j ∈ jobs, ok j) (fuel cap : Tally)
    (time : (jobs.map weight).sum ≤ fuel.length) (jobSize labelSize : ℕ)
    (bounded : ∀ j, ok j → size j ≤ jobSize) (small : ∀ l ∈ labels, l.length ≤ labelSize)
    (room : (jobSize+1)*fuel.length + 2*bits.length + (2*labelSize+2)*labels.length + 5 ≤ cap.length) :
    evaluate visit (fuel,(ctx,cap),some ((jobs,bits),[])) = some (tail,labels) := by
  obtain ⟨n,parse⟩ := accept
  have final : (advance visit ctx)^[n] (some ((jobs,bits),[])) = some (([],tail),labels) := by
    simpa only [List.append_nil,List.nil_append] using Parses.run visit parse [] []
  obtain ⟨seen,trace,legal,used⟩ := trace_of_run h n jobs bits [] tail labels good final
  have steps := used.trans time
  apply trace.evaluate fuel cap steps jobSize labelSize (fun j hj => bounded j (legal j hj)) small
  exact le_trans (by gcongr) room

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform branching and packet bounds on the chronological visitor -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation NetworkKernel
open LocalHistory NodeArguments TraversalRows WitnessWalk DyadicBudget
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (earlier)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (leaf)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (size_list_le)
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  {f : B.Entry → R} {hf : B.IsSolution f}

private theorem input_size {a g : ℕ} (X : State a g) (i N : ℕ) (v : X.network.Site) (h : X.network.Half v)
    (lev : i ≤ (S.steps+1)*((2^(4*stepSize B)*N)^4)) (pos : X.positions ≤ (2^(4*stepSize B)*N)^4)
    (degree : 2^a ≤ (2^(4*stepSize B)*N)^4) (width : X.maxWireWidth ≤ (2^(4*stepSize B)*N)^4) :
    size (inputJob X i v h) ≤ packetLimit B N := by
  let n := (2^(4*stepSize B)*N)^4
  have ord : (siteOrder X).length = X.positions := by
    change (siteOrder X).length = Fintype.card X.network.Site
    simpa only [Fintype.card_fin] using Fintype.card_congr (siteOrder X).entries
  have site := ((siteOrder X).entries.symm v).isLt.le.trans (ord.le.trans pos)
  have pkt : (packed X v h).length ≤ 2*n*n := (packed_length_le X v h).trans (by gcongr)
  simp only [inputJob,size_prod,size_tally,tally_length,Bits.size_word,packetLimit]
  dsimp only [n] at pkt
  omega

variable {B} (H : ResidentHistory B f hf)
private theorem passes_bound : H.passes.length ≤ (S.steps+1)*gridIndex B H.volume :=
  executeLevels_length B f hf _ _ _ H.path

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryCutoffs
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clock and storage constants for the witness walk at the sparse volume -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (passes_bound)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (input_size)

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  {f : B.Entry → R} {hf : B.IsSolution f}

variable {B} (H : ResidentHistory B f hf)

theorem history_fuel (big : 1 < H.volume.length) :
    (B.recordLimit+1)^H.passes.length ≤ visitFuel B H.volume.length := by
  let s := gridIndex B H.volume
  let b := 4*stepSize B
  let d := B.recordLimit+1
  have hb : 0 < b := by have := step_pos B; dsimp [b]; omega
  have grid : 2^s ≤ 2^b*H.volume.length :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left s hb)).trans (grid_cover hb big).2
  calc
    d^H.passes.length ≤ d^((S.steps+1)*s) := Nat.pow_le_pow_right (Nat.succ_pos _) (passes_bound H)
    _ ≤ (2^d)^((S.steps+1)*s) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = (2^s)^(d*(S.steps+1)) := by simp only [← pow_mul]; congr 1; ring
    _ ≤ (2^b*H.volume.length)^(d*(S.steps+1)) := Nat.pow_le_pow_left grid _

private theorem final_within {a g b l P M : ℕ} {X : State a g} (E : StateExecution R b l X)
    (z : E.Choices) (bound : PrefixLevelScale.Within P M E) :
    (E.finalState z).positions ≤ P ∧ (E.finalState z).maxWireWidth ≤ M := by
  induction E with
  | done => exact bound
  | more p tail ih => exact ih z.1 z.2 (bound.2.2 z.1)

theorem final_job_size (big : 1 < H.volume.length) (fits : max 1 (slotDegree S) ≤ gridIndex B H.volume) :
    let Y := (gridExecution B f hf H.volume).finalState H.path
    ∀ v h, size (inputJob Y H.passes.length v h) ≤ jobRoom B H.volume.length := by
  intro Y v h
  let s := gridIndex B H.volume
  have one : 1 ≤ s := (le_max_left ..).trans fits
  have cap := scale_polynomial B big
  have sSmall := (scale_ge B s).trans cap
  obtain ⟨pos,width⟩ := final_within (gridExecution B f hf H.volume) H.path (within B f hf one)
  have deg : 2^S.degreeExponent 0 ≤ slotDegree S :=
    (Finset.le_sup (f := fun i : Fin (S.steps+1) => 2^S.degreeExponent i) (Finset.mem_univ 0)).trans (le_max_right ..)
  have bound := input_size B Y H.passes.length H.volume.length v h
    ((passes_bound H).trans (Nat.mul_le_mul_left _ sSmall)) (pos.trans ((source_positions B one).trans cap))
    (deg.trans (((le_max_right ..).trans fits).trans sSmall)) (width.trans cap)
  exact bound.trans (by unfold jobRoom; rw [Nat.mul_succ]; omega)

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryEvaluator
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the full private site reader on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget NetworkKernel
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates) (hist : ℕ)

private theorem count_names {L : Type} [Fintype L] (order : L ≃ Fin hist) (xs : List (Fin hist)) :
    (∑ l, xs.count (order l)) = xs.length := by
  rw [order.sum_comp (fun j => xs.count j)]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons,List.length_cons,Finset.sum_add_distrib,ih]
    simp

variable {B hist} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}

private theorem execute_one (visit : Visit VisitContext) (ctx : VisitContext) (job : Job)
    {X : Type} (code : X → Bits.Word) (names : X → List (Fin hist))
    (desc : Descent visit ctx (fun j => size j ≤ (visitRoom B ctx).length) (fun j => (B.recordLimit+1)^j.1.1.length))
    (check : Reads visit ctx [job] code (fun x => (names x).map (tally ∘ Fin.val)))
    (good : size job ≤ (visitRoom B ctx).length) (fuel : (B.recordLimit+1)^job.1.1.length ≤ visitFuel B ctx.1.1.length)
    (count : ∀ x, (names x).length ≤ ctx.1.1.length) (bits tail : Bits.Word) (labels : List Tally) :
    siteEval B hist visit ((ctx,job),bits) = some (tail,labels) ↔
      ∃ x, bits = code x ++ tail ∧ labels = (names x).map (tally ∘ Fin.val) := by
  constructor
  · intro hit
    obtain ⟨n,_,parse⟩ := evaluate_sound visit ctx _ _ [job] bits tail labels hit
    exact (check bits tail labels).mp ⟨n,parse⟩
  · rintro ⟨x,word,rfl⟩
    have correct := (check bits tail _).mpr ⟨x,word,rfl⟩
    refine evaluate_of_descent desc correct (by simpa only [List.mem_singleton,forall_eq] using good)
      _ _ ?_ (visitRoom B ctx).length hist (fun _ ok => ok) ?_ ?_
    · simpa only [List.map_singleton,List.sum_singleton,tally_length] using fuel
    · intro tag mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact (tally_length i.val).le.trans i.isLt.le
    · simp only [tally_length,cap,List.length_map]
      gcongr
      exact count x

set_option maxHeartbeats 1000000 in
/-- Every private input returns exactly the canonical unconsumed suffix and
the local coefficient names, provided the mathematical degree fits the volume. -/
theorem site_execution (visit : Visit VisitContext) (H : ResidentHistory B f hf) (ctx : VisitContext)
    (eqn : ctx.1.1 = H.volume) (big : 1 < H.volume.length) (fits : max 1 (slotDegree S) ≤ gridIndex B H.volume)
    (desc : Descent visit ctx (fun j => size j ≤ (visitRoom B ctx).length) (fun j => (B.recordLimit+1)^j.1.1.length))
    (P : SiteParsers f (source B (gridIndex B H.volume)).network)
    (reads : SiteSpec order visit ctx (H.finalParsers P)
      (inputJob ((gridExecution B f hf H.volume).finalState H.path) H.passes.length))
    (degree : ∀ u h c, (∑ l, ((H.finalParsers P).witnesses u h).exponents c l) ≤ H.volume.length) :
    let Y := (gridExecution B f hf H.volume).finalState H.path
    let Q := H.finalParsers P
    ∀ u h, ∃ names : (Q.witnesses u h).Choice → List (Fin hist),
      (∀ x l, (names x).count (order l) = (Q.witnesses u h).exponents x l) ∧
      ∀ bits tail labels, siteEval B hist visit ((ctx,inputJob Y H.passes.length u h),bits) = some (tail,labels) ↔
        ∃ x, bits = (Q.read u h).encode x ++ tail ∧ labels = (names x).map (tally ∘ Fin.val) := by
  intro Y Q u h
  obtain ⟨names,counts,check⟩ := reads u h
  refine ⟨names,counts,?_⟩
  let j := inputJob Y H.passes.length u h
  apply execute_one visit ctx j _ names desc check
  · change size j ≤ (tally (jobRoom B ctx.1.1.length)).length
    rw [tally_length,eqn]
    exact final_job_size H big fits u h
  · change (B.recordLimit+1)^(tally H.passes.length).length ≤ _
    rw [tally_length,eqn]
    exact history_fuel H big
  · intro x
    rw [eqn,← count_names hist order]
    simpa only [counts] using degree u h x

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SearchWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact real-power cutoff by integer comparisons -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open IntegerMultiplication Code Strip Staff Carry

private theorem count_prefix (N m : ℕ) :
    ((List.ofFn (fun i : Fin N => decide (i.val < m))).filter id).length = min N m := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.filter_append,List.length_append]
    change ((List.ofFn (fun i : Fin n => decide (i.val < m))).filter id).length +
      ([decide (n < m)].filter id).length = _
    rw [ih]
    by_cases h : n < m <;> simp [h] <;> omega

private theorem test_iff (d N j : ℕ) (hd : 1<d) :
    (j+1)^d ≤ N^(d-1) ↔ j < ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊ := by
  have pos : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have exp : 1-1/(d:ℝ) = ((d-1:ℕ):ℝ)*(d:ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    field_simp
  rw [Nat.lt_iff_add_one_le,Nat.le_floor_iff (by positivity),exp,Real.rpow_mul (by positivity),
    Real.rpow_natCast,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) pos,Real.rpow_natCast]
  norm_cast

/-- The polynomial tape calculation produces the precise natural floor in
the outer history, shared assignment and local search bounds. -/
theorem searchWidth_eq (d N : ℕ) (hd : 1<d) :
    searchWidth d (tally N) = tally ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊ := by
  let m := ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊
  have le : m ≤ N := by
    by_cases hN : N=0
    · subst N
      have pos : (0:ℝ) < 1-1/(d:ℝ) := by
        have h : (1:ℝ)<d := by exact_mod_cast hd
        have := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) h
        linarith
      simp only [m,Nat.cast_zero]
      rw [Real.zero_rpow pos.ne',Nat.floor_zero]
    · exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
        (sub_le_self _ (by positivity)))
  rw [← recover_tally (searchWidth d (tally N))]
  simp only [searchWidth,ruler_length,Iter.lined,List.map_ofFn,Function.comp_def,test,tally_length,
    test_iff d N _ hd,count_prefix]
  exact congrArg tally (Nat.min_eq_right le)

end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PrivateCandidate
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a terminal factor from a shared assignment and a padded private word -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget NetworkKernel TerminalWords TerminalGatherGeometry
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros_iff)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical
noncomputable section

private theorem canonical {X : Type} (read : ChoiceReader X) (bits : Bits.Word) (x : X) :
    ReaderEnumeration.decode read bits = some x ↔ ∃ t, bits = read.encode x ++ t ∧ zeros t = true := by
  rw [ReaderEnumeration.decode_iff]
  constructor
  · rintro ⟨_,e⟩
    refine ⟨_,e,(zeros_iff _).mpr ?_⟩
    simp
  · rintro ⟨t,e,good⟩
    have len := congrArg List.length e
    rw [List.length_append] at len
    refine ⟨by omega,?_⟩
    unfold ReaderEnumeration.padded
    rw [show bits.length - (read.encode x).length = t.length by omega]
    exact e.trans (congrArg _ ((zeros_iff _).mp good))

private theorem padded_result {X : Type} (reader : ChoiceReader X) (run : Bits.Word → Option (Bits.Word × List Tally))
    (names : X → List Tally) (exactRead : ∀ bits tail ls, run bits = some (tail,ls) ↔
      ∃ x, bits = reader.encode x ++ tail ∧ ls = names x) (bits : Bits.Word) (ls : List Tally) :
    (run bits).bind padding = some ls ↔ ∃ x, ReaderEnumeration.decode reader bits = some x ∧ ls = names x := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨t,l⟩,got,ok⟩
    obtain ⟨x,e,rfl⟩ := (exactRead ..).mp got
    cases ht : zeros t <;> simp only [padding,ht,Bool.cond_false,Bool.cond_true,reduceCtorEq,Option.some.injEq] at ok
    exact ⟨x,(canonical ..).mpr ⟨t,e,ht⟩,ok.symm⟩
  · rintro ⟨x,found,rfl⟩
    obtain ⟨t,e,ht⟩ := (canonical ..).mp found
    exact ⟨(t,names x),(exactRead ..).mpr ⟨x,e,rfl⟩,by simp only [padding,ht,Bool.cond_true]⟩

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

theorem prepare_actual {f : B.Entry → R} {hf : B.IsSolution f} (H : ResidentHistory B f hf)
    (q : LeafSyntax.Query) (volume : q.1 = H.volume) :
    let Y := (gridExecution B f hf H.volume).finalState H.path
    ∀ (v : Y.network.Site) (a : Fin (∑ i,TerminalPrefix.width Y i) → Bool),
      prepareJob B ((q,((writes H.log,widths Y,inverse Y),List.ofFn a)),tally ((siteOrder Y).entries.symm v).val) =
        ((q,writes H.log),inputJob Y H.passes.length v (half Y a v)) := by
  intro Y v a
  have layers : H.passes.length = gridIndex B H.volume*(S.steps+1) :=
    VertexLevel.selected_pass_count B f hf _ _ _ H.path
  simp only [prepareJob,inputJob,volume,tally_length,layers]
  change (_,((_,_),gather ((widths Y,List.ofFn a),slots ((tally (firstSlot Y v),tally (2^S.degreeExponent 0)),inverse Y)))) = _
  rw [slots_eq,gather_eq]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PrivateEnumeration
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact local coefficient labels from a single fixed sparse-formula program -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory Filter
open NodeArguments WitnessWalk DyadicBudget NetworkKernel TerminalWords TerminalGatherGeometry FactorizedCompression
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (padded_result)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (prepareJob)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (index_tends)
open scoped Classical
noncomputable section

variable {k A : Type} [_root_.Field k] [_root_.Field A] {S : BlockSchedule k} (B : S.Templates)
  {hist : ℕ} (order : B.Entry ≃ Fin hist) (g : B.Entry → A) (hg : B.IsSolution g)

private theorem limit_le (d : ℕ) (v : Tally) : (searchWidth d v).length ≤ v.length := by
  unfold searchWidth
  rw [ruler_length]
  exact (List.length_filter_le ..).trans_eq (by rw [List.length_map,← recover_tally v,Iter.lined,List.length_ofFn,tally_length])

set_option maxHeartbeats 1600000 in
/-- A single polynomial-time callback handles the private index of every
terminal factor. The source decomposition is shared by all histories. -/
theorem private_enumeration_oai :
    ∃ run : FactorQuery → Option (List Tally), Poly run ∧
      ∀ᶠ N : ℕ in atTop, ∀ volume : Tally, volume.length = N →
        ∀ {n bound : ℕ} (F : RawCNF n), Valid 3 F → SAT.OccurrenceAtMost bound (ExecCNF.formulaSet F) →
          2*n+8*(n*bound)+1 ≤ N →
          let X := source B (gridIndex B volume)
          let E := gridExecution B g hg volume
          let L := (searchWidth (2*(4*stepSize B)) volume).length
          let q : LeafSyntax.Query := (volume,tally n,SparseCountProgram.encodeBody F)
          ∃ P : SiteParsers g X.network, contract X.network P.factors = (SAT.count (ExecCNF.formulaSet F) : A) ∧
            ∀ (path : E.Choices) (log : CallProgram.Stores (gridWidth B volume)) (stored : Recorded B g hg volume path log),
              let H : ResidentHistory B g hg := ⟨volume,path,log,stored⟩
              let Y := E.finalState path
              let Q := H.finalParsers P
              ∀ (u : Y.network.Site) (bits : Fin (∑ i,TerminalPrefix.width Y i) → Bool),
                let a := half Y bits u
                ∃ names : (Q.witnesses u a).Choice → List (Fin hist),
                  (∀ x l, (names x).count (order l) = (Q.witnesses u a).exponents x l) ∧
                  (∀ x, ((Q.read u a).encode x).length ≤ L) ∧
                  (∀ x, (∑ l, (Q.witnesses u a).exponents x l) ≤ L) ∧
                  ∀ word ls, run (((q,((writes log,widths Y,inverse Y),List.ofFn bits)),
                    tally ((siteOrder Y).entries.symm u).val),word) = some ls ↔
                    ∃ x, ReaderEnumeration.decode (Q.read u a) word = some x ∧ ls = (names x).map (tally ∘ Fin.val) := by
  obtain ⟨visit,hv,N₀,desc,allReads⟩ := guarded_visitor (f:=g) (hf:=hg) order
  refine ⟨factorEval B hist visit,factorEval_poly B hist hv,?_⟩
  let b := 4*stepSize B
  have hb : 0 < b := by have := step_pos B; dsimp [b]; omega
  filter_upwards [enumeration_bits B g hg,eventually_ge_atTop 2,
    (index_tends hb).eventually (eventually_ge_atTop (max N₀ (max 1 (slotDegree S))))] with N en big large
  intro volume len n bound F valid sparse small X E L q
  subst N
  obtain ⟨P,count,empty,zero,sourceRead⟩ := CNFNetwork.SwitchFactor.source_parsers B g big F valid sparse small
  refine ⟨P,count,?_⟩
  intro path log stored H Y Q u bits a
  have reader := allReads H q rfl big ((le_max_left ..).trans large) P zero (fun v h w => by
    have got := sourceRead v h w
    rw [recover_tally] at got
    exact got)
  let s := gridIndex B volume
  have all := en X (source_shape B s).1 (source_shape B s).2 path
  have lim : L = ⌊(volume.length:ℝ)^(1-1/(2*b:ℝ))⌋₊ := by
    dsimp only [L]
    conv_lhs => rw [← recover_tally volume,searchWidth_eq _ _ (by dsimp [b] at hb; omega),tally_length]
    dsimp [b]
    push_cast
    rfl
  have degree (v h x) : (∑ l, (Q.witnesses v h).exponents x l) ≤ L :=
    (selected_degree B g hg s (lanes_fit B s) X path P zero v h x).trans (lim ▸ Nat.le_floor all.2.2.1)
  obtain ⟨names,counts,checks⟩ := site_execution order visit H (q,writes log) rfl big
    ((le_max_right ..).trans large) (desc _) P reader (fun v h x => (degree v h x).trans (limit_le ..)) u a
  refine ⟨names,counts,fun x => lim ▸ Nat.le_floor (all.2.2.2 P (fun v h x => congrArg List.length (empty v h x)) u a x),degree u a,?_⟩
  intro word ls
  unfold factorEval
  rw [prepare_actual B H q rfl u bits]
  exact padded_result (Q.read u a) _ _ checks word ls

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration_oai
