-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T21:03:34.957329+00:00
-- url     : https://prove2.me/submissions/cb3221e6-8b17-4d75-8951-d11fe708b3df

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
import Definitions.hex_72.hex_60.Def_OAIQ684E028
import Theorems.hex_d1.hex_48.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_history_kernels
import Theorems.hex_13.hex_3e.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_resident_node

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

section Tape

open IntegerMultiplication.Code
variable {V : Type} [Codec V] [DecidableEq V] (v₀ : V)
  (eqCost : Poly (fun t : V × V => decide (t.1 = t.2)))

include eqCost in
private theorem poly_matching : Poly (matching (V:=V)) := by
  unfold matching
  have eqc : Poly (fun x : V × V × V × Bool => decide (x.1 = x.2.1)) :=
    (show Poly (fun x : V × V × V × Bool => (x.1,x.2.1)) by fun_prop).compose eqCost
  apply Poly.choose eqc _ (IntegerMultiplication.Code.Poly.const [])
  exact (Poly.pair (X := V×V×V×Bool) (by fun_prop) (IntegerMultiplication.Code.Poly.const [])).compose Poly.cons

omit [Codec V] in
private theorem matching_head (v : V) (t : Labels V) :
    ((polyPush matching (v,t)).flatten ++ [(v,false)]).headD (v₀,false) = label t v := by
  induction t with
  | nil => rfl
  | cons row t ih =>
    rcases row with ⟨a,b⟩
    by_cases h : v = a
    · subst v; simp [polyPush,matching,label]
    · have hb : (v == a) = false := by simpa using h
      simpa only [label,List.lookup_cons,polyPush,List.map_cons,List.flatten_cons,
        matching,decide_eq_false h,Bool.cond_false,List.nil_append,hb] using ih

include eqCost v₀ in
theorem label_poly : Poly (fun t : V × Labels V => label t.2 t.1) := by
  let rows : V × Labels V → List (V × Bool) := fun t => (polyPush matching t).flatten
  have hr : Poly rows := (Poly.push v₀ (v₀,(v₀,false)) (poly_matching eqCost)).compose Easy.flatten.poly
  have hd : Poly (fun t : V × Labels V => [(t.1,false)]) :=
    (Poly.pair (show Poly (fun t : V × Labels V => (t.1,false)) by fun_prop)
      (IntegerMultiplication.Code.Poly.const ([] : List (V × Bool)))).compose Poly.cons
  have H := (hr.app hd).compose (Iter.leader (v₀,false)).poly
  simpa only [rows, matching_head v₀] using H

include eqCost in
private theorem rewrite_poly : Poly (rewriteRow (V:=V)) := by
  let X := ((V × Bool) × (V × Bool) × Bool) × Triple V
  have b : Poly (fun x : Bool × Bool => x.1 ^^ x.2) := (Easy.finite _).poly
  have test : Poly (fun x : X => decide (x.2.2.1 = x.1.2.1.1)) :=
    (show Poly (fun x : X => (x.2.2.1, x.1.2.1.1)) by fun_prop).compose eqCost
  have bits : Poly (fun x : X => ((x.1.1.2,x.1.2.1.2))) := by fun_prop
  have t₂ := ((bits.compose b).pair (show Poly (fun x : X => x.1.2.2) by fun_prop)).compose b
  have t₃ := ((show Poly (fun x : X => x.2.2.2) by fun_prop).pair t₂).compose b
  exact Poly.pair (by fun_prop) (Poly.choose test (Poly.pair (by fun_prop) t₃) (by fun_prop))

include eqCost v₀ in
theorem joinLabels_poly : Poly (fun t : Labels V × Triple V => joinLabels (asEq t.2) t.1) := by
  let X := Labels V × Triple V
  have leftCost : Poly (fun t : X => label t.1 t.2.1) :=
    (show Poly (fun t : X => (t.2.1,t.1)) by fun_prop).compose (label_poly v₀ eqCost)
  have rightCost : Poly (fun t : X => label t.1 t.2.2.1) :=
    (show Poly (fun t : X => (t.2.2.1,t.1)) by fun_prop).compose (label_poly v₀ eqCost)
  have parameters := leftCost.pair (rightCost.pair (show Poly (fun t : X => t.2.2.2) by fun_prop))
  have h := (parameters.pair (show Poly (fun t : Labels V × Triple V => t.1) from Easy.fst.poly)).compose
    (Poly.push ((v₀,false),(v₀,false),false) (v₀,v₀,false) (rewrite_poly eqCost))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  unfold joinLabels polyPush
  apply List.map_congr_left
  intro row _
  by_cases h : row.2.1 = (label t.1 t.2.2.1).1 <;> simp [asEq,rewriteRow,amend,h]

private theorem label_small {B : ℕ} {t : Labels V} (ht : Small B t) {v : V} (hv : size v ≤ B) :
    size (label t v).1 ≤ B := by
  unfold label
  cases h : t.lookup v with
  | none => exact hv
  | some q =>
    obtain ⟨s,u,hh,_⟩ := List.lookup_eq_some_iff.mp h
    have hm : (v,q) ∈ t := by simp [hh]
    exact (ht _ hm).2

private theorem small_join {B : ℕ} {t : Labels V} (ht : Small B t) (e : Triple V)
    (he : size e.1 ≤ B) : Small B (joinLabels (asEq e) t) := by
  intro _ hm
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hm
  refine ⟨(ht _ hrow).1,?_⟩
  simp only [amend]
  split
  · exact label_small ht he
  · exact (ht _ hrow).2

private theorem small_run {B : ℕ} (es : List (Triple V)) (hes : ∀ e ∈ es, size e.1 ≤ B)
    (t : Labels V) (ht : Small B t) : Small B (compileEquations (es.map asEq) t) := by
  induction es generalizing t with
  | nil => exact ht
  | cons e es ih =>
    exact ih (fun e he => hes e (by simp [he])) _ (small_join ht e (hes e (by simp)))

omit [DecidableEq V] in
private theorem small_bound {B : ℕ} (t : Labels V) (ht : Small B t) :
    size t ≤ t.length * (2*B+4) + 1 := by
  induction t with
  | nil => simp
  | cons row tl ih =>
    have a := ht row (by simp)
    have b := ih (fun v hv => ht v (by simp [hv]))
    rcases a with ⟨ha,hb⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, size_cons, size_prod, size_bit]
    omega

include eqCost v₀ in
theorem compileEquations_poly :
    Poly (fun t : List (Triple V) × Labels V => compileEquations (t.1.map asEq) t.2) := by
  have fold (es : List (Triple V)) (t : Labels V) : compileEquations (es.map asEq) t =
      es.foldl (fun T e => joinLabels (asEq e) T) t := by simp [compileEquations,List.foldl_map]
  simp_rw [fold]
  apply Poly.fold_left (joinLabels_poly v₀ eqCost) 6 2
  intro t l hl
  rw [← fold]
  let B := size t
  have hr : ∀ u ∈ t.2, size u.1 ≤ B ∧ size u.2.1 ≤ B := by
    intro u hu
    have h := size_bel hu
    dsimp [B]
    simp only [size_prod] at h ⊢
    omega
  have he : ∀ e ∈ l, size e.1 ≤ B := by
    intro e h
    have hd := size_bel (hl.subset h)
    dsimp [B]
    simp only [size_prod] at hd ⊢
    omega
  have hb := small_bound _ (small_run l he t.2 hr)
  rw [compile_length] at hb
  have hd := duration t.2
  have ht : t.2.length ≤ B := by change t.2.length ≤ size t.1 + size t.2 + 1; omega
  apply hb.trans
  change _ ≤ 6*(B+1)^2
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right (2*B+4) ht) 1).trans (by nlinarith)

include eqCost v₀ in
theorem prepareControls_poly : Poly (prepareControls (V := V)) := by

  have band : Poly (fun x : Bool × Bool => x.1 && x.2) := (Easy.finite _).poly
  have beq : Poly (fun x : Bool × Bool => decide (x.1 = x.2)) := (Easy.finite _).poly
  have bXor : Poly (fun x : Bool × Bool => x.1 ^^ x.2) := (Easy.finite _).poly
  have eq₁ := (show Poly (fun x : (Bool × V) × (Bool × V) => (x.1.1,x.2.1)) by fun_prop).compose beq
  have eq₂ := (show Poly (fun x : (Bool × V) × (Bool × V) => (x.1.2,x.2.2)) by fun_prop).compose eqCost
  have heq : Poly (fun x : (Bool × V) × (Bool × V) => decide (x.1 = x.2)) := by
    convert (eq₁.pair eq₂).compose band using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    by_cases hf : x.1.1 = x.2.1 <;> by_cases hs : x.1.2 = x.2.2 <;> simp [Prod.ext_iff,hf,hs]
  have bits := (show Poly (fun x : Entry V => (x.1.1,x.2.1)) by fun_prop).compose bXor
  have E : Poly (equationRow (V:=V)) := Poly.pair (by fun_prop) (Poly.pair (by fun_prop) bits)
  have T : Poly (fun x : Entry V => (x.1,x.1,false)) := by fun_prop
  have setup := (Poly.maps _ E).pair (Poly.maps _ T)
  unfold prepareControls initialLabels
  simpa only [List.map_map, Function.comp_def] using
    setup.compose (compileEquations_poly (false,v₀) heq)

end Tape
end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledWord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary word operations for routing tables

P192's stack programs compare both the lengths and the binary values of two words.
The length test ensures that distinct zero-padded keys stay distinct. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication IntegerMultiplication.Code

theorem easyWordHead : Easy (fun l : List Bool => l.headD false) := Code.Iter.leader false

theorem easyWordTail : Easy (fun l : List Bool => l.tail) := by
  have H := Easy.listCase ([] : List Bool) (Easy.snd (X := Bool) (Y := List Bool))
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext l
  cases l <;> rfl

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesCompiler
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem pairKeyEq : Poly (fun t : (Bool × Key) × (Bool × Key) => decide (t.1 = t.2)) := by
  let bEq : Bool × Bool → Bool := fun t => decide (t.1 = t.2)
  have b := (show Poly (fun t : (Bool × Key) × (Bool × Key) => (t.1.1,t.2.1)) by fun_prop).compose
    (Easy.finite bEq).poly
  have w := (show Poly (fun t : (Bool × Key) × (Bool × Key) => (t.1.2,t.2.2)) by fun_prop).compose
    easyWordEq.poly
  convert (b.pair w).compose (Easy.finite (fun t : Bool × Bool => t.1 && t.2)).poly using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  by_cases h : x.1.1 = x.2.1 <;> by_cases k : x.1.2 = x.2.2 <;> simp [Prod.ext_iff,bEq,h,k]

private theorem rawLabels_poly : Poly rawLabels := by
  have cut : Poly (fun w : Key => (w.headD false,w.tail)) := easyWordHead.poly.pair easyWordTail.poly
  have R : Poly unconsRow := (Easy.fst.poly.compose cut).pair (Easy.snd.poly.compose cut)
  exact (Poly.maps _ R).compose (prepareControls_poly [] easyWordEq.poly)

private theorem pick_poly : Poly pick := by
  let T := (Table × Bool) × Row
  have headCost := (show Poly (fun t : T => t.2.1) by fun_prop).compose easyWordHead.poly
  have leftTail := (show Poly (fun t : T => t.2.1) by fun_prop).compose easyWordTail.poly
  have rightTail := (show Poly (fun t : T => t.2.2) by fun_prop).compose easyWordTail.poly
  have port := (IntegerMultiplication.Code.Poly.const false).pair leftTail
  have c := (port.pair (show Poly (fun t : T => t.1.1) by fun_prop)).compose
    (label_poly (false,[]) pairKeyEq)
  have outcome := (headCost.pair c.sndCompose).compose (Easy.finite (fun t : Bool × Bool => t.1 ^^ t.2)).poly
  have ok := (outcome.pair (show Poly (fun t : T => t.1.2) by fun_prop)).compose
    (Easy.finite (fun t : Bool × Bool => decide (t.1=t.2))).poly
  exact Poly.choose ok (((leftTail.pair rightTail).pair (IntegerMultiplication.Code.Poly.const [])).compose Poly.cons)
    (IntegerMultiplication.Code.Poly.const [])

theorem childTable_poly : Poly (fun t : RawTable × Bool => childTable t.1 t.2) := by
  have pre := ((Easy.fst (X:=RawTable) (Y:=Bool)).poly.compose rawLabels_poly).pair (Easy.snd (X:=RawTable) (Y:=Bool)).poly
  have rows := ((pre.pair Easy.fst.poly).compose (Poly.push ([],false) ([],[]) pick_poly)).compose Easy.flatten.poly
  convert rows using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  unfold childTable polyPush
  generalize rawLabels t.1 = L
  induction t.1 with
  | nil => rfl
  | cons w l ih =>
    by_cases h : (w.1.headD false ^^ (label L (false,w.1.tail)).2) = t.2
    · simpa only [List.filter_cons,ite_true, if_true,Bool.false_eq_true,ite_false, if_false,List.map_cons,List.flatten_cons,pick,h,decide_true,Bool.cond_true,
        List.cons_append,List.nil_append,List.cons.injEq,true_and] using congrArg (List.cons (w.1.tail,w.2.tail)) ih
    · simpa only [List.filter_cons,ite_true, if_true,Bool.false_eq_true,ite_false, if_false,List.map_cons,List.flatten_cons,pick,decide_eq_false h,Bool.cond_false,
        List.nil_append] using ih

private theorem bytes_tail (x : Key) : size x.tail ≤ size x := by
  cases x with
  | nil => rfl
  | cons a l => simp; omega

theorem size_childTable_le (t : RawTable) (b : Bool) : size (childTable t b) ≤ size t := by
  unfold childTable
  generalize rawLabels t = L
  induction t with
  | nil => rfl
  | cons row t ih =>
    by_cases h : (row.1.headD false ^^ (label L (false,row.1.tail)).2) = b
    · simp only [List.filter_cons,h,decide_true,ite_true, if_true, List.map_cons,size_cons,size_prod]
      have := bytes_tail row.1
      have := bytes_tail row.2
      omega
    · simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false, if_false,size_cons]
      exact ih.trans (by omega)

theorem size_descend_le (t : RawTable) (path : Key) : size (descend t path) ≤ size t := by
  induction path generalizing t with
  | nil => rfl
  | cons b bits ih => exact (ih (childTable t b)).trans (size_childTable_le t b)

theorem descend_poly : Poly (fun x : Key × RawTable => descend x.2 x.1) := by
  apply Poly.fold_left childTable_poly 1 1
  intro x l _
  simpa [descend] using (size_descend_le x.2 l).trans (show size x.2 ≤ size x+1 by simp; omega)

theorem decisions_poly : Poly decisions := by
  let X := (RawTable × Key) × Key
  have T := ((show Poly (fun x : X => (x.1.2,x.1.1)) by fun_prop).compose descend_poly).compose rawLabels_poly
  have side (b : Bool) : Poly (fun x : X => (label (rawLabels (descend x.1.1 x.1.2)) (b,x.2)).2) :=
    ((((IntegerMultiplication.Code.Poly.const b).pair (show Poly (fun x : (RawTable × Key) × Key => x.2) from Easy.snd.poly)).pair T).compose
      (label_poly (false,[]) pairKeyEq)).sndCompose
  exact (side false).pair (side true)

private theorem switchRow_poly : Poly switchRow := by
  let X := (RawTable × Tally) × Key
  have cuts := (show Poly (fun q : X => (q.1.2,q.2)) by fun_prop).compose (easy_cut Easy.identity).poly
  exact (show Poly (fun q : (RawTable × Tally) × Key => q.2) from Easy.snd.poly).pair
    ((((show Poly (fun q : X => q.1.1) by fun_prop).pair cuts.fstCompose).pair
      (cuts.sndCompose.compose easyWordTail.poly)).compose decisions_poly)

private theorem switchLayer_poly : Poly switchLayer := by
  have h : Poly (fun x : (RawTable × Tally) × Row => switchRow (x.1,x.2.1)) :=
    (show Poly (fun x : (RawTable × Tally) × Row => (x.1,x.2.1)) by fun_prop).compose switchRow_poly
  exact (Poly.identity.pair Easy.fst.poly).compose (Poly.push ([],[]) ([],[]) h)

theorem generateTables_poly : Poly generateTables :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose
    (Poly.push [] [] switchLayer_poly)

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRead
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem asLabels_poly (side : Bool) : Poly (asLabels side) := by
  apply Poly.maps
  cases side
  · exact Easy.fst.poly.pair ((IntegerMultiplication.Code.Poly.const []).pair (Easy.snd.compose Easy.fst).poly)
  · exact Easy.fst.poly.pair ((IntegerMultiplication.Code.Poly.const []).pair (Easy.snd.compose Easy.snd).poly)

private theorem read_labels (side : Bool) (l : Layer) (x : List Bool) :
    (label (asLabels side l) x).2 =
      let r := (l.lookup x).getD (false,false)
      if side then r.2 else r.1 := by
  induction l with
  | nil => cases side <;> rfl
  | cons r l ih =>
    obtain ⟨k,v⟩ := r
    by_cases hx : x = k
    · simp [asLabels,label,hx]
    · simpa only [label,asLabels,List.map_cons,List.lookup_cons,Bool.beq_eq_decide_eq,decide_eq_false hx]
        using ih

/-- One fixed tape program reads either control bit at arbitrary depth and width. -/
theorem switchBit_poly : Poly switchBit := by
  have layer := (show Poly (fun q : ReadInput => (q.1,q.2.2.1)) by fun_prop).compose
    (Iter.facile ([] : Layer)).poly
  have col (side : Bool) := ((show Poly (fun q : ReadInput => q.2.2.2) by fun_prop).pair
    (layer.compose (asLabels_poly side))).compose (label_poly [] easyWordEq.poly).sndCompose
  convert Poly.choose (show Poly (fun q : ReadInput => q.2.1) by fun_prop) (col true) (col false) using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  rcases q with ⟨tables,side,j,x⟩
  cases side <;> simp only [switchBit,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,
    ite_true, if_true,ite_false, if_false,read_labels,Iter.pick,List.headD_eq_head?_getD,List.head?_drop] <;>
    cases tables[j.length]? <;> rfl

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaSwitchProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation of the padded permutation and all its switch bits -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Algorithms.SubexponentialSAT NearSquareRoot NearSquareRoot.Benes IntegerMultiplication.Code
open scoped Classical
noncomputable section

private theorem flag_poly : Poly withFlag :=
  Poly.maps _ (Easy.fst.poly.pair (Easy.snd.poly.pair (IntegerMultiplication.Code.Poly.const false)))

theorem filledTable_poly : Poly filledTable := by
  let row : RawTable × Key → Key × Key := fun p => (p.2,(label (withFlag p.1) p.2).1)
  have lookup := (Easy.snd.poly.pair (Easy.fst.poly.compose flag_poly)).compose
    (label_poly [] easyWordEq.poly)
  exact Poly.push [] [] (Easy.snd.poly.pair lookup.fstCompose : Poly row)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RankProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time rank computation for bounded-length syntax keys -/

namespace OAI.Computability.MultitapeWeakETH.FormulaRanks

open IntegerMultiplication.Code

private theorem cmp_poly (d : ℕ) : Poly (cmp d) := by
  have headP : Easy first := Easy.listCase [] Easy.fst
  have tailP : Easy rest := Easy.listCase [] Easy.snd
  induction d with
  | zero => exact IntegerMultiplication.Code.Poly.const false
  | succ d ih =>
    have l := ((Easy.fst (Y:=Key)).compose headP).poly
    have r := ((Easy.snd (X:=Key)).compose headP).poly
    exact Poly.choose ((l.pair r).compose Iter.small_easy.poly) (IntegerMultiplication.Code.Poly.const true)
      (Poly.choose ((r.pair l).compose Iter.small_easy.poly) (IntegerMultiplication.Code.Poly.const false)
        (((Easy.fst.compose tailP).pair (Easy.snd.compose tailP)).poly.compose ih))

theorem sameKey_poly (d : ℕ) : Poly (sameKey d) :=
  (((cmp_poly d).pair (Easy.exchange.poly.compose (cmp_poly d))).compose Iter.conn_easy.poly).compose Iter.negate.poly

theorem countKeys_poly (d : ℕ) : Poly (countKeys d) := by
  have one := Poly.choose (Easy.exchange.poly.compose (cmp_poly d))
    (IntegerMultiplication.Code.Poly.const [()]) (IntegerMultiplication.Code.Poly.const ([] : Tally))
  exact (Poly.push [] [] one).compose Easy.flatten.poly

end OAI.Computability.MultitapeWeakETH.FormulaRanks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SyntaxProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged formula-site and signed-end key generation -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication IntegerMultiplication.Code
open FormulaRanks

theorem occurrenceKeys_poly : Poly occurrenceKeys := by
  have expand : Poly (fun c : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key => c.map (· :: c)) :=
    Easy.clone.poly.compose (Poly.push [] [] (Easy.exchange.poly.compose Easy.cons.poly))
  exact (Poly.maps _ expand).compose Easy.flatten.poly

private theorem variable_poly : Poly variableDigit := by
  have pred : Easy predecessor := Easy.listCase [] Easy.snd
  have div := ((Iter.leader ([] : Tally)).compose pred).compose Carry.halfCost.fstCompose
  exact ((Easy.const ()).pair div).compose Easy.cons |>.poly

theorem asSlot_poly : Poly asSlot :=
  (variable_poly.pair (((Easy.const [()]).pair Easy.identity).compose Easy.cons).poly).compose Easy.cons.poly

theorem slotKeys_poly : Poly slotKeys := by
  have sentinel : Poly (fun v : Tally => [() :: v]) := by fun_prop
  exact ((Easy.fst.poly.compose Iter.poly_line).compose (Poly.maps _ sentinel)).app
    ((Easy.snd.poly.compose occurrenceKeys_poly).compose (Poly.maps _ asSlot_poly))

private theorem join_poly : Poly join := by
  unfold join
  fun_prop

theorem sites_poly : Poly sites := (slotKeys_poly.pair Easy.snd.poly).compose join_poly

theorem ends_poly : Poly ends := by
  have w : Poly wires := (slotKeys_poly.pair (Easy.snd.poly.compose occurrenceKeys_poly)).compose join_poly
  exact (w.pair w).compose join_poly

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CyclicKeys
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the next equality-wire address by a bounded-key scan -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication.Code FormulaRanks
open scoped Classical
noncomputable section

theorem selectWith_poly {A : Type} [Codec A] (a : A) {test : A × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key → Bool} (h : Poly test) :
    Poly (selectWith test) := by
  have emit : Poly (fun p : A × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key => bif test p then [p.2] else []) :=
    Poly.choose h (by fun_prop) (IntegerMultiplication.Code.Poly.const [])
  convert (Poly.push a [] emit).compose Easy.flatten.poly using 1
  all_goals try with_reducible_and_instances rfl
  funext ⟨v,cs⟩
  change cs.filter _ = (cs.map _).flatten
  induction cs with
  | nil => rfl
  | cons x cs ih => cases e : test (v,x) <;> simp [e,ih]

private theorem sameVariable_poly : Poly sameVariable :=
  (((Easy.fst.compose (Iter.leader [])).pair (Easy.snd.compose (Iter.leader []))).compose Iter.linked).poly

theorem variableSlots_poly : Poly variableSlots := selectWith_poly [] sameVariable_poly

private theorem nextRank_poly : Poly nextRank := by
  have inc : Easy (fun q : Tally × Body => ()::q.1) := (Easy.const () |>.pair Easy.fst).compose Easy.cons
  exact Poly.choose ((inc.pair Easy.snd).compose Iter.small_easy).poly inc.poly
    (IntegerMultiplication.Code.Poly.const [])

private theorem matchesRank_poly (d : ℕ) : Poly (matchesRank d) :=
  (((Easy.snd.pair (Easy.fst.compose Easy.snd)).poly.compose (countKeys_poly d)).pair
    (Easy.fst.compose Easy.fst).poly).compose Iter.linked.poly

theorem advance_poly : Poly advance := by
  have xs := variableSlots_poly
  have r := ((((Easy.fst.poly.pair xs).compose (countKeys_poly 6)).pair xs).compose nextRank_poly)
  exact ((((r.pair xs).pair xs).compose (selectWith_poly (([] : Tally),([] : Body)) (matchesRank_poly 6))).compose
    (Iter.leader ([] : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key)).poly)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EndpointProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing signed wire endpoints and their address fields -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication IntegerMultiplication.Code FormulaRanks

private theorem left_poly : Poly left :=
  (((Iter.leader ([] : Tally)).pair (Easy.const [()])).compose Iter.linked).poly

private theorem tail_poly : Poly tail := (Easy.listCase [] Easy.snd).poly

theorem owner_poly : Poly owner := by
  have w := (Easy.snd (X:=Body)).poly.compose tail_poly
  have p := w.compose tail_poly
  have tag (i : Tally) {f : Body × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key → _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key} (h : Poly f) :
      Poly (fun q => i :: f q) := ((IntegerMultiplication.Code.Poly.const i).pair h).compose Easy.cons.poly
  exact Poly.choose (Easy.snd.poly.compose left_poly)
    (tag [()] (Poly.choose (w.compose left_poly) p (p.compose asSlot_poly)))
    (Poly.choose (w.compose left_poly) (tag [()] ((p.pair Easy.fst.poly).compose advance_poly))
      (tag [(),()] (p.compose tail_poly)))

theorem field_poly : Poly field :=
  (Bits.easy_resize (Easy.fst.pair (Easy.snd.compose Carry.easy_chart))).poly

theorem swap_poly : Poly swapEnd :=
  ((Poly.choose left_poly (IntegerMultiplication.Code.Poly.const [(),()]) (IntegerMultiplication.Code.Poly.const [()])).pair tail_poly).compose Easy.cons.poly

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_AddressProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the permuted address of every half-wire from the formula -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication.Code FormulaRanks NearSquareRoot.Benes
open scoped Classical
noncomputable section

private theorem atOwner_poly : Poly atOwner := by
  have own := (show Poly (fun q : (Body × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key) × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key => (q.1.1,q.2)) by fun_prop).compose owner_poly
  exact (own.pair (Easy.fst.compose Easy.snd).poly).compose (sameKey_poly 7)

theorem address_poly : Poly address := by
  have slotsP : Poly (fun q : Context × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key => q.1.2.1) := by fun_prop
  have sitesP : Poly (fun q : Context × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key => q.1.2.2.1) := by fun_prop
  have endsP : Poly (fun q : Context × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key => q.1.2.2.2) := by fun_prop
  have v := (slotsP.pair Easy.snd.poly).compose owner_poly
  have loc := (((slotsP.pair v).pair endsP).compose (selectWith_poly (([] : Body),([] : _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key)) atOwner_poly))
  exact (((Easy.fst.compose Easy.fst).poly.pair ((v.pair sitesP).compose (countKeys_poly 7))).compose field_poly).app
    ((((Easy.const (tally 2)).poly).pair ((Easy.snd.poly.pair loc).compose (countKeys_poly 8))).compose field_poly)

theorem context_poly : Poly context :=
  Easy.fst.poly.pair ((Easy.snd.poly.compose slotKeys_poly).pair
    ((Easy.snd.poly.compose sites_poly).pair (Easy.snd.poly.compose ends_poly)))

variable {n k : ℕ} (F : SAT.CNF (Fin n)) (wd : SAT.WidthAtMost 3 F)

theorem rows_poly : Poly rows := by
  have row := address_poly.pair ((Easy.fst.poly.pair (Easy.snd.poly.compose swap_poly)).compose address_poly)
  exact (context_poly.pair (Easy.snd.poly.compose ends_poly)).compose
    (Poly.push (([] : Tally),([] : Body),([] : Body),([] : Body)) [] row)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local histories of placed wire kernels

A term of (7.1) sends each complete old vertex to one new vertex. At a fixed
new vertex the recursive expansion visits precisely this placement fiber and
its local maps and fields. For a selected sequence of terms, Theorem 7.1 bounds
both the occurrence count and the largest field or individual map-entry degree
by exponentiating a constant per compressor block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open scoped Classical

end NetworkKernel

namespace Compression

open NetworkKernel
open scoped Classical

variable {a b g n : ℕ}

variable {R : Type*} [CommSemiring R] {X : State a g}

namespace StateExecution

omit [CommSemiring R] in
private theorem chain_input_mono {N Y : Network} (chain : TermChain R N Y) {C W W' : ℕ}
    (h : chain.Bounded C W) (hle : W ≤ W') : chain.Bounded C W' := by
  cases chain with
  | done => trivial
  | more t rec tail =>
    exact ⟨h.1, h.2.1.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hle)), h.2.2⟩

omit [CommSemiring R] in
private theorem cast_bounded {N Y Z : Network} (h : N = Y) (chain : TermChain R Y Z) {C W : ℕ}
    (hb : chain.Bounded C W) : (h.symm ▸ chain : TermChain R N Z).Bounded C W := by
  cases h
  exact hb

theorem termChain_bounded (E : StateExecution R b n X) (rec : E.Records) {C : ℕ}
    (hb : E.Bounded C rec) (z : E.Choices) : (E.termChain rec z).Bounded C X.maxWireWidth := by
  induction E with
  | done => trivial
  | more p tail ih =>
    obtain ⟨hpass, htail⟩ := hb
    obtain ⟨hc, hw, hnext⟩ := hpass z.1
    exact ⟨hc, hw, cast_bounded (p.output_eq z.1) _
      (chain_input_mono _ (ih z.1 (rec.2 z.1) (htail z.1) z.2) hnext)⟩

end StateExecution
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordIncidenceLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared incidence columns between compressor levels

The same slot numbering serves cursor, shrink and refresh states. This module records the
three actual columns independently of the three base columns. A packed six-column layout
assigns each cell a distinct address for the entire state, including at every parallel slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IncidenceDirectory

open BurstRAM Compression CursorRAM

variable {w a l : ℕ}

theorem Represents.actual {T : IncidenceDirectory w} {X : State a l} {m : Memory w}
    (h : T.Represents X m) : T.ActualColumns X m := ⟨h.actualOut,h.actualIn,h.width⟩

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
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
-- module Solutions.OAIQ684.VPVNP_PairTraversalRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Storing placement-fiber rows for the depth-first traversal

In Section 13 and Appendix E of *VP and VNP differ over every field*, each
position has a bounded row listing its immediate old positions. Here the
first two words of a row store its child-list address and count. The remaining
cells hold the actual older descriptor addresses in the reader's order.
Successive layers occupy disjoint intervals, and every row fits in the same
fixed stride, regardless of the wire widths or the chosen branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open BurstRAM BurstRAM.PrivateRAM NetworkKernel LocalHistory Compression
open scoped Fin.CommRing

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}
variable {N Y : Network}

/-- The substep record limit bounds the number of stored words in every
child list, including on branches with parallel arcs or empty placement fibers. -/
theorem stepLayers_capacity (c : TermChain A N Y) (r : ChainParsers κ c) (ords : ChainOrders c)
    (initial : Order N.Site) {cap W : ℕ} (hb : c.Bounded cap W) :
    ∀ L ∈ stepLayers c r ords initial, ∀ i, (L.ids i).length ≤ cap := by
  classical
  induction c generalizing W with
  | done => simp [stepLayers]
  | more t data tail ih =>
    intro L hL
    rcases List.mem_cons.mp hL with rfl | ht
    · intro i
      let v := ords.1.entries i
      have hs := Fintype.card_congr (r.1.order.children v).entries
      rw [Fintype.card_fin] at hs
      change (List.ofFn _).length ≤ cap
      rw [List.length_ofFn]
      exact hs.trans_le ((Nat.le_add_left _ _).trans (hb.1 v))
    · exact ih r.2 ords.2 ords.1 hb.2.2 L ht

theorem chainLayers_capacity (c : TermChain A N Y) (r : ChainParsers κ c) (ords : ChainOrders c)
    (initial : Order N.Site) {cap W : ℕ} (hb : c.Bounded cap W) :
    ∀ L ∈ chainLayers c r ords initial, ∀ i, (L.ids i).length ≤ cap := by
  intro L hL
  rcases List.mem_cons.mp hL with rfl | ht
  · exact fun _ => Nat.zero_le _
  · exact stepLayers_capacity c r ords initial hb _ ht

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalBuildExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native construction of all depth-first traversal rows

The raw preimage records from Appendix E are translated layer by layer.
Every native pass reads identifiers below the descriptor arena, and writes
only the live words of its own row. Consequently the raw inputs and the
completed older layers survive. The final memory is precisely the image
used by the depth-first traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open BurstRAM CompressorRecords
open scoped Fin.CommRing

variable {w : ℕ}

section Selected

open LocalHistory NetworkKernel Compression

variable {k A : Type*} [Field k] [CommRing A] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → A) (hf : B.IsSolution f) {lanes : ℕ} (T : ℕ)
variable (hT : T * S.laneBits ≤ lanes) (X : State (S.degreeExponent 0) lanes)
variable (z : (B.execute f hf T hT X).Choices)

theorem selected_capacity :
    ∀ L ∈ selectedLayers B f hf T hT X z, ∀ i, (L.ids i).length ≤ B.recordLimit := by
  let E := B.execute f hf T hT X
  let data := B.records f hf T hT X
  have hb := Procedure.repeat_recordBounds (B.recordBounds f hf) _ T lanes
    (Nat.add_sub_of_le hT).symm X
  exact chainLayers_capacity (E.termChain data z) (selectedParsers B f hf T hT X z)
    (branchOrders E data z) (siteOrder X) (E.termChain_bounded data hb.1 z)

end Selected

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalNativeLayer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translating the complete preimage directory of a selected term

Every old position occurs in one placement fiber. After the placement scan
has collected those fibers in old-site order, the descriptor builder reads
and translates each identifier once and publishes one header per new site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open NetworkKernel LocalHistory BurstRAM CompressorRecords
open scoped Fin.CommRing

variable {w : ℕ} {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}
variable {N : Network} {t : Term A N}

private theorem valid_owner {n : ℕ} {pub : Fin 6 → Word w}
    (h : (pub 2).val = n) (i : Fin n) : (i.val : Word w) < pub 2 := by
  change i.val % (2 ^ w) < (pub 2).val
  have hi : i.val < (pub 2).val := h ▸ i.isLt
  rw [Nat.mod_eq_of_lt (hi.trans (pub 2).isLt)]
  exact hi

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

/-- The whole source row, including any unused slots, is below the next layer's base.
The corresponding count is strictly below that base even if the row capacity is zero. -/
theorem preimage_input_before {pub : Fin 6 → Word w} {base : ℕ} (regions : RowRegions pub)
    (inputEnd : (pub 5).val + (pub 2).val * (pub 4).val ≤ base) {v : Word w}
    (hv : v < pub 2) : (countAt pub v).val < base ∧ (rowAt pub v).val + (pub 4).val ≤ base := by
  rw [countAt_val regions hv, rowAt_val regions hv]
  have before := regions.countsBeforeRows
  have room := Nat.mul_le_mul_right (pub 4).val (show v.val + 1 ≤ (pub 2).val from hv)
  rw [Nat.succ_mul] at room
  change v.val < (pub 2).val at hv
  omega

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalSelectedOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The order of placement fibers throughout a selected compressor branch

The shrink and refresh readers both enumerate children in the numerical order
of the preceding state. Joining procedures and repeating the compression block
preserve these orders along each branch of the selected kernel history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castParsers)

private theorem branch_ordered {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses κ) (r : ExecutionReaders E W) (rec : E.Records) (z : E.Choices)
    (h : ExecutionOrders E W r) :
    OrderedChildren (E.termChain rec z) (branchParsers E W r rec z)
      (branchOrders E rec z) (siteOrder X) := by
  induction E with
  | done => trivial
  | more p tail ih =>
    refine ⟨h.1.1 z.1, ?_⟩
    have htail := ih z.1 (W.2 z.1) (r.2 z.1) (rec.2 z.1) z.2 (h.2 z.1)
    let c := (tail z.1).termChain (rec.2 z.1) z.2
    let parsers := branchParsers (tail z.1) (W.2 z.1) (r.2 z.1) (rec.2 z.1) z.2
    let orders := branchOrders (tail z.1) (rec.2 z.1) z.2
    have transport {N M Y : Network} (e : N = M) (d : TermChain R M Y)
        (pars : ChainParsers κ d) (ord : ChainOrders d) (s : Order M.Site)
        (hd : OrderedChildren d pars ord s) :
        OrderedChildren (e.symm ▸ d : TermChain R N Y) (castParsers e.symm d pars)
          (castOrders e d ord) (e.symm ▸ s) := by
      cases e
      exact hd
    exact transport (p.output_eq z.1) c parsers orders (siteOrder (p.next z.1)) htail

private theorem executionOrdered_bind {a g b n b' n' : ℕ} {X : State a g}
    (E : StateExecution R b n X)
    (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (W : E.MapWitnesses κ) (V : ∀ z, (f z).MapWitnesses κ)
    (r : ExecutionReaders E W) (s : ∀ z, ExecutionReaders (f z) (V z))
    (h : ExecutionOrders E W r) (hs : ∀ z, ExecutionOrders (f z) (V z) (s z)) :
    ExecutionOrders (E.bind f) _ (bindReaders E f W V r s) := by
  induction E with
  | done => exact hs ()
  | more _ _ ih =>
    exact ⟨h.1, fun i => ih i _ (W.2 i) _ (r.2 i) _ (h.2 i) (fun z => hs ⟨i, z⟩)⟩

variable {a b l d : ℕ} {μ : ℝ}

private theorem procedureOrdered_id (a : ℕ) (κ : L → R) :
    procedureOrdered (ProcedureReaders.id a κ) := by
  intro g n h X
  have eqn := h.trans (Nat.zero_add g)
  subst g
  trivial

private theorem procedureOrdered_ofPass {A : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) (hA : 0 ≤ A)
    (f : ∀ g (X : State a (l + g)), StatePass R X b g)
    (hc : ∀ g X (i : (f g X).step.Choice), X.positions = d * ((f g X).next i).positions)
    (he : ∀ g X (i : (f g X).step.Choice),
      ((f g X).next i).energy ≤ μ * X.energy + A * (X.positions : ℝ) ^ 2)
    (W : ∀ g X, (f g X).MapWitnesses κ) (r : ∀ g X, PassReaders (f g X) (W g X))
    (hr : ∀ g X, PassOrders (r g X)) :
    procedureOrdered (ProcedureReaders.ofPass hd hμ hA f hc he W r) := by
  intro g n h X
  subst n
  exact ⟨hr g X, fun _ => trivial⟩

private theorem procedureOrdered_seq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ}
    {Q : Procedure R b c l' d' ν} {W : P.MapWitnesses κ} {V : Q.MapWitnesses κ}
    {r : ProcedureReaders P W} {s : ProcedureReaders Q V}
    (hr : procedureOrdered r) (hs : procedureOrdered s) : procedureOrdered (r.seq s) :=
  fun g n eqn X =>
    let E := P.run (l' + g) n (eqn.trans (Nat.add_assoc l l' g)) X
    executionOrdered_bind E _ _ _ _ _ (hr _ _ _ X) (fun z => hs _ _ _ (E.finalState z))

private theorem procedureOrdered_reindex {a' b' l' d' : ℕ} {μ' : ℝ} {P : Procedure R a b l d μ}
    {W : P.MapWitnesses κ} {r : ProcedureReaders P W} (hr : procedureOrdered r)
    {ha : a = a'} {hb : b = b'} {hl : l = l'} {hd : d = d'} {hμ : μ = μ'} :
    procedureOrdered (r.reindex (ha := ha) (hb := hb) (hl := hl) (hd := hd) (hμ := hμ)) := by
  subst a' b' l' d' μ'
  exact hr

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

variable {k : Type*} [Field k] (S : BlockSchedule k)

private theorem prefix_ordered (shrink : S.ShrinkProcedures R)
    (W : ∀ i, (shrink i).MapWitnesses κ) (r : ∀ i, ProcedureReaders (shrink i) (W i))
    (hr : ∀ i, procedureOrdered (r i)) (j : ℕ) (hj : j ≤ S.steps) :
    procedureOrdered (prefixReaders S shrink W r j hj) := by
  induction j with
  | zero =>
    simp only [prefixReaders, prefixWitnesses, BlockSchedule.shrinkPrefix]
    exact procedureOrdered_reindex (procedureOrdered_id _ κ)
  | succ j ih =>
    simp only [prefixReaders, prefixWitnesses, BlockSchedule.shrinkPrefix]
    exact procedureOrdered_reindex (procedureOrdered_seq (ih (Nat.le_of_succ_le hj))
      (procedureOrdered_reindex (hr ⟨j, hj⟩)))

private theorem assemble_ordered (shrink : S.ShrinkProcedures R) (refresh : S.RefreshProcedure R)
    (W : ∀ i, (shrink i).MapWitnesses κ) (V : refresh.MapWitnesses κ)
    (r : ∀ i, ProcedureReaders (shrink i) (W i)) (s : ProcedureReaders refresh V)
    (h : ∀ i, procedureOrdered (r i)) (hs : procedureOrdered s) :
    procedureOrdered (assembleReaders S shrink refresh W V r s) := by
  unfold assembleReaders
  exact procedureOrdered_reindex (procedureOrdered_seq
    (procedureOrdered_reindex (prefix_ordered S shrink W r h S.steps le_rfl)) hs)

private theorem repeat_ordered {P : Procedure R a a l d μ} {W : P.MapWitnesses κ}
    {r : ProcedureReaders P W} (hr : procedureOrdered r) (g T n : ℕ)
    (h : n = T * l + g) (X : State a n) :
    ExecutionOrders (P.repeatExecution g T n h X) _ (repeatReaders r g T n h X) := by
  induction T generalizing n with
  | zero =>
    have hn : n = g := by simpa using h
    subst g
    trivial
  | succ t ih =>
    let E := P.run (t * l + g) n (by rw [h, Nat.succ_mul]; omega) X
    exact executionOrdered_bind E _ _ _ _ _ (hr _ _ _ X) (fun z => ih _ rfl (E.finalState z))

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

private theorem shrinkPass_ordered (i : Fin S.steps) {g n : ℕ}
    (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) :
    PassOrders (shrinkPassReaders B f hf i h X) := by
  subst n
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

private theorem block_ordered : procedureOrdered (blockReaders B f hf) := by
  apply assemble_ordered
  · intro i
    apply procedureOrdered_ofPass
    exact fun g X => shrinkPass_ordered B f hf i (packingLaneBits_add _ g) X
  · apply procedureOrdered_ofPass
    intro g X
    exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

/-- The actual slot orders on both sides of every visit, through all
repetitions of the shrinking and degree-refresh block. -/
theorem execute_readerOrders {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n)
    (X : State (S.degreeExponent 0) n) :
    ExecutionOrders (B.execute f hf T h X) _
      (repeatReaders (blockReaders B f hf) _ T n (Nat.add_sub_of_le h).symm X) :=
  repeat_ordered (block_ordered B f hf) _ T n (Nat.add_sub_of_le h).symm X

/-- In the actual repeated compressor, each local reader visits old positions in the
same order as a scan by their numerical identifiers. -/
theorem selectedParsers_ordered {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n)
    (X : State (S.degreeExponent 0) n) (z : (B.execute f hf T h X).Choices) :
    let E := B.execute f hf T h X
    let recs := B.records f hf T h X
    OrderedChildren (E.termChain recs z) (selectedParsers B f hf T h X z)
      (branchOrders E recs z) (siteOrder X) :=
  branch_ordered _ _ _ _ _
    (execute_readerOrders B f hf T h X)

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalStageSize
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor storage along the compression schedule

The descriptor arena begins with the cursor input sites, followed by one row
for every output site of every selected elementary pass. The selected pass
origins identify those counts with the actual shrink and refresh outputs.
Neither pass increases the number of sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open NetworkKernel LocalHistory Compression CompressorRecords

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

private theorem stepLayers_ordered {N Y : Network} (c : TermChain A N Y) (r : ChainParsers κ c)
    (orders : ChainOrders c) (initial : Order N.Site) (h : OrderedChildren c r orders initial) :
    stepLayers c r orders initial = placementLayers c orders initial := by
  induction c with
  | done => rfl
  | more t data tail ih =>
    refine congrArg₂ List.cons ?_ (ih r.2 orders.2 orders.1 h.2)
    unfold stepLayer placementLayer
    congr 1
    funext i
    let v := orders.1.entries i
    exact congrArg (fun (s : Order (t.Preimage v)) =>
      List.ofFn fun j => (initial.entries.symm (s.entries j).val).val) (h.1 v)

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castOrders)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

omit [CommRing A] in
private theorem cast_placementLayers {N M Y : Network} (e : N = M) (c : TermChain A M Y)
    (orders : ChainOrders c) (initial : Order M.Site) :
    placementLayers (e.symm ▸ c : TermChain A N Y) (castOrders e c orders) (e.symm ▸ initial) =
      placementLayers c orders initial := by cases e; rfl

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → A) (hf : B.IsSolution f)

private theorem collect_placementLayers {a g b n : ℕ} {X : State a g} (E : StateExecution A b n X)
    (W : E.MapWitnesses f) (r : ExecutionReaders E W) (o : PassOrigins B f hf E)
    (data : E.Records) (z : E.Choices) :
    placementLayers (E.termChain data z) (branchOrders E data z) (siteOrder X) =
      (collectLevels B f hf E W r o z).map (levelLayer B f hf) := by
  induction E with
  | done => rfl
  | more p tail ih =>
    let c := (tail z.1).termChain (data.2 z.1) z.2
    let orders := branchOrders (tail z.1) (data.2 z.1) z.2
    let next := siteOrder (p.next z.1)
    let e := p.output_eq z.1
    refine congrArg₂ List.cons rfl ?_
    exact (cast_placementLayers e c orders next).trans
      (ih z.1 (W.2 z.1) (r.2 z.1) (o.2 z.1) (data.2 z.1) z.2)

variable {lanes : ℕ} (T : ℕ) (hT : T * S.laneBits ≤ lanes)
variable (X : State (S.degreeExponent 0) lanes) (z : (B.execute f hf T hT X).Choices)

/-- Every row and every child identifier, in scan order, is determined by
the corresponding concrete level of the compressor. -/
theorem selectedLayers_eq_levels :
    selectedLayers B f hf T hT X z =
      leafLayer (siteOrder X) :: (executeLevels B f hf T hT X z).map (levelLayer B f hf) := by
  apply congrArg (List.cons (leafLayer (siteOrder X)))
  exact (stepLayers_ordered _ _ _ _ (selectedParsers_ordered B f hf T hT X z)).trans
    (collect_placementLayers B f hf _ _ _ _ _ _)

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalRoles
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing local vertex visits by their actual compressor pass

A cursor input is visited as a leaf. Each later descriptor belongs to the
output of a particular selected shrinking or refresh pass. Its tag comes from
that pass's origin before the state and its term are erased to a history.
The resulting tagged layers retain the same order and placement fibers as the
selected local parsers used by the native depth-first traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRoles

open CompressorRecords Compression LocalHistory TraversalRows BurstRAM
open scoped Fin.CommRing

theorem Role.code_le_two (r : Role) : r.code ≤ 2 := by cases r <;> decide

end PairSimulation.TraversalRoles

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling all half-wire arguments of a child

A finite scan enters the width and guess block at each of the old site's
outgoing slots, then its incoming slots. The fixed slot ordinal is added
to the first physical port. The destination cursor advances by the width
actually read at that port. The scan consumes exactly the semantic child
payload and leaves it in one private interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildSlots

open BurstRAM BurstRAM.PrivateRAM Compression CompressorRecords LocalHistory
open scoped Fin.CommRing

variable {w p r k a g : ℕ}

variable {X : State a g} {u : X.network.Site} {T : IncidenceDirectory w} {m : Memory w}
variable {M : Machine w p r k}
  {reg : Fin 9 ↪ Fin r}
variable {port : Fin (2 ^ a) → Fin k}
  {ret : Fin p}

theorem bits_all (h : X.network.Half u) :
    bits X u (fun i ↦ fieldBits X u h i.1 i.2) (slots (2 ^ a)) = packed X u h := by
  simp [bits,slots,packed,fields,List.flatMap_def,Function.comp_def]

end PairSimulation.NodeArguments.ChildSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered arguments at the child addresses in a descriptor row

Each child keeps its old site number, its actual outgoing and incoming
half-wire coordinates, and its absolute DFS node. Machine writes to these
addresses give the same scratch update as the logical list of packets.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open BurstRAM BurstRAM.PrivateRAM LocalHistory Compression TraversalRows DFS
open scoped Fin.CommRing

variable {w a g endAddr : ℕ} (X : State a g)

theorem Child.payload_ofHalf (u : X.network.Site) (h : X.network.Half u) :
    (Child.ofHalf X u h).payload X = packed X u h := ChildSlots.bits_all h

private theorem field_lengths (u : X.network.Site)
    (data : (i : Bool × Fin (2 ^ a)) → Fin (X.halfWidth u i.1 i.2) → Bool)
    (slots : List (Bool × Fin (2 ^ a))) :
    (ChildSlots.bits X u data slots).length = ChildSlots.length X u slots := by
  simp [ChildSlots.bits, ChildSlots.length, List.flatMap_def, Function.comp_def]

theorem Child.payload_length (v : Child X) :
    (v.payload X).length = ChildSlots.length X v.site (ChildSlots.slots (2 ^ a)) :=
  field_lengths X v.site v.data _

/-- Any complete prefix is a possible independent assignment to the half-wire
fields. Width-zero fields contribute an empty segment. -/
private theorem choose_slots (u : X.network.Site) (slots : List (Bool × Fin (2 ^ a)))
    (nd : slots.Nodup) (bs : List Bool) (h : ChildSlots.length X u slots ≤ bs.length) :
    ∃ data, ChildSlots.bits X u data slots ++ bs.drop (ChildSlots.length X u slots) = bs := by
  classical
  induction slots generalizing bs with
  | nil => exact ⟨fun _ _ => false, rfl⟩
  | cons i rest ih =>
    let n := X.halfWidth u i.1 i.2
    have hl : ChildSlots.length X u (i :: rest) = n + ChildSlots.length X u rest := by
      simp [ChildSlots.length, n]
    obtain ⟨tail, ht⟩ := ih (List.nodup_cons.mp nd).2 (bs.drop n) (by rw [hl] at h; simp; omega)
    have hn : n ≤ bs.length := (Nat.le_add_right _ _).trans (hl ▸ h)
    let head : Fin n → Bool := fun j => bs[j.val]'(j.isLt.trans_le hn)
    let d := Function.update tail i head
    have he : List.ofFn head = bs.take n := by
      apply List.ext_getElem (by simp [hn])
      intros
      simp [head]
    have same : ChildSlots.bits X u d rest = ChildSlots.bits X u tail rest := by
      unfold ChildSlots.bits
      simp only [List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro j hj
      rw [show d j = tail j from Function.update_of_ne
        (fun (eqn : j = i) => (List.nodup_cons.mp nd).1 (eqn ▸ hj)) ..]
    refine ⟨d, ?_⟩
    change (List.ofFn (d i) ++ ChildSlots.bits X u d rest) ++ _ = _
    rw [show d i = head from Function.update_self .., he, same, hl, List.append_assoc,
      ← List.drop_drop, ht, List.take_append_drop]

/-- Split off precisely one full child's half-wire packet from an arbitrary tape. -/
theorem choose_payload (u : X.network.Site) (bs : List Bool)
    (h : ChildSlots.length X u (ChildSlots.slots (2 ^ a)) ≤ bs.length) :
    ∃ d : Child X, d.site = u ∧ d.payload X ++ bs.drop (d.payload X).length = bs := by
  have nd : (ChildSlots.slots (2 ^ a)).Nodup := by
    rw [ChildSlots.slots, List.nodup_append]
    refine ⟨List.nodup_ofFn.mpr (fun _ _ e => congrArg Prod.snd e),
      List.nodup_ofFn.mpr (fun _ _ e => congrArg Prod.snd e), ?_⟩
    intro x hx y hy he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    cases he
  obtain ⟨data, hd⟩ := choose_slots X u _ nd bs h
  let child : Child X := ⟨u, data⟩
  exact ⟨child, rfl, by rw [Child.payload_length]; exact hd⟩

end PairSimulation.NodeArguments.ChildScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationVertexJobs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local choices and exponent increments in DFS visit order

For a fixed final vertex and a choice in its expansion, each descriptor
visit consumes the old half-wire choices and the local kernel choices
once. Its children then use those very half-wires. Splitting the binary
stream this way aligns the row addresses with native depth-first traversal
and the local parameter increments with the final vertex's monomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords Compression DFS
open scoped Classical

variable {A : Type*} [CommRing A] {L : Type} [Fintype L] {κ : L → A} {N Y : Network}

private theorem order_encode {I : Type} (o : Order I) {α : I → Type} (read : ∀ i, ChoiceReader (α i))
    (x : ∀ i, α i) : ((o.reader read).encode x) = (List.ofFn fun j => (read (o.entries j)).encode (x (o.entries j))).flatten := by
  unfold Order.reader ChoiceReader.reindex
  dsimp only
  rw [ChoiceReader.vector_encode]
  rfl

private theorem push_encode {t : Term A N} (r : TermParsers κ t) (P : SiteParsers κ N)
    (v : t.output.Site) (z : t.output.Half v) (x : ((r.push P).witnesses v z).Choice) :
    let q := t.pushChoice P.factors P.witnesses r.witness v z x
    let o := r.order.children v
    ((r.push P).read v z).encode x = r.nodeBits v q.1 z q.2.2 ++
      (List.ofFn fun j => let u := o.entries j; (P.read u.val (q.1 u.val u.prop)).encode (q.2.1 u)).flatten := by
  intro q o
  change _ ++ (_ ++ (o.reader (fun u => P.read u.val (q.1 u.val u.prop))).encode q.2.1) = (_ ++ _) ++ _
  rw [order_encode, List.append_assoc]
  rfl

end PairSimulation.LocalHistory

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
-- module Solutions.OAIQ684.VPVNP_CompressorCompiledResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resident data from the two compiled compressor passes

The selected origin fixes the input state and the type of its choice.
A shrink stores its term, ranking and slot tables together with the
published party header words. A refresh stores its demand and term records,
input and output incidence, and traversal geometry. The chronological
level gives the addresses at which later site workers read these records.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.CompiledResident

open BurstRAM Compression DescriptorSpace PairSimulation PairSimulation.LocalHistory
open SelectedPayloadHistory
open scoped Fin.CommRing

variable {w : ℕ} {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable (workspace : Word w) (positions blocks n : ℕ)
local notation "L" => BlockProgram.layout B workspace.val positions blocks

variable {B f hf workspace positions blocks n}

/-- The child scan's operands are available for every selected pass. -/
theorem child_directory {cur : ℕ} {v : SelectedLevel B f hf} {m : Memory w}
    (h : payload B f hf workspace positions blocks n cur v m) :
    SelectedChildDirectory.Stored B L cur n v.input m := by
  obtain ⟨a,g,b,l,X,p,o,c,bits⟩ := v
  cases o with
  | shrink i eq X =>
    subst eq
    exact ((shrink_payload ..).mp h).child
  | refresh X => exact ((refresh_payload ..).mp h).child

end CompressorRecords.CompiledResident

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTTablePadded
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing padded axis sizes for the routing tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
open IntegerMultiplication.Staff IntegerMultiplication.Strip

theorem padded_poly : Poly padded := by
  let r : Regime Descriptor := ⟨size, send, Dom.base _⟩
  have w : Realizes r (fun d : Descriptor => d.1.length) := by
    change Poly (fun d : Descriptor => tally d.1.length)
    simpa only [recover_tally] using (Easy.fst (X := Tally) (Y := Tally)).poly
  have a : Realizes r (fun d : Descriptor => d.2.length) := by
    change Poly (fun d : Descriptor => tally d.2.length)
    simpa only [recover_tally] using (Easy.snd (X := Tally) (Y := Tally)).poly
  have pow := (Figure.natural 2).repeated w
  have cap := (Figure.natural 2).multiplied (Figure.of_spoken a)
  have hmin : Figure r (fun d : Descriptor => min (2^d.1.length) (2*d.2.length)) := by
    simpa only [min_def_lt] using pow.variant cap (pow.compare_ cap)
  apply hmin.pay
  refine ((Dom.const r.scale 2).mul (Dom.base r.scale)).mono ?_
  intro d
  refine (min_le_right ..).trans (Nat.mul_le_mul_left 2 ?_)
  change d.2.length ≤ size d
  simp only [size_prod, size_tally]
  omega

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_GridProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem siteWidth_poly (b : ℕ) : Poly (siteWidth b) :=
  (Realizes.fix b).times (index_program b)

private theorem capHint_poly (b : ℕ) : Poly (capHint b) :=
  (Realizes.fix (2^(b+2))).times (volume_read.plus (Realizes.fix 1))

private theorem widthWithPorts_poly : Poly widthWithPorts := by unfold widthWithPorts; fun_prop

private theorem allFields_poly : Poly allFields :=
  (Easy.fst.poly.pair (CRTTable.padded_poly.compose Iter.poly_line)).compose (Poly.push [] [] field_poly)

attribute [local irreducible] rows filledTable allFields capHint siteWidth widthWithPorts

theorem prepare_poly (b : ℕ) : Poly (prepare b) := by
  unfold prepare
  have k : Poly (fun q : VolumeInput => siteWidth b q.1) :=
    Easy.fst.poly.compose (siteWidth_poly b)
  have rp : Poly (fun q : VolumeInput => rows (siteWidth b q.1,q.2)) :=
    (k.pair Easy.snd.poly).compose rows_poly
  have keys : Poly (fun q : VolumeInput => allFields (widthWithPorts (siteWidth b q.1),capHint b q.1)) :=
    ((k.compose widthWithPorts_poly).pair (Easy.fst.poly.compose (capHint_poly b))).compose allFields_poly
  exact (rp.pair keys).compose filledTable_poly

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial-time tape reader for nested binary frames -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

open IntegerMultiplication Code Algorithms.SubexponentialSAT Encoding

private theorem step_poly : Poly step := by unfold step; fun_prop

private theorem step_size (s : State) (b : Bool) : size (step (s,b)) ≤ size s+4 := by
  rcases s with ⟨⟨v,f⟩,rs,cur,tail⟩
  have snoc {X : Type} [Codec X] (l : List X) (z : X) : size (l++[z]) = size l+size z+1 := by
    have h := size_append_right l [z]
    simp only [size_cons,size_nil] at h
    omega
  have v₀ : size false=1 := rfl
  have v₁ : size true=1 := rfl
  cases v <;> cases f <;> cases b <;> simp [step,snoc,v₀,v₁] <;> omega

private theorem walk_poly : Poly (fun p : Word × State => walk p.1 p.2) := by
  apply Poly.fold_left step_poly 5 1
  rintro ⟨xs,s⟩ l h
  have cost (bs : Word) (st : State) : size (walk bs st) ≤ size st+4*bs.length := by
    induction bs generalizing st with
    | nil => simp [walk]
    | cons b bs ih =>
      change size (walk bs (step (st,b))) ≤ _
      have := ih (step (st,b))
      have := step_size st b
      simp only [List.length_cons]; omega
  have a := cost l s
  have b := h.length_le
  have c := duration xs
  change l.length ≤ xs.length at b
  change size (walk l s) ≤ 5*(size xs+size s+1+1)^1
  rw [pow_one]
  exact a.trans (by omega)

theorem read_poly : Poly read := by
  have init := (Poly.identity (X:=Word)).pair (Easy.const (X:=Word) base).poly
  have get : Poly (fun s : State => ((!s.1.1 && s.1.2),s.2.1,s.2.2.2)) := by
    have both := (Easy.fst (X:=Bool × Bool) (Y:=List Word × Word × Word)).compose (Easy.finite (fun q : Bool × Bool => !q.1 && q.2))
    exact both.poly.pair (by fun_prop)
  exact (init.compose walk_poly).compose get

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalPrefix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem actualPort_eq (X : State a g) (e : X.network.Edge) :
    IncidenceDirectory.actualPort (w := w) X e =
      (((edgeOrder X).entries.symm e).val : Word w) :=
  IncidenceDirectory.actualPort_number X e

end PairSimulation.TerminalPrefix

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scanning the two terminal incidence columns on binary tapes -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM Compression CompressorRecords PairSimulation
open NativeGrid TerminalGatherGeometry LocalHistory
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] (read : A × Bits.Word → Bits.Word)

theorem scan_poly [Inhabited A] (hr : Poly read) : Poly (scan read) := by
  have addr : Poly (fun q : Column A => address (q.1.1.2,q.2)) :=
    (((Easy.fst.compose Easy.fst).compose Easy.snd).pair Easy.snd).poly.compose address_poly
  have ctx : Poly (fun q : Column A => q.1.1.1) := ((Easy.fst.compose Easy.fst).compose Easy.fst).poly
  have cap : Poly (fun q : Column A => q.1.2) := (Easy.fst.compose Easy.snd).poly
  have get := (((ctx.pair addr).compose hr).pair cap).compose capped_poly
  exact (Easy.fst.poly.pair (Easy.snd.poly.compose Iter.poly_line)).compose (Poly.push default [] get)

omit [Codec A] in
theorem scan_eq {w : ℕ} (ctx : A) (m : Memory w)
    (reads : ∀ h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, Bits.value (read (ctx,wordBits h)) = (m h.val).val)
    (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (cap count : ℕ) :
    scan read (((ctx,wordBits head),tally cap),tally count) =
      List.ofFn (fun j : Fin count => tally (min (m (head+(j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val).val cap)) := by
  simp [scan,Iter.lined,List.map_ofFn,Function.comp_def,capped,address_eq,reads]

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChildScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a selected compressor node's ordered child list on tape -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords BurstRAM
open PairSimulation LocalHistory TraversalRows TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_eq)
open scoped Fin.CommRing
noncomputable section

private theorem start_poly : Poly start := by
  have base : Figure reg (fun q => Bits.value q.1.1) := ⟨_,(Easy.fst.compose Easy.fst).poly,fun _ => rfl⟩
  have stride : Figure reg (fun q => Bits.value q.1.2) := ⟨_,(Easy.fst.compose Easy.snd).poly,fun _ => rfl⟩
  have i : Realizes reg (fun q => q.2.length) := by
    change Poly (fun q : RowIndex => tally q.2.length)
    simpa only [recover_tally] using (Easy.snd (X:=Bits.Word × Bits.Word) (Y:=Tally)).poly
  have w : Realizes reg (fun q => q.1.1.length) := by
    change Poly (fun q : RowIndex => tally q.1.1.length)
    have e := (Easy.ruler (Easy.fst (X:=Bits.Word × Bits.Word) (Y:=Tally) |>.compose Easy.fst)).poly
    convert e using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    rw [← recover_tally (ruler q.1.1),ruler_length]
  exact (base.added ((Figure.of_spoken i).multiplied stride)).write w

private theorem start_eq {w : ℕ} (base stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (i : ℕ) :
    start ((wordBits base,wordBits stride),tally i) = wordBits (base+(i : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)*stride) := by
  apply Bits.word_inject
  · simp [start]
  · simp [start,value_native,Fin.val_add,Fin.val_mul,Fin.val_natCast,Nat.add_mod_mod,Nat.mod_mul_mod]

variable {A : Type} [Codec A] (read : A × Bits.Word → Bits.Word)

theorem children_poly [Inhabited A] (hr : Poly read) : Poly (children read) := by
  have ctx : Poly (fun q : Query A => q.1.1.1) := by fun_prop
  have head : Poly (fun q : Query A => q.1.1.2) := by fun_prop
  have cap : Poly (fun q : Query A => q.1.2) := by fun_prop
  have fetch (j : ℕ) := (ctx.pair ((head.pair (Code.Poly.const (tally j))).compose address_poly)).compose hr
  have size := ((ctx.pair (((fetch 24).pair Easy.snd.poly).compose address_poly)).compose hr).pair cap |>.compose capped_poly
  have st := ((((fetch 25).pair (fetch 26)).pair Easy.snd.poly).compose start_poly)
  exact (((ctx.pair st).pair cap).pair size).compose (scan_poly read hr)

variable {w : ℕ}
  (ctx : A)
  (m : Memory w)
  (rd : ∀ h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits h)=wordBits (m h.val))

include rd
omit [Codec A] in
theorem children_eq (pub : Fin 6 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (i cap : ℕ) (xs : List ℕ)
    (count : m (head+24).val=pub 3) (base : m (head+25).val=pub 5) (stride : m (head+26).val=pub 4)
    (len : xs.length ≤ cap) (idBound : ∀ x ∈ xs, x ≤ cap ∧ x < 2^w)
    (endRow : (rowAt pub (i : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val+xs.length ≤ 2^w)
    (stored : rowRepresents m (countAt pub (i : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (rowAt pub (i : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (xs.map (fun x : ℕ => (x : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)))) :
    children read (((ctx,wordBits head),tally cap),tally i) = xs.map tally := by
  let row := rowAt pub (i : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  have n : (m (countAt pub (i : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val).val = xs.length := stored.1.trans (List.length_map ..)
  simp only [children,address_eq,rd,Nat.cast_ofNat,count,base,stride,start_eq,capped,value_native,tally_length]
  change scan read (((ctx,wordBits row),tally cap),tally (min (m (countAt pub (i : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val).val cap)) = _
  rw [n,Nat.min_eq_left len,scan_eq read ctx m (fun a => (congrArg Bits.value (rd a)).trans (value_native _))]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    have jlt : j<xs.length := by simpa using hk
    have ok := idBound xs[j] (List.getElem_mem jlt)
    have loc : (row + (j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val = row.val+j := by
      rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,Nat.mod_eq_of_lt]; omega
    have datum := stored.2 ⟨j,by simpa using jlt⟩
    simp only [List.getElem_map] at datum
    change m (row.val+j) = (xs[j] : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) at datum
    simp only [List.getElem_ofFn,List.getElem_map,loc,datum,Fin.val_natCast,Nat.mod_eq_of_lt ok.2,Nat.min_eq_left ok.1]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryField
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a child argument's incoming or outgoing field length -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM
open PairSimulation LocalHistory TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_eq)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan (start)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan (start_poly)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan (start_eq)
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] (read : A × Bits.Word → Bits.Word)

theorem field_poly (hr : Poly read) (incoming : Bool) : Poly (field read incoming) := by
  have ctx : Poly (fun q : FieldQuery A => q.1.1.1.1) := by fun_prop
  have head : Poly (fun q : FieldQuery A => q.1.1.1.2) := by fun_prop
  have cap : Poly (fun q : FieldQuery A => q.1.1.2) := by fun_prop
  have site : Poly (fun q : FieldQuery A => q.1.2) := by fun_prop
  have fetch (j : ℕ) := (ctx.pair ((head.pair (Code.Poly.const (tally j))).compose address_poly)).compose hr
  have row (base : FieldQuery A → Bits.Word) (hb : Poly base) :=
    ((((hb.pair (fetch 16)).pair site).compose start_poly).pair Easy.snd.poly).compose address_poly
  cases incoming with
  | false => exact (((ctx.pair (row _ (fetch 20))).compose hr).pair cap).compose capped_poly
  | true =>
    have inv := (ctx.pair (row _ (fetch 19))).compose hr
    have ptr := (((fetch 20).pair inv).pair (Code.Poly.const (tally 1))).compose start_poly
    exact (((ctx.pair ptr).compose hr).pair cap).compose capped_poly

variable {w a g : ℕ}
  (X : State a g)
  (T : IncidenceDirectory w)
  (ctx : A)
  (m : Memory w)
  (rd : ∀ h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits h)=wordBits (m h.val))

include rd
omit [Codec A] in
theorem field_eq (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (cap : ℕ)
    (deg : m (head+16).val=((2^a : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (inv : m (head+19).val=T.actualIn)
    (wid : m (head+20).val=T.width) (cols : T.ActualColumns X m)
    (allow : X.maxWireWidth ≤ cap) (fit : X.maxWireWidth < 2^w)
    (v : X.network.Site) (d : Bool) (j : Fin (2^a)) :
    field read d ((((ctx,wordBits head),tally cap),tally ((siteOrder X).entries.symm v).val),tally j.val) =
      tally (X.halfWidth v d j) := by
  let p := IncidenceDirectory.actualPort (w:=w) X (v,j)
  have idx : ((((siteOrder X).entries.symm v).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)*((2^a : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)+(j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) = p := by
    rw [show p = _ from TerminalPrefix.actualPort_eq X (v,j)]
    change _ = ((j.val+2^a*((siteOrder X).entries.symm v).val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
    push_cast
    ring
  have row (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) : base + (((siteOrder X).entries.symm v).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)*((2^a : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)+(j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) = base+p := by rw [add_assoc,idx]
  have out : m (T.width+p).val = CursorRAM.encode w (X.halfWidth v false j) := cols.width (v,j)
  have inside := cols.width (X.slots.actualGraph.target.symm (v,j))
  have bounds := X.halfWidth_le_max v d j
  cases d with
  | false =>
    simp only [field,Bool.cond_false,address_eq,rd,Nat.cast_ofNat,deg,wid,start_eq,row,out,capped,value_native,tally_length]
    change tally (min ((X.halfWidth v false j) % 2^w) cap) = _
    rw [Nat.mod_eq_of_lt (bounds.trans_lt fit),Nat.min_eq_left (bounds.trans allow)]
  | true =>
    have back : m (T.actualIn+p).val = IncidenceDirectory.actualPort X (X.slots.actualGraph.target.symm (v,j)) := cols.actualIn _
    simp only [field,Bool.cond_true,address_eq,rd,Nat.cast_ofNat,Nat.cast_one,deg,inv,wid,start_eq,row,back,one_mul,inside,capped,value_native,tally_length]
    change tally (min ((X.halfWidth v true j) % 2^w) cap) = _
    rw [Nat.mod_eq_of_lt (bounds.trans_lt fit),Nat.min_eq_left (bounds.trans allow)]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact number of private bits for a child argument -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM
open PairSimulation LocalHistory TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_eq)
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] [Inhabited A] (read : A × Bits.Word → Bits.Word)

theorem packetSize_poly (hr : Poly read) (D : ℕ) : Poly (packetSize read D) := by
  have ctx : Poly (fun q : Query A => q.1.1.1) := by fun_prop
  have head : Poly (fun q : Query A => q.1.1.2) := by fun_prop
  have deg := ((((ctx.pair ((head.pair (Code.Poly.const (tally 16))).compose address_poly)).compose hr).pair
    (Code.Poly.const (tally D))).compose capped_poly).compose Iter.poly_line
  have side (d : Bool) := ((Poly.identity.pair deg).compose (Poly.push default [] (field_poly read hr d))).compose Easy.flatten.poly
  exact (side false).app (side true)

variable {w a g : ℕ}
  (X : State a g)
  (T : IncidenceDirectory w)
  (ctx : A)
  (m : Memory w)
  (rd : ∀ h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits h)=wordBits (m h.val))

include rd
omit [Codec A] [Inhabited A] in
theorem packetSize_eq (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (cap D : ℕ)
    (deg : m (head+16).val=((2^a : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (inv : m (head+19).val=T.actualIn)
    (wid : m (head+20).val=T.width) (cols : T.ActualColumns X m)
    (allow : X.maxWireWidth ≤ cap) (fit : X.maxWireWidth < 2^w) (bound : 2^a ≤ D) (dw : 2^a < 2^w)
    (v : X.network.Site) (h : X.network.Half v) :
    packetSize read D (((ctx,wordBits head),tally cap),tally ((siteOrder X).entries.symm v).val) =
      tally (NodeArguments.packed X v h).length := by
  let q : Query A := (((ctx,wordBits head),tally cap),tally ((siteOrder X).entries.symm v).val)
  have degree : capped (read (ctx,address (wordBits head,tally 16)),tally D) = tally (2^a) := by
    simp only [address_eq,Nat.cast_ofNat,rd,deg,capped,value_native,tally_length,Fin.val_natCast,Nat.mod_eq_of_lt dw,Nat.min_eq_left bound]
  have side (d : Bool) : (((Iter.lineup (tally (2^a))).map fun j => field read d (q,j)).flatten).length =
      ∑ j, X.halfWidth v d j := by
    have atSlot (j : Fin (2^a)) := field_eq read X T ctx m rd head cap deg inv wid cols allow fit v d j
    simp only [Iter.lined,List.map_ofFn,Function.comp_def,List.length_flatten]
    simp only [q,atSlot,tally_length,List.sum_ofFn]
  unfold packetSize
  rw [degree,← recover_tally (_ ++ _),List.length_append,side false,side true,NodeArguments.packed_length]
  simp [add_comm]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkRoleChildTyped
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering the old half-wire assignment from the native child tape

The outgoing slot order and the inverse incoming slot order reconstruct both
independent halves of each child. The native reader therefore returns the
actual typed arguments of a supplied witness, and every complete decode in
placement order yields such an assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open Compression LocalHistory NetworkKernel CompressorRecords
variable {a g : ℕ} (X : State a g)

theorem Child.ofHalf_half (x : Child X) : Child.ofHalf X x.site (x.half X) = x := by
  rcases x with ⟨u, d⟩
  unfold Child.ofHalf
  congr 1
  funext i
  rcases i with ⟨b,j⟩
  cases b <;> exact Equiv.piCongrLeft_apply_apply ..


theorem Child.payload_eq_packed (x : Child X) : x.payload X = packed X x.site (x.half X) := by
  simpa only [Child.ofHalf_half] using Child.payload_ofHalf X x.site (x.half X)

end PairSimulation.NodeArguments.ChildScan

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments (fiber_encode)

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshHalfDecoder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the two independent arguments of a refresh node

The parent packet is read at its absolute DFS arena address. The unique old
half is parsed from the remaining choice tape in outgoing-then-incoming slot
order. Both operations use the state network's actual variable slot widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.RefreshHalfDecoder

open BurstRAM Compression LocalHistory NodeArguments NodeArguments.ChildScan DFS
open scoped Fin.CommRing

variable {w a g endAddr : ℕ} (X : State a g) (u : X.network.Site)

theorem read_iff (bs : List Bool) (x : X.network.Half u) (tail : List Bool) :
    (reader X u).read bs = some (x,tail) ↔ bs = packed X u x ++ tail := by
  rw [packed_eq_encode]
  exact (reader X u).read_iff bs x tail

theorem none_iff (bs : List Bool) :
    (reader X u).read bs = none ↔ bs.length < width X u := by
  constructor
  · intro h
    by_contra! room
    let bits : X.network.Half u := (fun _ _ _ => false,fun _ _ _ => false)
    have eqn : ChildSlots.length X u (ChildSlots.slots (2^a)) = width X u := by
      exact (Child.payload_length X (Child.ofHalf X u bits)).symm.trans
        ((congrArg List.length (Child.payload_ofHalf X u bits)).trans (packed_length X u bits))
    obtain ⟨q,atSite,split⟩ := choose_payload X u bs (eqn ▸ room)
    rcases q with ⟨v,data⟩
    change v = u at atSite
    subst v
    let q : Child X := ⟨u,data⟩
    have eq := (read_iff X u bs (q.half X) (bs.drop (q.payload X).length)).mpr
      ((q.payload_eq_packed X) ▸ split.symm)
    rw [h] at eq; contradiction
  · intro short
    cases h : (reader X u).read bs with
    | none => rfl
    | some pair =>
      obtain ⟨x,tail⟩ := pair
      have len := congrArg List.length ((read_iff X u bs x tail).mp h)
      rw [List.length_append,packed_length] at len
      change bs.length < ∑ dir : Bool, ∑ j, X.halfWidth u dir j at short
      omega

end PairSimulation.RefreshHalfDecoder

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChildPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separating the old child packets from the remaining private choices -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression PairSimulation LocalHistory NodeArguments

/-- A correctly sized packet represents a unique independent assignment to the child's
outgoing and incoming half-wires, including both occurrences of a loop. -/
theorem existsUnique_half {a g : ℕ} (X : State a g) (v : X.network.Site) (row : Bits.Word)
    (len : row.length = ∑ d : Bool, ∑ j, X.halfWidth v d j) :
    ∃! h : X.network.Half v, packed X v h = row := by
  let reader := RefreshHalfDecoder.reader X v
  have room : ¬ row.length < RefreshHalfDecoder.width X v := Nat.not_lt.mpr len.ge
  have ok : reader.read row ≠ none := fun hn => room ((RefreshHalfDecoder.none_iff X v row).mp hn)
  obtain ⟨⟨h,tail⟩,read⟩ := Option.ne_none_iff_exists'.mp ok
  have eqn := (RefreshHalfDecoder.read_iff X v row h tail).mp read
  have zero : tail.length = 0 := by
    have total := congrArg List.length eqn
    rw [List.length_append,packed_length,len] at total
    omega
  obtain rfl := List.length_eq_zero_iff.mp zero
  rw [List.append_nil] at eqn
  refine ⟨h,eqn.symm,?_⟩
  intro y hy
  have r := (RefreshHalfDecoder.read_iff X v row y []).mpr (by rw [hy,List.append_nil])
  exact (Prod.mk.inj (Option.some.inj (r.symm.trans read))).1

end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SelectedChildren
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the child scan in the replayed selected directory -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression NetworkKernel CompressorRecords BurstRAM
open PairSimulation LocalHistory TraversalRows TraversalRoles DescriptorSpace
open _root_.OAI.Computability.VPVNP.PairSimulation.TraversalRows (placementLayer)
open _root_.OAI.Computability.VPVNP.PairSimulation.TraversalRows (valid_owner)
open scoped Fin.CommRing Classical
noncomputable section

variable {w : ℕ}
  {R : Type}
  [CommRing R]
  {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network}
  (t : Term R N)
  (old : Order N.Site)
  (next : Order t.output.Site)
  {m : Memory w}
  {limit : ℕ}
  (dir : Directory t old next m limit)

omit [CommRing R] in
private theorem directory_row (i : Fin next.length) :
    let xs := (placementLayer t old next).ids i
    rowRepresents m (countAt dir.pub (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (rowAt dir.pub (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
      (xs.map (fun j : ℕ => (j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))) ∧ xs.length ≤ limit ∧
      (∀ j ∈ xs, j ≤ limit ∧ j < 2^w) ∧ (rowAt dir.pub (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val+xs.length ≤ 2^w := by
  intro xs
  let π := encodedPlacement old.entries.symm next.entries.symm t.place (w:=w)
  have ho : old.length ≤ 2^w := dir.oldCount ▸ (dir.pub 0).isLt.le
  have hn : next.length ≤ 2^w := dir.newCount ▸ (dir.pub 2).isLt.le
  have hv := valid_owner dir.newCount i
  have list := preimagePrefix_eq_orderedIds old next t.place π (encodedPlacement_represents old next t.place ho hn) ho hn (next.entries i)
  simp only [siteWord,Equiv.symm_apply_apply,Fin.ofNat_eq_cast] at list
  have eq : preimagePrefix π (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) old.length = xs.map (fun j : ℕ => (j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) := by
    rw [list]
    simp only [xs,placementLayer,List.map_ofFn,Function.comp_def,orderedIds,siteWord,Fin.ofNat_eq_cast]
  have row := dir.collected.rows (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) hv
  change rowRepresents m _ _ (preimagePrefix π _ _) at row
  rw [eq] at row
  have len : xs.length = (preimagePrefix π (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) old.length).length := by simp [eq]
  have le : xs.length ≤ old.length := by
    rw [len]
    exact (List.length_filter_le ..).trans_eq (by simp)
  have bound : old.length ≤ limit := by
    have a := dir.regions.ownersBeforeCounts
    have b := dir.regions.countsBeforeRows
    have endPos := dir.inputEnd
    rw [dir.oldCount] at a
    omega
  have room := (preimage_input_before dir.regions dir.regions.rowsFit hv).2
  refine ⟨row,le.trans bound,?_,(Nat.add_le_add_left (len.trans_le (dir.capacity _ hv)) _).trans room⟩
  intro j hj
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
  exact ⟨(old.entries.symm _).isLt.le.trans bound,(old.entries.symm _).isLt.trans_le ho⟩

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f) {A : Type} (read : A × Bits.Word → Bits.Word)

/-- The three header reads and the ensuing scan return exactly the child identifiers in
the selected local parser's order. The same snapshot supplies the directories of all past passes. -/
theorem selected_children (ctx : A) (rd : ∀ h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits h)=wordBits (m h.val))
    {initial : TaggedLayer} {L : Layout} {past : List (SelectedLevel B f hf)}
    (D : SelectedDirectoryHistory.Past B f hf initial L (endAddress L) past m)
    (i : Fin past.length) (j : Fin (levelLayer B f hf (past[i.val]'i.isLt)).count)
    (room : levelStart L i.val+26 < 2^w) :
    children read (((ctx,wordBits ((levelStart L i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),tally (endAddress L)),tally j.val) =
      ((levelLayer B f hf (past[i.val]'i.isLt)).ids j).map tally := by
  let dir := D.dirs i
  obtain ⟨r,len,ids,fit⟩ := directory_row _ _ _ dir j
  have hd := D.directory i
  have loc (offset : ℕ) (h : offset ≤ 26) :
      (((levelStart L i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)+(offset : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))).val = levelStart L i.val+offset := by
    rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt]; omega
  apply children_eq read ctx m rd dir.pub _ _ _ _ _ _ _ len ids fit r
  · simpa only [← Nat.cast_ofNat (R:=_root_.OAI.Computability.VPVNP.BurstRAM.Word w) (n:=24)] using (loc 24 (by decide) ▸ hd.2.1)
  · simpa only [← Nat.cast_ofNat (R:=_root_.OAI.Computability.VPVNP.BurstRAM.Word w) (n:=25)] using (loc 25 (by decide) ▸ hd.2.2.1)
  · simpa only [← Nat.cast_ofNat (R:=_root_.OAI.Computability.VPVNP.BurstRAM.Word w) (n:=26)] using (loc 26 (by decide) ▸ hd.2.2.2)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the input incidence and size of every selected pass -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DescriptorSpace DyadicBudget BurstRAM PairSimulation LocalHistory
open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments.ChildScan (field_address)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open scoped Fin.CommRing
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

variable {w : ℕ}
  {workspace : _root_.OAI.Computability.VPVNP.BurstRAM.Word w}
  {positions blocks n i : ℕ}
  {v : SelectedLevel B f hf}
  {m : Memory w}
local notation "L" => BlockProgram.layout B workspace.val positions blocks
local notation "T" => packedIncidence L w i (v.input.positions*2^v.inputExponent)

attribute [local irreducible] BlockProgram.script BlockProgram.layout

/-- The stored degree, inverse-column and width-column pointers, together with correctness
of the data at those pointers, for the input state of this particular selected pass. -/
theorem history_incidence (h : CompiledResident.payload B f hf workspace positions blocks n i v m) :
    m (levelStart L i+16) = ((2^v.inputExponent : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) ∧
    m (levelStart L i+19) = (T).actualIn ∧ m (levelStart L i+20) = (T).width ∧ (T).ActualColumns v.input m := by
  have d := CompiledResident.child_directory h
  have fields := d.bank (m (levelStart L i+14)).val (Fin.cast_val_eq_self _).symm
  have deg := fields 2
  have inv := fields 5
  have wid := fields 6
  rw [field_address _ d.room 2] at deg
  rw [field_address _ d.room 5] at inv
  rw [field_address _ d.room 6] at wid
  refine ⟨deg,inv,wid,?_⟩
  obtain ⟨a,g,b,l,X,p,o,c,bits⟩ := v
  cases o with
  | shrink j eq X =>
    subst eq
    have num : DemandRAM.oldCount X = X.positions*2^(ShrinkBlockInputs.a j) := by
      rw [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin]
    exact num ▸ ((CompiledResident.shrink_payload ..).mp h).sources.old.incidence
  | refresh X => exact ((CompiledResident.refresh_payload ..).mp h).sources.old.actual

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryOperand
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a selected child packet length directly from the execution log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open DescriptorSpace PairSimulation LocalHistory TraversalRows TraversalRoles
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (clocks)
open scoped Fin.CommRing
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory

set_option maxHeartbeats 1600000 in
/-- One uniform polynomial-time program on a volume, retained writes, pass index and child
ordinal. Its output is the exact width of the recursive child argument, for every possible
assignment on that child. -/
theorem history_operand (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ size : Q → Tally, Poly size ∧ ∀ volume : Tally,
      let s := index (4*stepSize B) volume.length
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let u := stepSize B*s
      let X := source B s
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let L := gridLayout B volume
      let base := entryMemory B (3*u) u n s w
      let E := B.execute f hf s (lanes_fit B s) X
      1 ≤ s → slotDegree S ≤ s → ∀ (z : E.Choices) (log : CallProgram.Stores w),
        let past := executeLevels B f hf s (lanes_fit B s) X z
        let m := memory base log
        CompiledResident.resident B f hf 0 X.positions s n initial
          (Frame.data (k:=8) (BlockHeaderRun.header w L 0+6) base) past (E.finalState z) m →
        ∀ i : Fin past.length, let V := (past[i.val]'i.isLt).input
        ∀ (v : V.network.Site) (h : V.network.Half v),
          size (((volume,writes log),tally i.val),tally ((siteOrder V).entries.symm v).val) =
            tally (NodeArguments.packed V v h).length := by
  obtain ⟨read,hr,spec⟩ := descriptor_memory_program B
  let rd (q : LogQuery × Bits.Word) := read ((q.1.1,q.2),q.1.2)
  have cost : Poly rd := (((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd)).poly.compose hr
  obtain ⟨_,fuel,_⟩ := clocks B
  let cap (q : Q) := tally (scale B (index (4*stepSize B) q.1.1.1.length)+24)
  have cp : Poly cap := (show Poly (fun q : Q => q.1.1.1) by fun_prop).compose
    (show Poly (fun q : Tally => tally (scale B (index (4*stepSize B) q.length)+24)) from fuel)
  let input (q : Q) := (((historyQuery B q).1.1,cap q),q.2)
  have inp : Poly input := ((historyQuery_poly B).fstCompose.fstCompose.pair cp).pair Easy.snd.poly
  refine ⟨fun q => ChildScan.packetSize rd (slotDegree S) (input q),inp.compose (ChildScan.packetSize_poly rd cost _),?_⟩
  intro volume s n w u X initial L base E hs hd z log past m stored i V v h
  have pub := CompiledResident.read stored.2 i
  let T := packedIncidence L w i.val (V.positions*2^(past[i.val]'i.isLt).inputExponent)
  have inc : m (levelStart L i.val+16) = ((2^(past[i.val]'i.isLt).inputExponent : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) ∧
      m (levelStart L i.val+19) = T.actualIn ∧ m (levelStart L i.val+20) = T.width ∧ T.ActualColumns V m :=
    history_incidence pub
  have room : levelStart L i.val+20 < 2^w := (CompiledResident.child_directory pub).room
  have loc (j : ℕ) (hj : j ≤ 20) : (((levelStart L i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)+(j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))).val = levelStart L i.val+j := by
    rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt]; omega
  have natFit : n < 2^w := stored.1.2.1.startup.length ▸ (m (levelStart L 0+29)).isLt
  have width : V.maxWireWidth ≤ n := (history_size hs z (past[i.val]'i.isLt) (List.getElem_mem i.isLt)).2
  have degree := (past[i.val]'i.isLt).oldDegree_le
  let ctx : LogQuery := (tally s,writes log)
  have exactRead (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) : rd (ctx,wordBits a)=wordBits (m a.val) := spec s log a
  have addr (j : Tally) : historyHeader B (volume,j) = wordBits ((levelStart L j.length : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := rfl
  change ChildScan.packetSize rd _ (((ctx,historyHeader B (volume,tally i.val)),tally (n+24)),_) = _
  rw [addr,tally_length]
  apply ChildScan.packetSize_eq rd V T ctx m exactRead _ _ _ _ _ _ inc.2.2.2
    (width.trans (Nat.le_add_right ..)) (width.trans_lt natFit) degree
    ((degree.trans (hd.trans (scale_ge B s))).trans_lt natFit)
  · simpa only [← Nat.cast_ofNat (R:=_root_.OAI.Computability.VPVNP.BurstRAM.Word w) (n:=16),loc 16 (by decide)] using inc.1
  · simpa only [← Nat.cast_ofNat (R:=_root_.OAI.Computability.VPVNP.BurstRAM.Word w) (n:=19),loc 19 (by decide)] using inc.2.1
  · simpa only [← Nat.cast_ofNat (R:=_root_.OAI.Computability.VPVNP.BurstRAM.Word w) (n:=20),loc 20 (by decide)] using inc.2.2.1

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading recursive child ordinals and role words directly from a terminal log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open PairSimulation LocalHistory TraversalRows TraversalRoles DescriptorSpace
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_eq)
open scoped Fin.CommRing
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

private theorem room_at {L : Layout} {w i : ℕ} (fit : endAddress L < 2^w)
    (live : i<L.levels) (wide : 28≤levelWords L) : levelStart L i+27 < 2^w := by
  have below := levelStart_mono L (show i+1 ≤ L.levels by omega)
  change levelStart L i+27 < 2^w
  apply lt_of_le_of_lt _ fit
  apply le_trans _ below
  simp only [levelStart,Nat.succ_mul]
  omega

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory

set_option maxHeartbeats 1400000 in
/-- On each completed native history, read the actual role of every layer and the
canonical ordered children of every non-leaf. The programs use just the sparse volume,
the write log, the chronological level, and the requested site's enumeration ordinal. -/
theorem history_program (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ (role : HistoryPoint → Tally) (children : HistorySite → List Tally), Poly role ∧ Poly children ∧
    ∀ volume : Tally,
      let s := index (4*stepSize B) volume.length
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let u := stepSize B*s
      let X := source B s
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let L := gridLayout B volume
      let base := entryMemory B (3*u) u n s w
      let E := B.execute f hf s (lanes_fit B s) X
      ∀ (z : E.Choices) (log : CallProgram.Stores w),
        let past := executeLevels B f hf s (lanes_fit B s) X z
        let tags := SelectedDirectoryHistory.layers B f hf initial past
        let m := memory base log
        CompiledResident.resident B f hf 0 X.positions s n initial
          (Frame.data (k:=8) (BlockHeaderRun.header w L 0+6) base) past (E.finalState z) m →
        (∀ j : Fin tags.length, role ((volume,writes log),tally j.val) = tally tags[j].role.code) ∧
        ∀ (i : Fin past.length) (j : Fin (levelLayer B f hf (past[i.val]'i.isLt)).count),
          children (((volume,writes log),tally i.val),tally j.val) = ((levelLayer B f hf (past[i.val]'i.isLt)).ids j).map tally := by
  obtain ⟨read,hr,spec⟩ := descriptor_memory_program B
  let rd (q : LogQuery × Bits.Word) := read ((q.1.1,q.2),q.1.2)
  have cost : Poly rd := (((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd)).poly.compose hr
  let role (q : HistoryPoint) :=
    let (ctx,head) := (historyQuery B (q,[])).1.1
    TerminalWords.capped (rd (ctx,address (head,tally 27)),tally 2)
  have rp : Poly role := by
    have ctx := ((Poly.identity.pair (Code.Poly.const ([] : Tally))).compose (historyQuery_poly B)).fstCompose.fstCompose
    have cell := (ctx.fstCompose.pair ((ctx.sndCompose.pair (Code.Poly.const (tally 27))).compose address_poly)).compose cost
    exact (cell.pair (Code.Poly.const (tally 2))).compose TerminalWords.capped_poly
  refine ⟨role,fun q => ChildScan.children rd (historyQuery B q),rp,(historyQuery_poly B).compose (ChildScan.children_poly rd cost),?_⟩
  intro volume s n w u X initial L base E z log past tags m stored
  have saved : Nonempty (SelectedDirectoryHistory.Past B f hf initial L (endAddress L) past m) := stored.1.1.1
  obtain ⟨D⟩ := saved
  have fit : endAddress L < 2^w := stored.1.2.1.startup.arena ▸ (m (levelStart L 0+14)).isLt
  have len : past.length=s*(S.steps+1) := VertexLevel.selected_pass_count B f hf s (lanes_fit B s) X z
  have levels : L.levels=1+(S.steps+1)*s := by unfold L gridLayout BlockProgram.layout; rfl
  have wide : 28≤levelWords L := by
    have head : levelHeaderWords L=66 := by unfold L gridLayout BlockProgram.layout; rfl
    unfold levelWords; omega
  let ctx : LogQuery := (tally s,writes log)
  have exactRead (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) : rd (ctx,wordBits a)=wordBits (m a.val) := spec s log a
  constructor
  · intro j
    have live : j.val<L.levels := by
      have h := j.isLt
      change j.val < (SelectedDirectoryHistory.layers B f hf initial past).length at h
      simp only [SelectedDirectoryHistory.layers,List.length_cons,List.length_map,len] at h
      rw [levels,Nat.mul_comm]; omega
    have room := room_at fit live wide
    have off : (((levelStart L j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)+((27:ℕ):_root_.OAI.Computability.VPVNP.BurstRAM.Word w))).val = levelStart L j.val+27 := by
      rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt room]
    change TerminalWords.capped (rd (ctx,address (historyHeader B (volume,tally j.val),tally 27)),tally 2) = _
    simp only [historyHeader,tally_length,address_eq,exactRead,TerminalWords.capped,value_native]
    change tally (min (m (((levelStart L j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)+((27:ℕ):_root_.OAI.Computability.VPVNP.BurstRAM.Word w))).val).val 2) = _
    have tagWord : m (levelStart L j.val+27) = (tags[j].role.code : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := D.role j
    have tagLe := tags[j].role.code_le_two
    have small : tags[j].role.code < 2^w := by omega
    rw [off,tagWord,Fin.val_natCast,Nat.mod_eq_of_lt small,Nat.min_eq_left tagLe]
  · intro i j
    have live : i.val<L.levels := by have h := i.isLt; rw [levels,Nat.mul_comm]; omega
    have room := room_at fit live wide
    change ChildScan.children rd (((ctx,historyHeader B (volume,tally i.val)),tally (endAddress L)),tally j.val) = _
    have head : historyHeader B (volume,tally i.val) = wordBits ((levelStart L i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
      unfold historyHeader
      rw [tally_length]
    rw [head]
    have cell : levelStart L i.val+26 < 2^w := by omega
    have result := ChildScan.selected_children (w:=w) (m:=m) (R:=R) (k:=k) (S:=S) (A:=LogQuery) B f hf rd ctx exactRead
      (initial:=initial) (L:=L) (past:=past) D i j cell
    exact result

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PlacedPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The joint old half-wire argument at a selected output site -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression NetworkKernel PairSimulation LocalHistory NodeArguments
open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments (fiber_encode)
noncomputable section

variable {a g : ℕ} (X : State a g) {R : Type} (t : Term R X.network) (v : t.output.Site)
  (o : Order (t.Preimage v))

/-- An accepted subdivision represents precisely one joint tuple of independent half-wires
at the sites of the placement fiber. The following private choices are left untouched. -/
theorem placed_packets_iff (bits : Bits.Word) (rows : List Bits.Word) (tail : Bits.Word) :
    splitPackets (packetWidths X t v o,bits) = some (rows,tail) ↔
      ∃ h : Placed t.place X.network.Half v, rows = packets X t v o h ∧ bits = rows.flatten ++ tail := by
  rw [splitPackets_iff]
  constructor
  · rintro ⟨sizes,suffix⟩
    have len : rows.length = o.length := by simpa [packetWidths] using congrArg List.length sizes
    let atRow (j : Fin o.length) := rows[j.val]'(len.symm ▸ j.isLt)
    have width (j : Fin o.length) : (atRow j).length = RefreshHalfDecoder.width X (o.entries j).val := by
      have p := congrArg (fun ws : List Tally => ws[j.val]?) sizes
      have valid : j.val < (rows.map (tally ∘ List.length)).length := by simp [len]
      simp only [packetWidths,List.getElem?_eq_getElem valid,List.getElem_map,Function.comp_apply,
        List.getElem?_ofFn,j.isLt,↓reduceDIte,Option.some.injEq] at p
      simpa only [tally_length] using congrArg List.length p
    choose vals same _ using fun j : Fin o.length =>
      existsUnique_half X (o.entries j).val (atRow j) (width j)
    let h : Placed t.place X.network.Half v := fun u hu =>
      Equiv.piCongrLeft (fun z : t.Preimage v => X.network.Half z.val) o.entries vals ⟨u,hu⟩
    have one (j : Fin o.length) : h _ (o.entries j).prop = vals j := Equiv.piCongrLeft_apply_apply ..
    refine ⟨h,List.ext_getElem (by simpa [packets] using len) ?_,suffix⟩
    intro i hi hj
    let j : Fin o.length := ⟨i,len ▸ hi⟩
    simp only [packets,List.getElem_ofFn]
    exact (same j).symm.trans (congrArg (packed X _) (one j).symm)
  · rintro ⟨h,rfl,suffix⟩
    exact ⟨by simp [packets,packetWidths,List.map_ofFn,Function.comp_def,packed_length,RefreshHalfDecoder.width],suffix⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryChildren
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The joint child argument reader on an actual sparse execution history -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open DescriptorSpace PairSimulation LocalHistory TraversalRows TraversalRoles NetworkKernel
open _root_.OAI.Computability.VPVNP.PairSimulation.TraversalRows (placementLayer)
open scoped Fin.CommRing Classical
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

private theorem sizes_on_fiber (V : SelectedLevel B f hf) (j : Fin (levelLayer B f hf V).count)
    (size : Tally → Tally) (get : ∀ u (h : V.input.network.Half u),
      size (tally ((siteOrder V.input).entries.symm u).val) = tally (NodeArguments.packed V.input u h).length) :
    (((levelLayer B f hf V).ids j).map tally).map size =
      ChildScan.packetWidths V.input (V.pass.step.term V.term) (outputSite V j) (childOrder V j) := by
  change ((List.ofFn (fun i => ((siteOrder V.input).entries.symm ((childOrder V j).entries i).val).val)).map tally).map size = _
  simp only [List.map_ofFn,Function.comp_def,ChildScan.packetWidths]
  apply congrArg List.ofFn
  funext i
  let u := ((childOrder V j).entries i).val
  let zero : V.input.network.Half u := (fun _ _ _ => false,fun _ _ _ => false)
  exact (get u zero).trans (congrArg tally (NodeArguments.packed_length V.input u zero))

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels levelLayer BlockSchedule.Templates.execute

set_option maxHeartbeats 1600000 in
/-- The private candidate starts with exactly the concatenated child arguments in placement
order. An accepted prefix decodes to the joint old assignment used by the local kernel. -/
theorem history_children (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ parse : HistorySite × Bits.Word → Option (List Bits.Word × Bits.Word), Poly parse ∧ ∀ volume : Tally,
      let s := index (4*stepSize B) volume.length
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let u := stepSize B*s
      let X := source B s
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let L := gridLayout B volume
      let base := entryMemory B (3*u) u n s w
      let E := B.execute f hf s (lanes_fit B s) X
      1 ≤ s → slotDegree S ≤ s → ∀ (z : E.Choices) (log : CallProgram.Stores w),
        let past := executeLevels B f hf s (lanes_fit B s) X z
        let m := memory base log
        CompiledResident.resident B f hf 0 X.positions s n initial
          (Frame.data (k:=8) (BlockHeaderRun.header w L 0+6) base) past (E.finalState z) m →
        ∀ (i : Fin past.length), let V := past[i.val]'i.isLt
        ∀ (j : Fin (levelLayer B f hf V).count) bits rows tail,
          parse ((((volume,writes log),tally i.val),tally j.val),bits) = some (rows,tail) ↔
          ∃ h : Placed (V.pass.step.term V.term).place V.input.network.Half (outputSite V j),
            rows = ChildScan.packets V.input _ _ (childOrder V j) h ∧ bits = rows.flatten ++ tail := by
  obtain ⟨_,ids,_,ip,isIds⟩ := history_program B f hf
  obtain ⟨size,sp,isSize⟩ := history_operand B f hf
  let sizes (q : HistorySite) := (ids q).map fun j => size (q.1,j)
  have prog : Poly sizes := (Easy.fst.poly.pair ip).compose (Poly.push default [] sp)
  refine ⟨fun q => ChildScan.splitPackets (sizes q.1,q.2),((Easy.fst.poly.compose prog).pair Easy.snd.poly).compose ChildScan.splitPackets_poly,?_⟩
  intro volume s n w u X initial L base E hs hd z log past m resident i V j bits rows tail
  let point : HistoryPoint := ((volume,writes log),tally i.val)
  have idsEq := (isIds volume z log resident).2 i j
  have sizeEq := isSize volume hs hd z log resident i
  change ChildScan.splitPackets (sizes (point,tally j.val),bits) = some (rows,tail) ↔ _
  have sizesEq : sizes (point,tally j.val) = ChildScan.packetWidths V.input _ _ (childOrder V j) := by
    unfold sizes
    exact (congrArg (List.map (fun idx => size (point,idx))) idsEq).trans (sizes_on_fiber V j _ sizeEq)
  rw [sizesEq]
  exact ChildScan.placed_packets_iff V.input _ _ (childOrder V j) bits rows tail

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PlacedMemory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The private memory containing a placement fiber's independent child packets -/

namespace OAI.Computability.MultitapeWeakETH.NamedPackets

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (ordinalWord)
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (ordinalWord_poly)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (encoded_short)
open scoped Classical Fin.CommRing
noncomputable section

theorem keys_poly : Poly keys := Poly.push [] [] ordinalWord_poly

theorem keys_eq {w : ℕ} (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (ids : List ℕ) :
    keys (wordBits head,ids.map tally) = ids.map (fun j : ℕ => wordBits (j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) := by
  simp only [keys,List.map_map,Function.comp_def,ordinalWord,length_wordBits,tally_length]
  exact List.map_congr_left (fun i _ => (encoded_short w i).symm)

end
end OAI.Computability.MultitapeWeakETH.NamedPackets
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryChildBank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading keyed private child packets from the native chronological row -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression BurstRAM CompressorRecords DescriptorSpace PairSimulation LocalHistory
open TraversalRows TraversalRoles NetworkKernel DyadicBudget NodeArguments.ChildScan
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

private theorem tagChildren_poly {children : HistorySite → List Tally} (hc : Poly children) : Poly (tagChildren B children) := by
  let X := (HistorySite × Bits.Word) × (List Bits.Word × Bits.Word)
  have ids : Poly (fun q : X => children q.1.1) := (Easy.fst.compose Easy.fst).poly.compose hc
  have head : Poly (fun q : X => historyHeader B (q.1.1.1.1.1,q.1.1.1.2)) := by
    apply Poly.compose (g:=historyHeader B) _ (historyHeader_poly B)
    dsimp only [X]
    fun_prop
  exact ((ids.pair (((head.pair ids).compose NamedPackets.keys_poly).pair (Easy.snd.compose Easy.fst).poly)).pair
    (Easy.snd.compose Easy.snd).poly).compose Easy.some.poly

private theorem child_ids {f : B.Entry → R} {hf : B.IsSolution f} (V : SelectedLevel B f hf)
    (j : Fin (levelLayer B f hf V).count) : (levelLayer B f hf V).ids j =
      List.ofFn (fun n => ((siteOrder V.input).entries.symm ((childOrder V j).entries n).val).val) := rfl

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels levelLayer

set_option maxHeartbeats 1200000 in
theorem history_child_bank (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ run : HistorySite × Bits.Word → Option ChildResult, Poly run ∧ ∀ volume : Tally,
      let s := index (4*stepSize B) volume.length
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let u := stepSize B*s
      let X := source B s
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let L := gridLayout B volume
      let base := entryMemory B (3*u) u n s w
      let E := B.execute f hf s (lanes_fit B s) X
      1 ≤ s → slotDegree S ≤ s → ∀ (z : E.Choices) (log : CallProgram.Stores w),
        let past := executeLevels B f hf s (lanes_fit B s) X z
        let m := memory base log
        CompiledResident.resident B f hf 0 X.positions s n initial
          (Frame.data (k:=8) (BlockHeaderRun.header w L 0+6) base) past (E.finalState z) m →
        ∀ (i : Fin past.length), let V := past[i.val]'i.isLt
        ∀ (j : Fin (levelLayer B f hf V).count) bits ids bank tail,
          run ((((volume,writes log),tally i.val),tally j.val),bits) = some ((ids,bank),tail) ↔
          ∃ h : Placed (V.pass.step.term V.term).place V.input.network.Half (outputSite V j),
            ids = ((levelLayer B f hf V).ids j).map tally ∧
            bank = NamedPackets.placedBank V.input _ _ (childOrder V j) h w ∧ bits = bank.2.flatten ++ tail := by
  obtain ⟨_,children,_,hc,isIds⟩ := history_program B f hf
  obtain ⟨parse,hp,isParse⟩ := history_children B f hf
  refine ⟨fun q => (parse q).bind (fun a => tagChildren B children (q,a)),
    bind_poly ([],[]) hp (tagChildren_poly B hc),?_⟩
  intro volume s n w u X initial L base E hs hd path log past m resident i V j bits ids bank tail
  let point : HistorySite := (((volume,writes log),tally i.val),tally j.val)
  let actual := ((levelLayer B f hf V).ids j).map tally
  have numbers : children point = actual := (isIds volume path log resident).2 i j
  have head : historyHeader B (volume,tally i.val) = wordBits ((levelStart L i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    unfold historyHeader
    rw [tally_length]
  have keys (h : Placed (V.pass.step.term V.term).place V.input.network.Half (outputSite V j)) :
      NamedPackets.keys (historyHeader B (volume,tally i.val),actual) =
        (NamedPackets.placedBank V.input _ _ (childOrder V j) h w).1 := by
    rw [head,NamedPackets.keys_eq]
    rw [child_ids B,List.map_ofFn]
    rfl
  let bankFor (rows : List Bits.Word) : NamedPackets.Bank := (NamedPackets.keys (historyHeader B (volume,tally i.val),actual),rows)
  have tagged (rows rest) : tagChildren B children ((point,bits),rows,rest) = some ((actual,bankFor rows),rest) := by
    change some ((children point,(NamedPackets.keys (_,children point),rows)),rest) = _
    rw [numbers]
  have decode := isParse volume hs hd path log resident i j bits
  change (parse (point,bits)).bind _ = _ ↔ _
  constructor
  · intro ok
    cases p : parse (point,bits) with
    | none => simp only [p,Option.bind_none] at ok; contradiction
    | some v =>
      rcases v with ⟨rows,rest⟩
      rw [p,Option.bind_some,tagged] at ok
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := (Prod.mk.inj (Option.some.inj ok)).imp_left Prod.mk.inj
      obtain ⟨h,rowsEq,stream⟩ := (decode rows rest).mp p
      exact ⟨h,rfl,Prod.ext (keys h) rowsEq,stream⟩
  · rintro ⟨h,rfl,rfl,stream⟩
    let rows := ChildScan.packets V.input _ _ (childOrder V j) h
    have p := (decode rows tail).mpr ⟨h,rfl,stream⟩
    change parse (point,bits) = some (rows,tail) at p
    rw [p,Option.bind_some,tagged]
    exact congrArg (fun b => some ((actual,b),tail)) (Prod.ext (keys h) rfl)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SiteCheck
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Boolean checks at variable slots and clause sites -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code Carry FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left_poly)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (tail)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (tail_poly)

theorem check_poly : Poly check := by
  have someBit (f : Row → Bool) := Easy.snd (X:=Bool) |>.poly.compose (any_poly f (Easy.finite f).poly)
  have nope (f : Row → Bool) := (someBit f).compose Iter.negate.poly
  exact Poly.choose Easy.fst.poly (((nope Prod.fst).pair (nope (fun r => !r.1))).compose Iter.conn_easy.poly)
    (someBit (fun r => r.1 == r.2))

theorem sign_poly : Poly sign :=
  (tail_poly.compose tail_poly).compose ((Iter.leader []).compose halfCost.sndCompose |>.compose Iter.negate).poly

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryStageDispatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selecting a fixed local kernel by its chronological pass ordinal -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression PairSimulation LocalHistory CompressorRecords

private theorem chooseAt_poly {A Y : Type} [Codec A] [Codec Y] (fs : List (A → Y)) (fallback : A → Y)
    (hf : ∀ f ∈ fs, Poly f) (hb : Poly fallback) : Poly (chooseAt fs fallback) := by
  induction fs with
  | nil => exact Easy.snd.poly.compose hb
  | cons f fs ih =>
    have empty : Poly (fun t : Tally => t.isEmpty) := by
      convert (Easy.listCase (X:=Unit) true (Easy.const false)).poly using 1
      all_goals try with_reducible_and_instances rfl
      funext t; cases t <;> rfl
    have tl : Poly (fun t : Tally => t.tail) := by
      convert (Easy.listCase (X:=Unit) [] Easy.snd).poly using 1
      all_goals try with_reducible_and_instances rfl
      funext t; cases t <;> rfl
    have pick := Poly.choose (Easy.fst.poly.compose empty) (Easy.snd.poly.compose (hf _ List.mem_cons_self))
      (((Easy.fst.poly.compose tl).pair Easy.snd.poly).compose (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))))
    convert pick using 1
    all_goals try with_reducible_and_instances rfl
    funext ⟨xs,a⟩
    cases xs <;> rfl

theorem dispatch_poly {A Y : Type} [Codec A] [Codec Y] {stages : ℕ}
    {shrinking : Fin stages → A → Y} {refresh : A → Y} (hs : ∀ i, Poly (shrinking i)) (hr : Poly refresh) :
    Poly (dispatch shrinking refresh) := by
  have all (f) (mem : f ∈ List.ofFn shrinking) : Poly f := by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem; exact hs i
  exact ((((Easy.fst.poly.pair (Code.Poly.const _)).compose Staff.stable_q.sndCompose).pair Easy.snd.poly)).compose
    (chooseAt_poly _ _ all hr)

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SyntaxSort
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem arrange_poly [Codec X] [Inhabited X] (p : Poly lt) : Poly (arrange lt) := by
  have part (test : X × X → Bool) (hp : Poly test) :
      Poly (fun q : List X × X => q.1.filter fun y => test (y,q.2)) := by
    have row : Poly (fun q : X × X => bif test q.swap then [q.2] else []) :=
      Poly.choose (Easy.exchange.poly.compose hp) (by fun_prop) (IntegerMultiplication.Code.Poly.const ([] : List X))
    have take := (Easy.exchange.poly.compose (Poly.push default default row)).compose Easy.flatten.poly
    convert take using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    rcases q with ⟨xs,x⟩
    induction xs with
    | nil => rfl
    | cons y xs ih =>
      change (y::xs).filter _ = (bif test (y,x) then [y] else []) ++ _
      cases eq : test (y,x) <;> simpa [List.filter,eq,polyPush] using congrArg (fun t => (bif test (y,x) then [y] else []) ++ t) ih
  have hp : Poly (fun q : List X × X => splice lt q.1 q.2) :=
    (part lt p).app ((Easy.snd.poly.pair (part _ (p.compose Iter.negate.poly))).compose Easy.cons.poly)
  have loop := Poly.fold_left hp 1 1 (fun ⟨xs,acc⟩ l h => ?_)
  exact (Poly.identity.pair (IntegerMultiplication.Code.Poly.const ([] : List X))).compose loop
  have perm := fold_perm lt l acc
  have eqsize {a b : List X} (pm : a~b) : size a=size b := by
    induction pm with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ ih ij => exact ih.trans ij
  have e := size_append_right acc l
  obtain ⟨rest,hr⟩ := h
  change l++rest=xs at hr
  have b := size_append_right l rest
  rw [hr] at b
  have ge : 0 < size rest := Nat.zero_lt_of_lt (duration _)
  change size (l.foldl (splice lt) acc) ≤ 1*(size xs+size acc+1+1)^1
  rw [eqsize perm,pow_one,one_mul]
  omega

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
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the sparse traversal's retained formula into grid input -/

namespace OAI.Computability.MultitapeWeakETH.LeafSyntax

open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open IntegerMultiplication.Code Encoding FormulaRanks
open _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks (cmp)
open _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks (cmp_poly)

private theorem records_poly : Poly records :=
  FrameProgram.read_poly.compose (Easy.snd.compose Easy.fst).poly

private theorem clause_poly : Poly clause :=
  (records_poly.compose (Poly.maps _ (Easy.ruler Easy.identity).poly)).compose
    (SyntaxSort.arrange_poly _ Iter.small_easy.poly)

theorem body_poly : Poly body :=
  (records_poly.compose (Poly.maps _ clause_poly)).compose (SyntaxSort.arrange_poly _ (cmp_poly 3))

theorem prepare_poly (b : ℕ) : Poly (prepare b) :=
  (Easy.fst.poly.pair (((Easy.snd.compose Easy.fst).poly).pair
    ((Easy.snd.compose Easy.snd).poly.compose body_poly))).compose (CNFNetwork.SyntaxProgram.prepare_poly b)

end OAI.Computability.MultitapeWeakETH.LeafSyntax
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lane and offset lookup in the packed formula endpoint addresses -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open IntegerMultiplication Code VPVNP Compression NearSquareRoot.Benes PackedSwitches
open TerminalWords NativeGrid

theorem atOffset_poly : Poly atOffset := by
  have tail : Easy (fun q : (Tally × Bits.Word) × Bits.Word => (cutLists q.1).2) :=
    (easy_cut Easy.fst).sndCompose
  have off := (tail.pair (Easy.ruler Easy.snd)).poly.compose capped_poly
  exact (Easy.snd.poly.pair off).compose (Iter.facile false).poly

theorem observed_poly : Poly observed := by
  have bank : Poly (fun q : Observations × (Bool × Bits.Word) =>
      bif q.2.1 then q.1.2.1 else q.1.2.2) := Poly.choose (by fun_prop) (by fun_prop) (by fun_prop)
  exact ((show Poly (fun q : Observations × (Bool × Bits.Word) => (q.1.1,q.2.2)) by fun_prop).pair bank).compose atOffset_poly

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
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (atOwner_poly)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left_poly)
noncomputable section

private theorem row_poly : Poly row := by
  have loc : Poly (fun q : SiteContext × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key => address (q.1.1,q.2)) :=
    ((Easy.fst.compose Easy.fst).pair Easy.snd).poly.compose address_poly
  exact (((Easy.fst.compose Easy.snd).poly.pair ((Easy.snd.poly.compose left_poly).pair loc)).compose observed_poly).pair
    (Easy.snd.poly.compose sign_poly)

theorem atSite_poly : Poly atSite := by
  let X := SiteContext × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key
  have gather : Poly (fun q : X => ((q.1.1.2.1,q.2),q.1.1.2.2.2)) := by fun_prop
  have localEnds := gather.compose (selectWith_poly ([],[]) atOwner_poly)
  have rows := (Easy.fst.poly.pair localEnds).compose (Poly.push default [] row_poly)
  exact ((Easy.snd.poly.compose left_poly).pair rows).compose check_poly

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneClamp
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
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
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left_poly)
noncomputable section

theorem sourceAddresses_poly : Poly sourceAddresses := by
  have keys : Poly (fun ctx : Context => ctx.2.2.2) := by fun_prop
  exact (Poly.identity.pair (keys.compose (Poly.filter left left_poly))).compose (Poly.push default [] address_poly)

private theorem contains_poly : Poly (fun p : Bits.Word × List Bits.Word => p.2.any (fun key => decide (p.1=key))) := by
  have run := (Poly.push [] [] easyWordEq.poly).compose (any_poly id Poly.identity)
  simpa [polyPush,List.any_map,Function.comp_def] using run

private theorem bad_poly : Poly bad := by
  let X := ClampInput × Tally
  have lane : Poly (fun q : X => q.1.1.1) := by fun_prop
  have bit := (show Poly (fun q : X => (q.1.2.2,q.2)) by fun_prop).compose (Iter.facile false).poly
  have addr := lane.app ((show Poly (fun q : X => (q.1.1.2,q.2)) by fun_prop).compose field_poly)
  have occurs := (addr.pair (show Poly (fun q : X => q.1.2.1) by fun_prop)).compose contains_poly
  exact (bit.pair (occurs.compose Iter.negate.poly)).compose (Easy.finite (fun t : Bool × Bool => t.1 && t.2)).poly

theorem clamped_poly : Poly clamped := by
  have bank : Easy (fun q : ClampInput => q.2.2) := Easy.snd.compose Easy.snd
  have indices := (Easy.ruler bank).poly.compose Iter.poly_line
  exact ((Poly.identity.pair indices).compose (Poly.push default [] bad_poly)).compose
    ((any_poly id Poly.identity).compose Iter.negate.poly)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LaneValidator
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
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

private theorem siteWord_poly : Poly siteWord := by
  have keys : Poly (fun q : Context × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key => (q.2,q.1.2.2.1)) := by fun_prop
  exact ((Easy.fst.compose Easy.fst).poly.pair (keys.compose (countKeys_poly 7))).compose field_poly

private theorem tested_poly : Poly tested := by
  let X := LaneQuery × _root_.OAI.Computability.MultitapeWeakETH.FormulaRanks.Key
  have addr := (show Poly (fun q : X => (q.1.1.1,q.2)) by fun_prop).compose siteWord_poly
  have head := ((show Poly (fun q : X => q.1.1.2.1) by fun_prop).pair addr).compose (easy_cut Easy.identity).fstCompose.poly
  have flag := (head.pair (show Poly (fun q : X => q.1.2.1) by fun_prop)).compose easyWordEq.poly
  have hit := (show Poly (fun q : X => (q.1.1,q.2)) by fun_prop).compose atSite_poly
  exact (flag.pair (hit.compose Iter.negate.poly)).compose (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly

theorem validate_poly : Poly validate := by
  have sources : Poly (fun q : LaneQuery => sourceAddresses q.1.1) := (Easy.fst.compose Easy.fst).poly.compose sourceAddresses_poly
  have clean := (Easy.snd.poly.pair (sources.pair (show Poly (fun q : LaneQuery => q.1.2.2.1) by fun_prop))).compose clamped_poly
  have keys : Poly (fun q : LaneQuery => q.1.1.2.2.1) := by fun_prop
  have errors := ((Poly.identity.pair keys).compose (Poly.push default [] tested_poly)).compose (any_poly id Poly.identity)
  exact (clean.pair (errors.compose Iter.negate.poly)).compose (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchBanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Four physical banks in an original switch's half-wire packet -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code VPVNP Compression PairSimulation NearSquareRoot.Benes
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (ha : 2 ≤ 2^a)
variable (v : site m g)
variable (h : (state stages a g l).network.Half v)

theorem splitPacket_poly : Poly splitPacket := by
  have first := easy_cut (X:=Bool) Easy.identity
  have second := easy_cut (Easy.fst.pair first.sndCompose)
  have third := easy_cut (Easy.fst.pair second.sndCompose)
  exact ((first.fstCompose.pair second.fstCompose).pair third).poly

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchWord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape lookup of a switch port and its inverse address -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code NearSquareRoot NearSquareRoot.Benes
open CNFNetwork.SiteCheck VPVNP
noncomputable section

theorem port_poly : Poly port :=
  (show Poly (fun q : SwitchQuery => (q.1.1,q.1.2.1,q.1.2.2,q.2)) by fun_prop).compose switchBit_poly

private theorem toggle_poly : Poly toggle := by
  have head : Easy (fun w : Bits.Word => w.modifyHead Bool.not) := by
    convert Easy.listCase [] (((Easy.fst.compose Iter.negate).pair Easy.snd).compose Easy.cons) using 1
    all_goals try with_reducible_and_instances rfl
    funext w
    cases w <;> rfl
  have cut : Easy (cutLists (X:=Bool)) := easy_cut Easy.identity
  exact cut.fstCompose.poly.app (cut.sndCompose.compose head).poly

theorem move_poly : Poly move :=
  Poly.choose port_poly ((show Poly (fun q : SwitchQuery => (q.1.2.2,q.2)) by fun_prop).compose toggle_poly) Easy.snd.poly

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

private theorem addressBytes_poly : Poly addressBytes :=
  (show Poly (fun q : OffsetQuery => q.1.2.1.2.2) by fun_prop).app
    ((show Poly (fun q : OffsetQuery => (q.1.2.1.2.1,q.2)) by fun_prop).compose field_poly)

private theorem chooseBank_poly : Poly chooseBank := Poly.choose (by fun_prop) (by fun_prop) (by fun_prop)

theorem rowAt_poly : Poly rowAt := by
  have now := ((show Poly (fun q : OffsetQuery => q.1.1.1) by fun_prop).pair addressBytes_poly).compose port_poly
  have prior : Poly (fun q : OffsetQuery => q.1.1.2) := by fun_prop
  have pre := (prior.pair addressBytes_poly).compose move_poly
  have inc := (prior.pair pre).compose port_poly
  have out : Poly (fun q : OffsetQuery => q.1.2.2.1) := by fun_prop
  have offset (f : OffsetQuery → Bool) (hf : Poly f) := (((hf.pair out).compose chooseBank_poly).pair Easy.snd.poly).compose (Iter.facile false).poly
  have ib := (inc.pair (show Poly (fun q : OffsetQuery => q.1.2.2.2) by fun_prop)).compose chooseBank_poly
  exact (offset _ now).pair ((offset _ (now.compose Iter.negate.poly)).pair
    ((((show Poly (fun q : OffsetQuery => q.1.2.1.1) by fun_prop).pair pre).pair ib).compose atOffset_poly))

theorem rows_poly : Poly rows := by
  have b : Easy (fun q : Column => q.2.2.1.1) := by fun_prop
  exact (Poly.identity.pair ((Easy.ruler b).poly.compose Iter.poly_line)).compose (Poly.push default [] rowAt_poly)

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchFactor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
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

private theorem columns_poly : Poly columns :=
  rows_poly.compose ((Poly.maps _ Easy.fst.poly).pair
    ((Poly.maps _ (Easy.snd.compose Easy.fst).poly).pair (Poly.maps _ (Easy.snd.compose Easy.snd).poly)))

private theorem inspect_poly : Poly inspect := by
  let X := Input × Columns
  have clean := (show Poly (fun q : X => q.2.2.1) by fun_prop).compose ((any_poly id Poly.identity).compose Iter.negate.poly)
  have val : Poly (fun q : X => validate ((q.1.1,q.1.2.2.2.1.1,q.2.1,q.2.2.2),q.1.2.2.2.1.2.2,q.1.2.2.2.1.2.1)) :=
    (show Poly (fun q : X => ((q.1.1,q.1.2.2.2.1.1,q.2.1,q.2.2.2),q.1.2.2.2.1.2.2,q.1.2.2.2.1.2.1)) by fun_prop).compose validate_poly
  have same := (show Poly (fun q : X => (q.2.1,q.2.2.2)) by fun_prop).compose easyWordEq.poly
  exact (clean.pair (Poly.choose (show Poly (fun q : X => q.1.2.1) by fun_prop) val same)).compose
    (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly

theorem evaluate_poly : Poly evaluate :=
  (Poly.identity.pair ((Easy.snd.compose Easy.snd).poly.compose columns_poly)).compose inspect_poly

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding the stage, side, and lane of an original traversal row -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open IntegerMultiplication Code NearSquareRoot.Benes VPVNP Compression PackedSwitches
open SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
private theorem tail_easy : Easy tail := Easy.listCase [] Easy.snd

private theorem lastIndex_poly : Poly lastIndex := (Poly.identity.app Poly.identity).compose tail_easy.poly

theorem sideAxis_poly : Poly sideAxis := by
  have remaining := (Easy.snd.poly.pair (Easy.fst.poly.compose lastIndex_poly)).compose (easy_cut Easy.identity).sndCompose.poly
  exact Poly.choose (Easy.exchange.compose Iter.small_easy).poly ((Code.Poly.const false).pair Easy.snd.poly)
    ((Code.Poly.const true).pair remaining)

theorem prevIndex_poly : Poly prevIndex :=
  Poly.choose ((Easy.snd.pair (Easy.const [()])).compose Iter.small_easy).poly
    (Easy.fst.poly.compose lastIndex_poly) (Easy.snd.compose tail_easy).poly

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchOrdinal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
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

theorem coordinates_poly : Poly coordinates := by
  have g : Realizes reg (fun q => q.1.length) := by
    change Poly (fun q : Tally × Tally => tally q.1.length)
    simpa only [recover_tally] using (Easy.fst (X:=Tally) (Y:=Tally)).poly
  have j : Realizes reg (fun q => q.2.length) := by
    change Poly (fun q : Tally × Tally => tally q.2.length)
    simpa only [recover_tally] using (Easy.snd (X:=Tally) (Y:=Tally)).poly
  have two := (Figure.natural (r:=reg) 2).repeated g
  have div := ((Figure.of_spoken j).quotients two).pay ((diameter _ j).mono (fun q => Nat.div_le_self ..))
  have rem := ((Figure.of_spoken j).modded two).pay ((diameter _ j).mono (fun q => Nat.mod_le ..))
  change Poly (fun q : Tally × Tally => tally (q.2.length/2^q.1.length)) at div
  change Poly (fun q : Tally × Tally => tally (q.2.length%2^q.1.length)) at rem
  exact div.pair ((Easy.fst.poly.pair rem).compose field_poly).rev

private theorem quarter_poly : Poly quarter :=
  (((Easy.ruler Easy.identity).compose halfCost.fstCompose).compose halfCost.fstCompose).poly

theorem columnAt_poly : Poly columnAt := by
  have g : Poly (fun q : ColumnArgs => q.1.1.1) := by fun_prop
  have l : Poly (fun q : ColumnArgs => q.1.1.2) := by fun_prop
  have c := (g.pair (show Poly (fun q : ColumnArgs => q.2.1) by fun_prop)).compose coordinates_poly
  have d := g.app l
  have sk (j : ColumnArgs → Tally) (hj : Poly j) := (show Poly (fun q : ColumnArgs => q.1.2) by fun_prop).pair ((d.pair hj).compose sideAxis_poly)
  have p := (d.pair c.fstCompose).compose prevIndex_poly
  have zero := (c.fstCompose.pair (Code.Poly.const [()])).compose Iter.small_easy.poly
  have packet : Poly (fun q : ColumnArgs => q.2.2) := by fun_prop
  exact zero.pair (((sk _ c.fstCompose).pair (sk _ p)).pair ((g.pair (l.pair c.sndCompose)).pair
    (((packet.compose quarter_poly).pair packet).compose splitPacket_poly)))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SourceProgram
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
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

theorem sourceInput_poly (K : ℕ) : Poly (sourceInput K) := by
  have u : Realizes regime (fun N => K * index (4*K) N.length) := (Realizes.fix K).times (index_program _)
  have g := (Realizes.fix 3).times u
  have l := u.plus (Realizes.fix 2)
  have read : Poly (fun q : SourceQuery => q.1.1) := by fun_prop
  have size (f : Tally → ℕ) (hf : Realizes regime f) := read.compose (show Poly (fun N => tally (f N)) from hf)
  have table := ((size _ (g.plus l)).pair (Easy.fst.poly.compose (LeafSyntax.prepare_poly (4*K)))).compose generateTables_poly
  have cs := (show Poly (fun q : SourceQuery => q.1.2.2) by fun_prop).compose LeafSyntax.body_poly
  have ctx := ((size _ (g.plus u)).pair ((show Poly (fun q : SourceQuery => q.1.2.1) by fun_prop).pair cs)).compose context_poly
  exact ctx.pair (((((size _ g).pair (size _ l)).pair table).pair Easy.snd.poly).compose columnAt_poly)

theorem sourceCheck_poly (K : ℕ) : Poly (sourceCheck K) := (sourceInput_poly K).compose evaluate_poly

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisit
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A tape visitor for the three chronological witness roles -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code WitnessWalk CNFNetwork.SwitchFactor
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)

theorem childJobs_poly : Poly childJobs :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose (easy_zip [] []).poly)).compose
    (Poly.push [] ([],[]) (show Poly (fun p : Tally × (Tally × Bits.Word) => ((p.1,p.2.1),p.2.2)) by fun_prop))

theorem refreshKernel_poly {run : RefreshQuery → Option (List Tally)} (hr : Poly run) : Poly (refreshKernel run) := by
  have first : Poly (fun xs : List Bits.Word => xs.headD []) := by
    convert (Easy.listCase (X:=Bits.Word) [] Easy.fst).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext xs; cases xs <;> rfl
  have field := (show Poly (fun q : ShrinkReadQuery => q.1.2.1.2) by fun_prop).compose first
  have args := (show Poly (fun q : ShrinkReadQuery => q.1.1) by fun_prop).pair
    (field.pair (show Poly (fun q : ShrinkReadQuery => q.1.2.2) by fun_prop))
  exact bind_poly [] (args.compose hr) ((Easy.snd.pair (Easy.fst.compose Easy.snd)).compose Easy.some).poly

private theorem atNode_poly {kernel : Kernel} (hk : Poly kernel) : Poly (atNode kernel) := by
  let X := NodeQuery × ChildResult
  have jobs := (show Poly (fun q : X => (q.1.1.1.1.2,q.2.1.1,q.2.1.2.2)) by dsimp only [X]; fun_prop).compose childJobs_poly
  have key := (show Poly (fun q : X => ((q.1.1.1,q.2.1.2,q.1.1.2),q.2.2)) by dsimp only [X]; fun_prop).compose hk
  exact bind_poly ([],[]) key ((((Easy.fst.poly.compose jobs).pair (Easy.snd.compose Easy.snd).poly).pair
    (Easy.snd.compose Easy.fst).poly).compose Easy.some.poly)

theorem passVisit_poly {children : HistorySite × Bits.Word → Option ChildResult} {kernel : Kernel}
    (hc : Poly children) (hk : Poly kernel) : Poly (passVisit children kernel) :=
  bind_poly default (((Easy.fst.compose Easy.fst).pair Easy.snd).poly.compose hc) (atNode_poly hk)

theorem passVisit_iff (children : HistorySite × Bits.Word → Option ChildResult) (kernel : Kernel)
    (q : NodeQuery) (jobs : List Job) (tail : Bits.Word) (labels : List Tally) :
    passVisit children kernel q = some ((jobs,tail),labels) ↔
      ∃ ids bank rest, children (q.1.1,q.2) = some ((ids,bank),rest) ∧
        kernel ((q.1.1,bank,q.1.2),rest) = some (labels,tail) ∧
        jobs = childJobs (q.1.1.1.2,ids,bank.2) := by
  simp only [passVisit,atNode,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists]
  grind

theorem visitor_poly {stages : ℕ} (K : ℕ) {children : HistorySite × Bits.Word → Option ChildResult}
    {shrinking : Fin stages → Kernel} {refresh : RefreshQuery → Option (List Tally)}
    (hc : Poly children) (hs : ∀ i, Poly (shrinking i)) (hr : Poly refresh) :
    Poly (visitor K children shrinking refresh) := by
  let X := (VisitContext × Job) × Bits.Word
  have empty : Poly (fun t : Tally => t.isEmpty) := by
    convert (Easy.listCase (X:=Unit) true (Easy.const false)).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext t; cases t <;> rfl
  have tl : Poly (fun t : Tally => t.tail) := by
    convert (Easy.listCase (X:=Unit) [] Easy.snd).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext t; cases t <;> rfl
  have level : Poly (fun q : X => q.1.2.1.1) := by clear hs; dsimp only [X]; fun_prop
  have prev : Poly earlier := by clear hs; unfold earlier; fun_prop (disch := assumption)
  have args : Poly (fun q : X => (q.1.1.1,q.1.2.1.2,q.1.2.2)) := by clear hs; dsimp only [X]; fun_prop
  have src : Poly (leaf K) := Poly.choose (args.compose (sourceCheck_poly K))
    ((((Code.Poly.const []).pair Easy.snd.poly).pair (Code.Poly.const [])).compose Easy.some.poly) (Code.Poly.const none)
  have kern := (show Poly (fun x : ShrinkReadQuery => (x.1.1.1.2,x)) by clear hs; fun_prop).compose
    (dispatch_poly hs (refreshKernel_poly hr))
  exact Poly.choose (level.compose empty) src (prev.compose (passVisit_poly hc kern))

end OAI.Computability.MultitapeWeakETH.NativeGrid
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

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessForestCodes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prefix codes and ordered emissions of a forest of private choices -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (split_forest)

variable {D : Type} {visit : Visit D} {ctx : D}

private theorem Parses.append {xs bits n mid a} (h : Parses visit ctx xs bits n mid a)
    {ys k tail b} (g : Parses visit ctx ys mid k tail b) :
    Parses visit ctx (xs++ys) bits (n+k) tail (a++b) := by
  induction h with
  | nil => simpa using g
  | cons call _ _ kids siblings =>
    simpa only [List.cons_append,List.append_assoc,Nat.add_assoc] using
      Parses.cons call (by assumption) (siblings g)

theorem accepts_append (xs ys : List Job) (bits tail : Bits.Word) (out : List Tally) :
    Accepts visit ctx (xs++ys) bits tail out ↔ ∃ mid a b,
      Accepts visit ctx xs bits mid a ∧ Accepts visit ctx ys mid tail b ∧ out = a++b := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨n,k,mid,a,b,first,later,_,labels⟩ := split_forest h xs ys rfl
    exact ⟨mid,a,b,⟨n,first⟩,⟨k,later⟩,labels⟩
  · rintro ⟨_,_,_,⟨_,first⟩,⟨_,later⟩,rfl⟩
    exact ⟨_,first.append later⟩

theorem accepts_one (j : Job) (bits tail : Bits.Word) (out : List Tally) :
    Accepts visit ctx [j] bits tail out ↔ ∃ kids mid a b,
      visit ((ctx,j),bits) = some ((kids,mid),a) ∧ Accepts visit ctx kids mid tail b ∧ out = a++b := by
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | cons call child siblings =>
      cases siblings
      exact ⟨_,_,_,_,call,⟨_,child⟩,by simp⟩
  · rintro ⟨_,_,_,_,call,⟨_,child⟩,rfl⟩
    exact ⟨_,by simpa using Parses.cons call child (Parses.nil tail)⟩

/-- Independent child codes concatenate in the stored site order, including
the empty placement fiber. The same dependent tuple determines every emission. -/
theorem reads_forest (n : ℕ) (X : Fin n → Type) (job : Fin n → Job)
    (code : ∀ i, X i → Bits.Word) (names : ∀ i, X i → List Tally)
    (each : ∀ i, Reads visit ctx [job i] (code i) (names i)) :
    Reads visit ctx (List.ofFn job)
      (fun x : ∀ i, X i => (List.ofFn (fun i => code i (x i))).flatten)
      (fun x : ∀ i, X i => (List.ofFn (fun i => names i (x i))).flatten) := by
  induction n with
  | zero =>
    intro bits tail labels
    simp only [List.ofFn_zero,List.flatten_nil,List.nil_append]
    constructor
    · rintro ⟨_,h⟩; cases h; exact ⟨fun i => i.elim0,rfl,rfl⟩
    · rintro ⟨_,rfl,rfl⟩; exact ⟨_,.nil _⟩
  | succ n ih =>
    let jobs := List.ofFn (fun i : Fin n => job i.succ)
    have rest := ih (fun i => X i.succ) (fun i => job i.succ) (fun i => code i.succ)
      (fun i => names i.succ) (fun i => each i.succ)
    intro bits tail labels
    rw [show List.ofFn job = [job 0] ++ jobs from List.ofFn_succ,accepts_append]
    constructor
    · rintro ⟨mid,a,b,head,body,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (each 0 _ _ _).mp head
      obtain ⟨xs,rfl,rfl⟩ := (rest _ _ _).mp body
      refine ⟨Fin.cons x xs,?_,?_⟩
      · simpa only [List.ofFn_succ (n:=n),List.flatten_cons,Fin.cons_zero,Fin.cons_succ,List.append_assoc] using hx
      · simp only [List.ofFn_succ (n:=n),List.flatten_cons,Fin.cons_zero,Fin.cons_succ]
    · rintro ⟨x,rfl,rfl⟩
      let xs (i : Fin n) := x i.succ
      let mid := (List.ofFn fun i : Fin n => code i.succ (xs i)).flatten ++ tail
      let tags := (List.ofFn fun i : Fin n => names i.succ (xs i)).flatten
      refine ⟨mid,names 0 (x 0),tags,(each 0 _ _ _).mpr ⟨x 0,?_,rfl⟩,(rest _ _ _).mpr ⟨xs,rfl,rfl⟩,?_⟩
      · simp only [List.ofFn_succ (n:=n),List.flatten_cons,List.append_assoc]; rfl
      · simp only [List.ofFn_succ (n:=n),List.flatten_cons]; rfl

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitCases
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact source and successor cases of the chronological tape visitor -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code WitnessWalk CNFNetwork.SwitchFactor VPVNP CompressorRecords

open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (leaf)

variable {stages : ℕ} (K : ℕ) (children : HistorySite × Bits.Word → Option ChildResult)
  (shrinking : Fin stages → Kernel) (refresh : RefreshQuery → Option (List Tally))
  (q : LeafSyntax.Query) (log : WriteBytes)

theorem visitor_zero (site : Tally) (packet bits : Bits.Word) :
    visitor K children shrinking refresh (((q,log),(([],site),packet)),bits) =
      (sourceRead K ((q,site,packet),bits)).map (fun tail => (([],tail),[])) := by
  unfold visitor leaf sourceRead
  cases sourceCheck K (q,site,packet) <;> rfl

private theorem accepts_nil {D : Type} (visit : Visit D) (ctx : D) (a b : Bits.Word) (ls : List Tally) :
    Accepts visit ctx [] a b ls ↔ a = b ∧ ls = [] := by
  constructor
  · rintro ⟨_,h⟩; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨_,.nil _⟩

theorem visitor_leaf_reads {X : Type} (reader : ChoiceReader X) (site : Tally) (packet : Bits.Word)
    (spec : ∀ bits, (reader.read bits).map Prod.snd = sourceRead K ((q,site,packet),bits)) :
    Reads (visitor K children shrinking refresh) (q,log) [(([],site),packet)] reader.encode (fun _ => []) := by
  intro bits tail labels
  rw [accepts_one]
  have run := visitor_zero K children shrinking refresh q log site packet bits
  rw [← spec] at run
  simp only [Option.map_map] at run
  constructor
  · rintro ⟨js,mid,ls,below,hit,parse,rfl⟩
    rw [run,Option.map_eq_some_iff] at hit
    obtain ⟨⟨x,b⟩,got,eqn⟩ := hit
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := (Prod.mk.inj eqn.symm).imp_left Prod.mk.inj
    obtain ⟨rfl,rfl⟩ := (accepts_nil _ _ _ _ _).mp parse
    exact ⟨x,(reader.read_iff bits x _).mp got,rfl⟩
  · rintro ⟨x,h,rfl⟩
    refine ⟨[],tail,[],[],?_,⟨_,.nil _⟩,rfl⟩
    rw [run,(reader.read_iff bits x tail).mpr h]
    rfl

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessPushCodes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact witness words for pushing site factors through a compression term -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code VPVNP CompressorRecords NetworkKernel PairSimulation LocalHistory
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (push_encode)
open scoped Classical
noncomputable section

variable {D : Type} {visit : Visit D} {ctx : D}

private theorem node_reads {H X : Type} {K C : H → Type} (e : X ≃ Σ h, C h × K h)
    (j : Job) (kids : H → List Job) (head : ∀ h, K h → Bits.Word) (emit : ∀ h, K h → List Tally)
    (codes : ∀ h, C h → Bits.Word) (tags : ∀ h, C h → List Tally) (encode : X → Bits.Word)
    (split : ∀ x, encode x = head (e x).1 (e x).2.2 ++ codes (e x).1 (e x).2.1)
    (step : ∀ bits js mid ls, visit ((ctx,j),bits) = some ((js,mid),ls) ↔ ∃ h k,
      js = kids h ∧ bits = head h k ++ mid ∧ ls = emit h k)
    (sub : ∀ h, Reads visit ctx (kids h) (codes h) (tags h)) :
    Reads visit ctx [j] encode (fun x => emit (e x).1 (e x).2.2 ++ tags (e x).1 (e x).2.1) := by
  intro bits tail labels
  rw [accepts_one]
  constructor
  · rintro ⟨js,mid,ls,below,hit,accepted,rfl⟩
    obtain ⟨h,k,rfl,rfl,rfl⟩ := (step _ _ _ _).mp hit
    obtain ⟨c,rfl,rfl⟩ := (sub h _ _ _).mp accepted
    have eqn := e.apply_symm_apply (⟨h,c,k⟩ : Σ h, C h × K h)
    refine ⟨e.symm ⟨h,c,k⟩,?_,?_⟩
    · rw [split,eqn,List.append_assoc]
    · dsimp only; rw [eqn]
  · rintro ⟨x,rfl,rfl⟩
    rw [split,List.append_assoc]
    exact ⟨_,_,_,_,(step _ _ _ _).mpr ⟨_,_,rfl,rfl,rfl⟩,(sub _ _ _ _).mpr ⟨_,rfl,rfl⟩,rfl⟩

variable {R L : Type}
  [CommRing R]
  [Fintype L]
  {f : L → R}
  {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network}
  {t : Term R N}
  (r : TermParsers f t)
  (P : SiteParsers f N)
  (before : ∀ v, N.Half v → Job)
  (parent : ∀ v, t.output.Half v → Job)

/-- The old half-wires, chosen kernel, and all child monomials are precisely the
components of the verified VPVNP push equivalence. -/
theorem reads_push (childNames : ∀ u h, (P.witnesses u h).Choice → List Tally)
    (each : ∀ u h, Reads visit ctx [before u h] (P.read u h).encode (childNames u h))
    (v : t.output.Site) (z : t.output.Half v) (emit : ∀ a, (r.witness v a z).Choice → List Tally)
    (step : ∀ bits js mid ls, visit ((ctx,parent v z),bits) = some ((js,mid),ls) ↔ ∃ a k,
      js = children r before v a ∧ bits = r.nodeBits v a z k ++ mid ∧ ls = emit a k) :
    let e := t.pushChoice P.factors P.witnesses r.witness v z
    let o := r.order.children v
    Reads visit ctx [parent v z] ((r.push P).read v z).encode
      (fun x => emit (e x).1 (e x).2.2 ++ (List.ofFn fun j =>
        let u := o.entries j; childNames u.val ((e x).1 u.val u.prop) ((e x).2.1 u)).flatten) := by
  intro e o
  apply node_reads e (parent v z) (children r before v) (fun a k => r.nodeBits v a z k) emit
    (fun a x => (List.ofFn fun j => let u := o.entries j; (P.read u.val (a u.val u.prop)).encode (x u)).flatten)
    (fun a x => (List.ofFn fun j => let u := o.entries j; childNames u.val (a u.val u.prop) (x u)).flatten)
    _ (push_encode r P v z) step
  intro a bits tail labels
  let fam (u : t.Preimage v) := (P.witnesses u.val (a u.val u.prop)).Choice
  have forest := reads_forest o.length (fun j => fam (o.entries j))
    (fun j => let u := o.entries j; before u.val (a u.val u.prop))
    (fun j => let u := o.entries j; (P.read u.val (a u.val u.prop)).encode)
    (fun j => let u := o.entries j; childNames u.val (a u.val u.prop))
    (fun j => each _ _) bits tail labels
  refine forest.trans ?_
  constructor
  · rintro ⟨x,hc,he⟩
    let y := Equiv.piCongrLeft fam o.entries x
    have same j : y (o.entries j) = x j := Equiv.piCongrLeft_apply_apply ..
    exact ⟨y,by simpa only [same] using hc,by simpa only [same] using he⟩
  · rintro ⟨x,hc,he⟩
    exact ⟨fun j => x (o.entries j),hc,he⟩

end
end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.VPVNP_PairSelectedKernelReaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identifying the actual local kernel reader at every recorded pass

The origin recorded by the online descriptor selects the very same shrink
or refresh term parser as the repeated monomial history, including its
kernel witnesses and all private choice words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression NetworkKernel CompressorRecords

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
  {a g b n : ℕ} {X : State a g}

open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

private theorem bindMatch {b' n' : ℕ} (E : StateExecution R b n X)
    (next : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (K : E.MapWitnesses f) (V : ∀ z, (next z).MapWitnesses f)
    (r : ExecutionReaders E K) (s : ∀ z, ExecutionReaders (next z) (V z))
    (o : PassOrigins B f hf E) (t : ∀ z, PassOrigins B f hf (next z))
    (first : ReaderOrigins B f hf E K r o) (rest : ∀ z, ReaderOrigins B f hf (next z) (V z) (s z) (t z)) :
    ReaderOrigins B f hf (E.bind next) _ (bindReaders E next K V r s) (bindOrigins B f hf E next o t) := by
  induction E with
  | done => exact rest ()
  | more _ _ ih =>
    exact ⟨first.1,fun i => ih i _ (K.2 i) _ (r.2 i) _ (o.2 i) _ (first.2 i) (fun z => rest ⟨i,z⟩)⟩

variable {l d : ℕ} {μ : ℝ}

private theorem matchId (a : ℕ) : ProcedureMatch B f hf (ProcedureReaders.id a f) (idOrigins B f hf a) := by
  intro g n h X
  have eqn := h.trans (Nat.zero_add g)
  subst g
  trivial

private theorem matchSeq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {Q : Procedure R b c l' d' ν}
    {K : P.MapWitnesses f} {V : Q.MapWitnesses f}
    {r : ProcedureReaders P K} {s : ProcedureReaders Q V}
    {o : ProcedureOrigins B f hf P} {t : ProcedureOrigins B f hf Q}
    (first : ProcedureMatch B f hf r o) (rest : ProcedureMatch B f hf s t) :
    ProcedureMatch B f hf (r.seq s) (ProcedureOrigins.seq B f hf o t) :=
  fun g n eqn X =>
    let E := P.run (l'+g) n (eqn.trans (Nat.add_assoc l l' g)) X
    bindMatch B f hf E _ _ _ _ _ _ _ (first _ _ _ X) (fun z => rest _ _ _ (E.finalState z))

private theorem matchReindex {a' b' l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ}
    {K : P.MapWitnesses f} {r : ProcedureReaders P K} {o : ProcedureOrigins B f hf P}
    (h : ProcedureMatch B f hf r o) {ha : a = a'} {hb : b = b'} {hl : l = l'} {hd : d = d'} {hm : μ = ν} :
    ProcedureMatch B f hf (r.reindex (ha := ha) (hb := hb) (hl := hl) (hd := hd) (hμ := hm))
      (ProcedureOrigins.reindex B f hf o) := by subst a' b' l' d' ν; exact h

private theorem shrinkMatch (j : Fin S.steps) :
    ProcedureMatch B f hf (shrinkProcedureReaders B f hf j) (shrinkOrigins B f hf j) := by
  intro g n h X
  subst n
  exact ⟨fun _ => rfl,fun _ => trivial⟩

private theorem refreshMatch :
    ProcedureMatch B f hf (refreshProcedureReaders B f hf) (refreshOrigins B f hf) := by
  intro g n h X
  subst n
  exact ⟨fun _ => rfl,fun _ => trivial⟩

private theorem prefixMatch (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureMatch B f hf (prefixReaders S (B.shrinkProcedure f hf) (B.shrinkProcedureWitnesses f hf)
      (shrinkProcedureReaders B f hf) j hj) (prefixOrigins B f hf j hj) := by
  induction j with
  | zero =>
    simp only [prefixReaders,prefixOrigins,prefixWitnesses,BlockSchedule.shrinkPrefix]
    exact matchReindex B f hf (matchId B f hf _)
  | succ j ih =>
    simp only [prefixReaders,prefixOrigins,prefixWitnesses,BlockSchedule.shrinkPrefix]
    exact matchReindex B f hf (matchSeq B f hf (ih (Nat.le_of_succ_le hj))
      (matchReindex B f hf (shrinkMatch B f hf ⟨j,hj⟩)))

private theorem blockMatch :
    ProcedureMatch B f hf (blockReaders B f hf) (blockOrigins B f hf) := by
  unfold blockReaders blockOrigins assembleReaders
  exact matchReindex B f hf (matchSeq B f hf (matchReindex B f hf (prefixMatch B f hf S.steps le_rfl))
    (refreshMatch B f hf))

private theorem repeatMatch (g T n : ℕ) (h : n = T*S.laneBits+g) (X : State (S.degreeExponent 0) n) :
    ReaderOrigins B f hf ((B.procedure f hf).repeatExecution g T n h X) _
      (repeatReaders (blockReaders B f hf) g T n h X) (repeatOrigins B f hf g T n h X) := by
  induction T generalizing n with
  | zero =>
    have eqn : n = g := by simpa using h
    subst g
    trivial
  | succ T ih =>
    let E := (B.procedure f hf).run (T*S.laneBits+g) n (by rw [h,Nat.succ_mul]; omega) X
    exact bindMatch B f hf E _ _ _ _ _ _ _ (blockMatch B f hf _ _ _ X) (fun z => ih _ rfl (E.finalState z))

/-- Matching the physical origin now rewrites the whole selected term parser
to the shrink or refresh implementation proved at that origin. -/
theorem execute_originReaders {n : ℕ} (T : ℕ) (hT : T*S.laneBits ≤ n) (X : State (S.degreeExponent 0) n) :
    ReaderOrigins B f hf (B.execute f hf T hT X) _
      (repeatReaders (blockReaders B f hf) _ T n (Nat.add_sub_of_le hT).symm X)
      (executeOrigins B f hf T hT X) :=
  repeatMatch B f hf _ T n (Nat.add_sub_of_le hT).symm X

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitChildren
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Child jobs and private prefixes in the selected term parser's order -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression CompressorRecords NetworkKernel PairSimulation
open LocalHistory NodeArguments TraversalRows TreeDecode WitnessWalk
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {f : B.Entry → R} {hf : B.IsSolution f}

local notation "rdr(" V ")" => originReader B f hf (SelectedLevel.origin V) (SelectedLevel.term V)

private theorem selected_order (V : SelectedLevel B f hf) :
    (∀ u, (rdr(V)).order.children u = (siteOrder V.input).restrict
      (fun p => u = (V.pass.step.term V.term).place p)) ∧
    (∀ u, (rdr(V)).order.outgoing u = outgoingOrder V.input u) ∧
    (∀ u, (rdr(V)).order.incoming u = incomingOrder V.input u) ∧
    (rdr(V)).payload = statePayload V.input := by
  rcases V with ⟨a,g,b,n,X,pass,origin,term,tape⟩
  cases origin with
  | shrink i h X => subst g; exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  | refresh X => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidentHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A retained branch of the sparse formula's native descriptor computation -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression CompressorRecords DescriptorSpace
open PairSimulation LocalHistory TraversalRows TraversalRoles NetworkKernel DyadicBudget
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

set_option allowUnsafeReducibility true in
attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels
  BlockSchedule.Templates.execute CompiledResident.resident
set_option maxHeartbeats 1000000

variable {B f hf} (H : ResidentHistory B f hf)

theorem resident_children (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ children : HistorySite × Bits.Word → Option ChildResult, Poly children ∧ ∀ H : ResidentHistory B f hf,
      max 1 (slotDegree S) ≤ gridIndex B H.volume → H.Children children := by
  obtain ⟨read,cost,correct⟩ := history_child_bank B f hf
  exact ⟨read,cost,fun H room => correct H.volume ((le_max_left ..).trans room) ((le_max_right ..).trans room)
    H.path H.log H.stored⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform space and fuel cutoffs for the private witness traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (data?)

private theorem fits_poly : Poly fits := by
  have test : Easy (fun xs : Tally => xs.isEmpty) := by
    convert Easy.listCase (X:=Unit) true (Easy.const false) using 1
    all_goals try with_reducible_and_instances rfl
    funext xs; cases xs <;> rfl
  exact ((easy_cut Easy.identity).compose Easy.snd).poly.compose test.poly

private theorem fits_iff (cap n : Tally) : fits (cap,n) = true ↔ n.length ≤ cap.length := by
  simp [fits,cutLists,List.isEmpty_iff]

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem size_list_le {A : Type} [Codec A] (xs : List A) (b : ℕ) (room : ∀ x ∈ xs, size x ≤ b) :
    size xs ≤ (b+1)*xs.length+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have small := room x List.mem_cons_self
    have rest := ih (fun y hy => room y (List.mem_cons_of_mem _ hy))
    rw [size_cons,List.length_cons,Nat.mul_succ]
    omega

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkRank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding every accepted traversal by a decreasing row weight -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

variable {D : Type} {visit : Visit D} {ctx : D}

variable {ok : Job → Prop} {weight : Job → ℕ} (h : Descent visit ctx ok weight)

/-- Fixed branching at strictly smaller layers supplies a weight independent of
the guessed payload. The depth of a sparse chronological branch is logarithmic. -/
theorem layer_weight {degree depth : ℕ} (jobs : List Job) (count : jobs.length ≤ degree)
    (earlier : ∀ j ∈ jobs, j.1.1.length < depth) :
    (jobs.map (fun j => (degree+1)^j.1.1.length)).sum < (degree+1)^depth := by
  cases depth with
  | zero =>
    cases jobs with
    | nil => simp
    | cons j js => exact False.elim (Nat.not_lt_zero _ (earlier j List.mem_cons_self))
  | succ n =>
    let weights := jobs.map (fun j => (degree+1)^j.1.1.length)
    have single (d) (hd : d ∈ weights) : d ≤ (degree+1)^n := by
      obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hd
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (earlier j mem))
    have sum := List.sum_le_card_nsmul weights _ single
    have width : weights.length ≤ degree := by simpa only [weights,List.length_map] using count
    have total : weights.sum ≤ degree*((degree+1)^n) := sum.trans (Nat.mul_le_mul_right _ width)
    have strict := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self degree) (Nat.pow_pos (n:=n) (Nat.succ_pos degree))
    exact total.trans_lt (strict.trans_eq (by rw [pow_succ,Nat.mul_comm]))

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessReplyBound
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding local replies on malformed private candidates -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.count)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.program)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (Meter.length)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (stored)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (fits)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (fits_poly)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (fits_iff)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (sublist_size)

variable {D : Type}

private theorem gate_poly (degree : ℕ) : Poly (gate degree) := by
  have js : Poly (fun q : ReplyInput => q.2.1.1) := by fun_prop
  have emptyStore := (js.pair (Code.Poly.const ([] : Bits.Word))).pair (Code.Poly.const ([] : List Tally))
  let bounds (q : ReplyInput) := fits (tally degree,ruler q.2.1.1)
  let space (q : ReplyInput) := fits (q.1.1,Meter.count stored ((q.2.1.1,[]),[]))
  let shorter (q : ReplyInput) := fits (ruler q.1.2,ruler q.2.1.2)
  have p : Poly bounds := ((Code.Poly.const _).pair (js.compose (Easy.ruler Easy.identity).poly)).compose fits_poly
  have s : Poly space := ((Easy.fst.compose Easy.fst).poly.pair (emptyStore.compose (Meter.program stored))).compose fits_poly
  have n : Poly shorter :=
    (((Easy.ruler (Easy.fst.compose Easy.snd)).pair (Easy.ruler ((Easy.snd.compose Easy.fst).compose Easy.snd))).poly).compose fits_poly
  have result := Poly.choose p (Poly.choose s (Poly.choose n (Easy.snd.compose Easy.some).poly (Code.Poly.const none))
    (Code.Poly.const none)) (Code.Poly.const none)
  convert result using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  unfold gate SafeReply
  dsimp only [bounds,space,shorter,replySize]
  simp only [Bool.cond_eq_ite,fits_iff,Meter.length,tally_length,ruler_length]
  by_cases h₁ : q.2.1.1.length ≤ degree
    <;> by_cases h₂ : size (((q.2.1.1,([] : Bits.Word)),([] : List Tally)) : Store) ≤ q.1.1.length
    <;> by_cases h₃ : q.2.1.2.length ≤ q.1.2.length
    <;> simp [h₁,h₃] at *

open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)

theorem boundedVisit_poly [Codec D] (degree : ℕ) {room : D → Tally} {visit : Visit D} (hr : Poly room) (hv : Poly visit) :
    Poly (boundedVisit degree room visit) := by
  let X := ((D × Job) × Bits.Word) × Answer
  have ctx : Poly (fun q : X => q.1.1.1) := by dsimp only [X]; fun_prop
  have arg := (((ctx.compose hr).pair (Easy.fst.compose Easy.snd).poly).pair Easy.snd.poly).compose (gate_poly degree)
  exact bind_poly default hv arg

theorem boundedVisit_iff (degree : ℕ) (room : D → Tally) (visit : Visit D) (ctx : D) (j : Job) (bits : Bits.Word) (a : Answer) :
    boundedVisit degree room visit ((ctx,j),bits) = some a ↔
      visit ((ctx,j),bits) = some a ∧ SafeReply degree (room ctx).length bits a := by
  unfold boundedVisit gate
  cases h : visit ((ctx,j),bits) with
  | none => simp
  | some v =>
    simp only [Option.bind_some,Option.some.injEq]
    split_ifs with ok <;> grind

/-- Every guarded success has enough potential to pay for all child visits,
even on an invalid site number or malformed input packet. -/
theorem bounded_descent (degree : ℕ) (room : D → Tally) (visit : Visit D) (ctx : D)
    (lower : ∀ j bits a, visit ((ctx,j),bits) = some a → ∀ child ∈ a.1.1, child.1.1.length < j.1.1.length) :
    Descent (boundedVisit degree room visit) ctx (fun j => size j ≤ (room ctx).length)
      (fun j => (degree+1)^j.1.1.length) := by
  intro j _ bits children next names hit
  obtain ⟨raw,hc,hs,small⟩ := (boundedVisit_iff degree room visit ctx j bits _).mp hit
  refine ⟨?_,layer_weight children hc (lower j bits _ raw),small⟩
  intro c member
  have fits := sublist_size (List.singleton_sublist.mpr member)
  change size (((children,([] : Bits.Word)),([] : List Tally)) : Store) ≤ _ at hs
  simp only [size_prod,size_cons] at fits hs ⊢
  omega

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitBounds
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length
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
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (selected_order)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (size_list_le)
open scoped Classical
noncomputable section

theorem visitor_lower {stages : ℕ} (K : ℕ) (children : HistorySite × Bits.Word → Option ChildResult)
    (sh : Fin stages → Kernel) (refresh : RefreshQuery → Option (List Tally)) (ctx : VisitContext)
    (j : Job) (bits : Bits.Word) (ans : Answer) (h : visitor K children sh refresh ((ctx,j),bits) = some ans) :
    ∀ child ∈ ans.1.1, child.1.1.length < j.1.1.length := by
  obtain ⟨⟨lvl,site⟩,packet⟩ := j
  obtain ⟨⟨jobs,tail⟩,ls⟩ := ans
  cases lvl with
  | nil =>
    simp only [visitor,List.isEmpty_nil,Bool.cond_true,leaf] at h
    cases e : CNFNetwork.SwitchFactor.sourceCheck K (ctx.1,site,packet) <;> simp_all
  | cons a lvl =>
    change passVisit _ _ _ = some ((jobs,tail),ls) at h
    obtain ⟨ids,bank,rest,_,_,rfl⟩ := (passVisit_iff ..).mp h
    intro child mem
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.lt_succ_self _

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

set_option maxHeartbeats 1200000 in
theorem history_job_size (big : 1 < H.volume.length) (fits : max 1 (slotDegree S) ≤ gridIndex B H.volume)
    (j : Fin H.passes.length) (u : H.passes[j.val].input.network.Site) (h : H.passes[j.val].input.network.Half u) :
    size (inputJob H.passes[j.val].input j.val u h) ≤ packetLimit B H.volume.length := by
  let V := H.passes[j.val]
  let s := gridIndex B H.volume
  have cap := scale_polynomial B big
  have sSmall := (scale_ge B s).trans cap
  have room : 1 ≤ s := (le_max_left ..).trans fits
  have ⟨p,w⟩ := history_size room H.path V (List.getElem_mem (l:=H.passes) j.isLt)
  exact input_size B V.input j.val _ u h
    (j.isLt.le.trans ((passes_bound H).trans (Nat.mul_le_mul_left _ sSmall)))
    (p.trans ((source_positions B room).trans cap)) (V.oldDegree_le.trans (((le_max_right ..).trans fits).trans sSmall)) (w.trans cap)

set_option maxHeartbeats 1200000 in
theorem history_child_bounds (big : 1 < H.volume.length) (fits : max 1 (slotDegree S) ≤ gridIndex B H.volume)
    (j : Fin H.passes.length) :
    let V := H.passes[j.val]
    let r := originReader B f hf V.origin V.term
    ∀ v a, let jobs := WitnessWalk.children r (inputJob V.input j.val) v a
      jobs.length ≤ B.recordLimit ∧ replySize jobs ≤ jobRoom B H.volume.length := by
  intro V r v a jobs
  let id := (outputOrder V).entries.symm v
  have ord := (selected_order V).1 v
  have sizeEq : jobs.length = ((levelLayer B f hf V).ids id).length := by
    change (List.ofFn _).length = (List.ofFn _).length
    simp only [List.length_ofFn]
    rw [ord]
    change _ = ((siteOrder V.input).restrict (fun u => (outputOrder V).entries id = (V.pass.step.term V.term).place u)).length
    rw [show (outputOrder V).entries id = v from (outputOrder V).entries.apply_symm_apply v]
  have cap := TraversalRows.selected_capacity B f hf _ (lanes_fit B _) (source B _) H.path
  rw [selectedLayers_eq_levels] at cap
  have count := sizeEq.le.trans (cap _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨V,List.getElem_mem (l:=H.passes) j.isLt,rfl⟩)) id)
  refine ⟨count,?_⟩
  have allSmall (c) (mem : c ∈ jobs) : size c ≤ packetLimit B H.volume.length := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact history_job_size H big fits j _ _
  have bound := size_list_le jobs _ allSmall
  have total := bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ count) 1)
  simp only [replySize,size_prod,size_nil,jobRoom,Nat.mul_succ]
  omega

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessPushNames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered coefficient labels of the factor expansion at a site -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code VPVNP NetworkKernel CompressorRecords PairSimulation LocalHistory
open scoped Classical
noncomputable section

variable {D L R : Type}
  [Fintype L]
  [CommRing R]
  {f : L → R}
  {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network}
  {hist : ℕ}
  (order : L ≃ Fin hist)
  (visit : Visit D)
  (ctx : D)

private theorem count_flatten {A : Type} [BEq A] [LawfulBEq A] (ls : List (List A)) (a : A) :
    ls.flatten.count a = (ls.map (fun s => s.count a)).sum := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatten_cons,List.count_append,ih,List.map_cons,List.sum_cons]

/-- Pushing factors through one term preserves the actual code and sums all
multiplicities from the local maps and independently chosen child monomials. -/
theorem SiteSpec.push {t : Term R N} (r : TermParsers f t) (P : SiteParsers f N)
    {before : SiteJobs N} {after : SiteJobs t.output} (sites : SiteSpec order visit ctx P before)
    (step : NodeSpec order visit ctx r before after) : SiteSpec order visit ctx (r.push P) after := by
  choose child ccount crun using sites
  intro v z
  obtain ⟨emit,ecount,erun⟩ := step v z
  let e := t.pushChoice P.factors P.witnesses r.witness v z
  let o := r.order.children v
  let kids (x : ((r.push P).witnesses v z).Choice) := List.ofFn fun j => let u := o.entries j
    child u.val ((e x).1 u.val u.prop) ((e x).2.1 u)
  let labels (x : ((r.push P).witnesses v z).Choice) := emit (e x).1 (e x).2.2 ++ (kids x).flatten
  refine ⟨labels,?_,?_⟩
  · intro x l
    simp only [labels,List.count_append,ecount,count_flatten,kids,List.map_ofFn,Function.comp_def,ccount,List.sum_ofFn]
    change _ + _ = (∑ u : t.Preimage v, (P.witnesses u.val ((e x).1 u.val u.prop)).exponents ((e x).2.1 u) l) + _
    rw [Nat.add_comm]
    exact congrArg (· + _) (o.entries.sum_comp (fun u => (P.witnesses u.val ((e x).1 u.val u.prop)).exponents ((e x).2.1 u) l))
  · have joined := reads_push r P before after (fun u h x => (child u h x).map (tally ∘ Fin.val))
      crun v z (fun a x => (emit a x).map (tally ∘ Fin.val)) erun
    intro bits tail out
    exact (joined bits tail out).trans (exists_congr fun x => and_congr_right fun _ => by
      simp only [labels,kids,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,e,o])

end
end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryForest
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Following a chronological branch through the factor expansion -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords NetworkKernel PairSimulation LocalHistory
open NodeArguments TreeDecode WitnessWalk
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castParsers)
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}
    (visit : Visit VisitContext) (ctx : VisitContext)

theorem layerSteps_of_index {first : ℕ} (vs : List (SelectedLevel B f hf))
    (h : ∀ i : Fin vs.length, LayerStep order visit ctx (first+i.val) vs[i.val]) : LayerSteps order visit ctx first vs := by
  induction vs generalizing first with
  | nil => trivial
  | cons v vs ih =>
    have head := h ⟨0,by simp⟩
    refine ⟨head,ih (fun i => ?_)⟩
    have tail := h ⟨i.val+1,by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using i.isLt⟩
    simpa only [List.getElem_cons_succ,Nat.add_right_comm first 1 i.val,Nat.add_assoc] using tail

private theorem pull_job {N M : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} (e : N = M) (level : ℕ) (o : Order M.Site) (pack : ∀ u, M.Half u → Bits.Word) :
    (fun u h => ((tally level,tally (((e.symm ▸ o : Order N.Site).entries.symm u).val)),pullBits e pack u h)) =
      pullJob e (fun u h => ((tally level,tally (o.entries.symm u).val),pack u h)) := by cases e; rfl

private theorem step_output (V : SelectedLevel B f hf) (level : ℕ) :
    outputJob V level = pullJob (V.pass.output_eq V.term) (inputJob (V.pass.next V.term) (level+1)) :=
  pull_job (V.pass.output_eq V.term) _ (siteOrder (V.pass.next V.term)) (packed (V.pass.next V.term))

private theorem pass_eq {N M Y : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} (e : N=M) (c : TermChain R M Y) (r : ChainParsers f c)
    (P : SiteParsers f N) (job : SiteJobs M) (last : SiteJobs Y)
    (atHead : SiteSpec order visit ctx P (pullJob e job))
    (later : ∀ Q, SiteSpec order visit ctx Q job → SiteSpec order visit ctx (finalParsers c r Q) last) :
    SiteSpec order visit ctx (finalParsers (e.symm ▸ c) (castParsers e.symm c r) P) last := by
  cases e
  exact later P atHead

set_option maxHeartbeats 1200000 in
theorem branch_forest {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses f) (rd : ExecutionReaders E W) (orig : PassOrigins B f hf E) (rec : E.Records) (z : E.Choices)
    (matchers : ReaderOrigins B f hf E W rd orig) (first : ℕ) :
    let passes := collectLevels B f hf E W rd orig z
    LayerSteps order visit ctx first passes → ∀ P : SiteParsers f X.network,
      SiteSpec order visit ctx P (inputJob X first) →
      SiteSpec order visit ctx (finalParsers (E.termChain rec z) (branchParsers E W rd rec z) P)
        (inputJob (E.finalState z) (first+passes.length)) := by
  induction E generalizing first with
  | done => intro _ _ _ h; exact h
  | @more a g b' n' X pass tail ih =>
    intro passes steps P start
    let V : SelectedLevel B f hf := ⟨a,g,b',n',X,pass,orig.1,z.1,rd.1.select.encode z.1⟩
    let rest := collectLevels B f hf (tail z.1) (W.2 z.1) (rd.2 z.1) (orig.2 z.1) z.2
    change LayerStep order visit ctx first V ∧ LayerSteps order visit ctx (first+1) rest at steps
    have head := steps.1
    change NodeSpec order visit ctx (originReader B f hf orig.1 z.1) (inputJob X first) (outputJob V first) at head
    rw [← matchers.1 z.1] at head
    have pushed := SiteSpec.push order visit ctx _ P start head
    rw [step_output] at pushed
    have later := ih z.1 (W.2 z.1) (rd.2 z.1) (orig.2 z.1) (rec.2 z.1) z.2 (matchers.2 z.1) (first+1) steps.2
    have len : first+passes.length = first+1+rest.length := by change first+(rest.length+1) = _; omega
    rw [len]
    exact pass_eq order visit ctx (pass.output_eq z.1) _ _ _ _ _ pushed later

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidentForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The private words accepted on a complete chronological branch -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords NetworkKernel PairSimulation LocalHistory
open WitnessWalk DyadicBudget NodeArguments
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}

set_option maxHeartbeats 1000000 in
theorem resident_forest (visit : Visit VisitContext) (ctx : VisitContext) (H : ResidentHistory B f hf)
    (steps : ∀ i : Fin H.passes.length, LayerStep order visit ctx i.val H.passes[i.val])
    (P : SiteParsers f (source B (gridIndex B H.volume)).network)
    (start : SiteSpec order visit ctx P (inputJob (source B (gridIndex B H.volume)) 0)) :
    SiteSpec order visit ctx (H.finalParsers P) (inputJob ((gridExecution B f hf H.volume).finalState H.path) H.passes.length) := by
  let s := gridIndex B H.volume
  let X := source B s
  have allSteps := layerSteps_of_index order visit ctx (first:=0) H.passes
    (fun i => by simpa only [Nat.zero_add] using steps i)
  have walk := branch_forest order visit ctx (gridExecution B f hf H.volume) _ _ _
    (B.records f hf s (lanes_fit B s) X) H.path (execute_originReaders B f hf s (lanes_fit B s) X) 0 allSteps P start
  change SiteSpec order visit ctx (H.finalParsers P) (inputJob _ (0+H.passes.length)) at walk
  rwa [Nat.zero_add] at walk

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_GuardedHistory
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preserving all valid private codes under a uniform local size cutoff -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation NetworkKernel
open LocalHistory NodeArguments TraversalRows WitnessWalk DyadicBudget
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (accepts_nil)
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}

theorem visitRoom_poly (B : S.Templates) : Poly (visitRoom B) := by
  let reg : Strip.Regime VisitContext := ⟨size,send,Dom.base _⟩
  have n : Staff.Realizes reg (fun q => q.1.1.length) := by
    change Poly (fun q : VisitContext => tally q.1.1.length)
    simpa only [recover_tally] using (show Poly (fun q : VisitContext => q.1.1) by fun_prop)
  let t := (Staff.Realizes.fix (2^(4*stepSize B))).times n
  have s : Staff.Realizes reg (fun q => (2^(4*stepSize B)*q.1.1.length)^4) := by
    convert (t.times t).times (t.times t) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    ring
  let packet := ((Staff.Realizes.fix 2).times ((((Staff.Realizes.fix (S.steps+1)).times s).plus s).plus
    (((Staff.Realizes.fix 2).times s).times s))).plus (Staff.Realizes.fix 5)
  exact (((packet.plus (.fix 1)).times (.fix (B.recordLimit+1))).plus (.fix 5))

set_option maxHeartbeats 900000 in
theorem guarded_layer (visit : Visit VisitContext) (H : ResidentHistory B f hf) (ctx : VisitContext)
    (volume : ctx.1.1 = H.volume) (big : 1 < H.volume.length) (fits : max 1 (slotDegree S) ≤ gridIndex B H.volume)
    (j : Fin H.passes.length) (actual : LayerStep order visit ctx j.val H.passes[j.val]) :
    LayerStep order (boundedVisit B.recordLimit (visitRoom B) visit) ctx j.val H.passes[j.val] := by
  intro v b
  obtain ⟨names,counts,step⟩ := actual v b
  refine ⟨names,counts,?_⟩
  intro bits jobs tail labels
  rw [boundedVisit_iff,step,and_iff_left_iff_imp]
  rintro ⟨a,x,rfl,rfl,rfl⟩
  obtain ⟨count,space⟩ := history_child_bounds H big fits j v a
  exact ⟨count,by simpa only [visitRoom,tally_length,volume] using space,by simp⟩

private theorem guarded_leaf {D X : Type} (degree : ℕ) (room : D → Tally) (visit : Visit D) (ctx : D) (j : Job)
    (reader : ChoiceReader X) (base : Reads visit ctx [j] reader.encode (fun _ => []))
    (onlyLeaf : ∀ bits js mid ls, visit ((ctx,j),bits) = some ((js,mid),ls) → js = [] ∧ mid = bits)
    (space : replySize [] ≤ (room ctx).length) :
    Reads (boundedVisit degree room visit) ctx [j] reader.encode (fun _ => []) := by
  intro bits tail ls
  rw [← base,accepts_one,accepts_one]
  constructor
  · rintro ⟨js,mid,a,b,hit,sub,out⟩
    obtain ⟨call,_⟩ := (boundedVisit_iff ..).mp hit
    obtain ⟨rfl,rfl⟩ := onlyLeaf _ _ _ _ call
    exact ⟨[],_,a,b,call,(accepts_nil ..).mpr ((accepts_nil ..).mp sub),out⟩
  · rintro ⟨js,mid,a,b,call,sub,out⟩
    obtain ⟨rfl,rfl⟩ := onlyLeaf _ _ _ _ call
    exact ⟨[],_,a,b,(boundedVisit_iff ..).mpr ⟨call,by exact ⟨Nat.zero_le _,space,le_rfl⟩⟩,
      (accepts_nil ..).mpr ((accepts_nil ..).mp sub),out⟩

private theorem leaf_reply (flag : Bool) (bits : Bits.Word) (js : List Job) (mid : Bits.Word) (ls : List Tally)
    (hit : (bif flag then some bits else none).map (fun t => (([],t),[])) = some ((js,mid),ls)) :
    js = [] ∧ mid = bits := by
  cases flag <;> simp only [Bool.cond_true,Bool.cond_false,Option.map_none,Option.map_some,reduceCtorEq,
    Option.some.injEq,Prod.mk.injEq] at hit
  exact ⟨hit.1.1.symm,hit.1.2.symm⟩

/-- The fixed guarded visitor realizes every branch of the same source parser.
The source parser may be chosen before the chronological branch. -/
theorem guarded_visitor_oai :
    ∃ visit : Visit VisitContext, Poly visit ∧ ∃ N : ℕ,
      (∀ ctx, Descent visit ctx (fun j => size j ≤ (visitRoom B ctx).length)
        (fun j => (B.recordLimit+1)^j.1.1.length)) ∧
      ∀ (H : ResidentHistory B f hf) (q : LeafSyntax.Query), q.1 = H.volume → 1 < H.volume.length →
        N ≤ gridIndex B H.volume →
        let X := source B (gridIndex B H.volume)
        ∀ P : SiteParsers f X.network,
        (∀ u h c l, (P.witnesses u h).exponents c l = 0) →
        (∀ u h bits, ((P.read u h).read bits).map Prod.snd =
          CNFNetwork.SwitchFactor.sourceRead (stepSize B) ((q,tally ((siteOrder X).entries.symm u).val,packed X u h),bits)) →
        SiteSpec order visit (q,writes H.log) (H.finalParsers P)
          (inputJob ((gridExecution B f hf H.volume).finalState H.path) H.passes.length) := by
  obtain ⟨children,hc,child⟩ := resident_children B f hf
  obtain ⟨sh,refresh,hs,hr,N,kernels⟩ := history_kernels B order f hf
  let raw := visitor (stepSize B) children sh refresh
  let guard := boundedVisit B.recordLimit (visitRoom B) raw
  refine ⟨guard,boundedVisit_poly _ (visitRoom_poly B) (visitor_poly _ hc hs hr),max N (max 1 (slotDegree S)),
    fun ctx => bounded_descent _ _ _ _ (visitor_lower _ children sh refresh ctx),?_⟩
  intro H q eqn big large X P zeros correct
  have fits := (le_max_right ..).trans large
  apply resident_forest order guard (q,writes H.log) H
  · intro j
    exact guarded_layer order raw H _ eqn big fits j (resident_node order H _ children sh refresh _ eqn
      (child H fits) j (kernels H ((le_max_left ..).trans large) j))
  · intro u h
    refine ⟨fun _ => [],fun c l => (zeros u h c l).symm,?_⟩
    apply guarded_leaf _ _ raw _ _ (P.read u h)
    · exact visitor_leaf_reads _ _ _ _ _ _ _ _ _ (correct u h)
    · intro bits js mid ls hit
      rw [show raw = visitor (stepSize B) children sh refresh from rfl] at hit
      change visitor _ _ _ _ (((q,writes H.log),(([],_),_)),bits) = _ at hit
      rw [visitor_zero] at hit
      unfold CNFNetwork.SwitchFactor.sourceRead at hit
      exact leaf_reply _ bits js mid ls hit
    · simp [visitRoom,replySize,jobRoom]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor_oai
