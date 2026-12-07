-- Prove2me | solution 1 for OAI.Computability.BorderVNP.ProvedStretch.paidIdentityStretch_prime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-06T23:13:25.227795+00:00
-- url     : https://prove2.me/submissions/d5655919-1272-4388-87a0-84da6acef4db
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000
import Theorems.hex_6e.hex_8a.Thm_OAI_Computability_BorderVNP_ProvedStretch_hasProfileShortening_iff_paid
import Theorems.hex_d3.hex_05.Thm_OAI_Computability_BorderVNP_ProvedStretch_paidIdentityStretch_prime_exclusion
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace ProvedStretch

open Crossing Filter VPVNP MvPolynomial

variable {σ K : Type*} [Field K]

/-- The defining property of the least degree-component border size. -/
theorem borderSize_spec (d : ℕ) (p : MvPolynomial σ K) :
    BorderApprox d (borderSize d p) p := by
  classical
  exact Nat.find_spec (show ∃ s, BorderApprox d s p from ⟨_, borderApprox_circuitSize d p⟩)

/-- Membership in the size-`s` approximation set is exactly the comparison with the
least size. -/
theorem borderSize_le_iff {d s : ℕ} {p : MvPolynomial σ K} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  have hex : ∃ t, BorderApprox d t p := ⟨_, borderApprox_circuitSize d p⟩
  constructor
  · intro h
    obtain ⟨m, hm, hb⟩ := (Nat.find_le_iff hex s).mp h
    exact geometricApprox_mono hb hm
  · intro h
    exact (Nat.find_le_iff hex s).mpr ⟨s, le_rfl, h⟩

/-- Ruling out the floored candidate circuit at every sufficiently large length gives
the stretch theorem's real-valued inequality for those lengths. -/
theorem stretch_bound_of_exclusion (F : Type*) [Field F] (ε : ℝ)
    (excluded : ∀ᶠ n : ℕ in atTop,
      ¬ BorderApprox n ⌊(2 : ℝ)^((n : ℝ)^ε)⌋₊ (map (Int.castRingHom F) (Pstar n))) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
      borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  filter_upwards [excluded] with n h
  by_contra! hsmall
  exact h (borderSize_le_iff.mp (Nat.le_floor hsmall.le))

end ProvedStretch

end BorderVNP
end Computability
end OAI

open OAI.Computability.BorderVNP OAI.Computability.BorderVNP.Crossing
  OAI.Computability.BorderVNP.ProvedStretch Filter MvPolynomial

theorem solution (p : ℕ) [Fact p.Prime] :
    ∀ D ≥ 2, ∀ m > 0, Nonempty (PaidIdentity (AlgebraicClosure (ZMod p)) D m) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
        borderSize n (map (Int.castRingHom (AlgebraicClosure (ZMod p))) (Pstar n)) := by
  intro D hD m hm hpaid
  have hshort : HasProfileShortening (AlgebraicClosure (ZMod p)) :=
    (hasProfileShortening_iff_paid _).mpr ⟨D, hD, m, hm, hpaid⟩
  obtain ⟨ε, hε, hexcluded⟩ := paidIdentityStretch_prime_exclusion p hshort
  exact ⟨ε, hε, stretch_bound_of_exclusion (AlgebraicClosure (ZMod p)) ε hexcluded⟩
