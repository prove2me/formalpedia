-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.expands_rectified
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:14.791554+00:00
-- url     : https://prove2.me/submissions/b4511191-4182-41f2-966d-1b80f0e09e3d

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_b1.hex_9e.Def_OAIQ840LP010

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Actions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Compiler.Kernel.size_transpose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actions on rows, path expansions

The two criteria compose: good behavior reads evaluation rows across
a chain of gates; terminal behavior uses products of kernels.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker

variable {S B U V T : Type}

/-! ## Moves and play -/

/-! ## Monomial exponents -/

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

variable {W : S → B → ℂ} {K : Kernel B V U}

namespace Kernel

theorem LowDeg.mono {n m : ℕ} (h : K.LowDeg n) (le : n ≤ m) : K.LowDeg m :=
  fun t v u => (h t v u).trans le

theorem LowDeg.mul [Fintype U] {L : Kernel B U T} {m n : ℕ}
    (h : K.LowDeg m) (g : L.LowDeg n) :
    (K.mul L).LowDeg (m+n) := by
  rintro ⟨t, s⟩ v u
  change ((K.ker t * L.ker s) v u).totalDegree ≤ m+n
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
  exact fun i _ => (MvPolynomial.totalDegree_mul ..).trans
    (Nat.add_le_add (h t v i) (g s i u))

theorem constant_lowDeg (B : Type) (M : Matrix V U ℂ) :
    (constant B M).LowDeg 0 := by
  intro _ i j
  exact le_of_eq (MvPolynomial.totalDegree_C _)

end Kernel

namespace Expands
variable {A : Matrix (S × V) (S × U) ℂ}

theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) ℂ} {L : Kernel B U T}
    (h : Expands W K A) (g : Expands W L D) :
    Expands W (K.mul L) (A * D) := by
  obtain ⟨a, ra, ha⟩ := h
  obtain ⟨d, rd, hd⟩ := g
  refine ⟨fun t => a t.1 * d t.2, ?_, ?_⟩
  · rintro ⟨t, s⟩ i j h
    change (a t * d s) i j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ra t i l (left_ne_zero_of_mul h)).trans
      (rd s l j (right_ne_zero_of_mul h))
  intro i j v u
  change _ = ∑ t : K.Tag × L.Tag, (a t.1 * d t.2) i j *
    MvPolynomial.eval (W i) ((K.ker t.1 * L.ker t.2) v u)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ha, hd, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul_sum]
  -- left: l y t s; right: (t,s) l y. swap l, y through (t,s)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
  by_cases e : a t i l = 0
  · simp only [e, zero_mul]
  · rw [← ra t i l e]
    ring

theorem single (p : Matrix V U (MvPolynomial B ℂ)) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j)
    (eq : ∀ i j v u, A (i, v) (j, u) = a i j * MvPolynomial.eval (W i) (p v u)) :
    Expands W (Kernel.single p) A := by
  refine ⟨fun _ => a, fun _ => ha, fun i j v u => ?_⟩
  rw [eq]
  change _ = ∑ _ : Unit, a i j * MvPolynomial.eval (W i) (p v u)
  simp

theorem kron (M : Matrix V U ℂ) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j) :
    Expands W (Kernel.constant B M) (a ⊗ₖ M) :=
  single _ a ha (by simp [Matrix.kroneckerMap_apply])

end Expands

/-! ## Kernel chains -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiler interface

A version of the polynomial good and terminal operations, for the
single-gate version of the sensor principle. Criteria involve ordinary
finite samples: separation is measured by an interpolation bound;
packing by a plane covering bound. No regularity assumption on the
samples (in particular, no terminal packing grids) is needed.

Use `Strategy` like a `Game`; it suffices that terminal and good
witnesses appear in any state/memory dimensions. To absorb low-rank
corrections: see `Game.defeated.near`. Terminal witnesses themselves
allow no error; to pay for tiny perturbations one may of course
propagate them back to the stopping node that charges precision.

Additional API for `Game`, with transparent `lost` (input is just a
matrix; ports inferred).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Compiler

open MumfordTate.L (layout)

/-! ## Orientation helper -/

theorem Expands.transpose {S D V U : Type} {W : S → D → ℂ}
    {A : Matrix (S × V) (S × U) ℂ} {K : Kernel D V U}
    (h : Expands W K A) : Expands W K.transpose A.transpose := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨fun t => (a t).transpose, fun t i j n => (ha t j i n).symm, fun i j u v => ?_⟩
  change A (j,v) (i,u) = ∑ t, a t j i * MvPolynomial.eval (W i) (K.ker t v u)
  rw [he]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : a t j i = 0
  · simp only [e, zero_mul]
  · rw [ha t j i e]

theorem Kernel.LowDeg.transpose {D V U : Type} {K : Kernel D V U} {n : ℕ}
    (h : K.LowDeg n) : K.transpose.LowDeg n :=
  fun t u v => h t v u

end Compiler
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

variable {e R}

variable {K : Type} {r a : ℝ}

lemma expands_rectified_oai {W : e.Sector → e.B → ℂ} {A : e.FullMat ℂ} {κ d}
    (h : Expands W κ A) (hd : κ.LowDeg d) :
    ∃ κ', Expands W κ' (rectified A)ᵀ ∧ κ'.LowDeg d ∧ κ'.size = κ.size := by
  have hw (i j : e.Sector) (hn : (1 : Matrix _ _ ℂ) i j ≠ 0) : W i = W j := by
    simp [Matrix.one_apply] at hn
    exact congrArg W hn
  refine ⟨_, (((Expands.kron _ _ hw).mul h).mul (Expands.kron _ _ hw)).transpose,
    (((Kernel.constant_lowDeg _ _).mul hd).mul (Kernel.constant_lowDeg _ _)).transpose.mono
      (by simp), by simp⟩

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.expands_rectified_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.expands_rectified_oai
