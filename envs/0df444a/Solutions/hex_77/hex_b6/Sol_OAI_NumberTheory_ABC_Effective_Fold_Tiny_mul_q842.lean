-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Tiny.mul_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:21:02.086134+00:00
-- url     : https://prove2.me/submissions/2c935316-5f18-4f7a-a77d-7d9219598365

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section
-- module Solutions.OAIQ842AE.ABC_Transport_BoxDilation
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carnot dilation and growth

To estimate relative displacements in a mask box, we will apply the
group's dilation with parameter `exp (-L)`. Then ordinary matrix
product estimates suffice. We need one stronger estimate for products
of many matrices (up to the word length), supplied by
`entry_norm_prod_le`: unitriangular products have polynomial,
not exponential, growth in the number of factors and their norms.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Matrix (BlockUnitriangular )

open Decoder OAI.LinearAlgebra Real

variable {s : ℕ}

variable {A B : RM s} {E F : ℝ}

theorem Bound.mul (h : Bound A E) (h' : Bound B F) :
    Bound (A * B) (s + E + F) := by
  intro i j
  calc
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (s + 1), exp E * exp F :=
      Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one, add_assoc, exp_add, exp_add]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)

open scoped Pointwise

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_SmallMasks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiny masks for folding

* Basic facts on reduction of masks.
* Integer residue mod ℓ^s ≤ exp X²
* Bounds on hub-scale boxes and reduced masks.

The notations here help keep the folding construction separate from
the proof of the bridge.
-/

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

variable {s : ℕ} {x y : G s ℤ} {W V : ℝ}

lemma Tiny.mul_q842_oai (hx : Tiny V x) (hy : Tiny W y) : Tiny (s + V + W) (x * y) := by
  change BoxAux.Bound (Unitriangular.map (Int.castRingHom ℝ) (x * y)).toMatrix (s + V + W)
  rw [map_mul, Unitriangular.toMatrix_mul]
  apply BoxAux.Bound.mul hx hy

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Tiny.mul_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Tiny.mul_q842_oai
