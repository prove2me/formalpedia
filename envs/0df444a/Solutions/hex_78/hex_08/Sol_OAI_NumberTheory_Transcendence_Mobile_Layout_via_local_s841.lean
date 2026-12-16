-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.via_local_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:19:16.466031+00:00
-- url     : https://prove2.me/submissions/2b7ad736-6934-4f13-9fd8-6f027008f9e7

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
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
import Mathlib.Data.Real.Basic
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
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_27.hex_05.Def_OAIQ841OZ020
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_bc.hex_3d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Trail_approx_s841
import Theorems.hex_4b.hex_68.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Trail_wear_s841
import Theorems.hex_40.hex_21.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_cap_pos_s841
import Theorems.hex_10.hex_e7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_dye_le_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841
import Theorems.hex_02.hex_75.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_one_le_quota_s841
import Theorems.hex_f6.hex_14.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_precision_room_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

end LowRank
end rank

section near

variable [NormedField K] [Fintype n]

namespace Near

theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

variable {a b c d : ℝ}

variable [NormedField K]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_KroneckerRank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers_1 _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open scoped Kronecker

/-- Matrix rank is multiplicative for Kronecker products over every field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Tensor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor products of approximations

* Exact rank multiplicativity.
* First-order estimates via telescoping. For both binary and finite tensor
  products, relative rank costs (normed by width) add. In the presence of
  small unrestricted-rank errors, require size bounds on one side only.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)
open scoped Kronecker

variable {K : Type*}

section binary

variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}

theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

namespace LowRank

variable [Field K]

theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg

end LowRank

namespace Near

variable [NormedField K]

theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩

theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)

end Near
end binary

/-! ## Supplement: lossless ultrametric estimates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

-- `MvPolynomial.coeff` (exponent before the polynomial) is now in Mathlib.

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

end MvPolynomial
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Control.push_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.twist_id _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.worn_id _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

namespace Layout

variable (e : Layout)

variable {e} {R : Type}

variable (e)

variable {e}

variable [CommRing R]

/-! ### Instantiation and polynomial presentation -/

variable (e)

variable {e}

/-! ### Some basic API -/

lemma signed_mulVec {I J : Type*} [Fintype J] (b : Bool)
    (A : Matrix I J R) (x : J → R) :
    signed b (A *ᵥ x) = A *ᵥ signed b x := by
  cases b <;> simp [mulVec_neg]

namespace Machine

section
omit [CommRing R]

variable (m : e.Machine R) (b : Bool) (i : e.Sector)

lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl
lemma pulsePerm_S : (m.pulsePerm b i).1.S =
    i.1.S + signed b (m.handle false i.2)⁻¹.val := rfl

@[simp] lemma position_pulsePerm :
    m.position false (m.pulsePerm b i) = m.position false i + signed b (m.tagLabel i.1.tag) := by
  simp [position, pulsePerm_u, mulVec_add, signed_mulVec, mulVec_mulVec]

end

end Machine

end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

variable {R S : Type*}

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

variable [Finite σ]

lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le

@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]

lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]

lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

variable {out inp f}

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl

lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

end affine

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Span
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spanning by evaluations

Qualitative interpolation: monomial evaluation vectors span their ambient coordinate
space when the field has enough points. More generally the inputs to evaluation
can vary over large subsets and a principal open can be imposed, with a direct bound
on field size (useful over finite fields).

Also, for any nonempty set of points, vanishing there in degree `≤ d` can be tested
on `#(Mon σ d)` points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {K : Type*} [Field K]

/-- Vanishing on point set proves coefficient vanishing up to degree `d` if and only if
evaluations there span; here is one implication. -/
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])

variable {σ : Type*} [Finite σ] {d : ℕ}

/-- General version of evaluation spanning for grids with an open condition. -/
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp

/-- Evaluation vectors on the complement of `p = 0` span, provided the field has more
than `p.totalDegree + d` elements. -/
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)

/-- Most common evaluation spanning case. -/
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

section Blocks
variable {I J L S U V W : Type}

section
variable [Semiring R]

lemma blk_kronecker (A : Matrix I J R) (B : Matrix V U R) (i j) :
    blk (A ⊗ₖ B) i j = A i j • B := rfl

lemma blk_copied [DecidableEq S] (A : Matrix (I × V) (I × U) R) (i j : S × I) :
    blk (copied A) i j = if i.1 = j.1 then blk A i.2 j.2 else 0 := by
  ext
  by_cases h : i.1 = j.1 <;> simp [blk_apply, copied, h]

variable [DecidableEq S]

lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable [Fintype S] [Fintype V]

lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]

end
end Blocks

variable {e : Layout} [CommRing R]

lemma evalVec_ext {σ I : Type} [Fintype σ] {d : ℕ} [Field K] [Infinite K]
    {A B : Matrix I (Mon σ d) K}
    (h : ∀ x, A *ᵥ evalVec d x = B *ᵥ evalVec d x) : A = B := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on (span_evalVec d)
  rintro _ ⟨x, rfl⟩
  exact h x

lemma point_ext {I : Type} [Field K] [Infinite K] {A B : Matrix I e.MonIdx K}
    (h : ∀ z μ, A *ᵥ point z μ = B *ᵥ point z μ) : A = B := by
  apply evalVec_ext; intro x
  rw [← Sum.elim_comp_inl_inr x]
  exact h _ _

lemma read_point (M : Matrix e.Memory e.B R) (b : e.Memory → R) (z μ) :
    readMat M b *ᵥ point z μ = point z (μ + (M *ᵥ z + b)) := by
  rw [readMat, point, point, affMat_mulVec_evalVec]
  simp [fromBlocks_mulVec, ← Sum.elim_add_add, add_comm, add_left_comm]

lemma write_point (P : Matrix e.B e.B R) (z μ) :
    writeMat P *ᵥ point z μ = point (z + P *ᵥ (μ ∘ Sum.inr)) μ := by
  simp [writeMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec, fromCols_mulVec]

lemma shift_point (b : e.B → R) (z μ) :
    shiftMat b *ᵥ point z μ = point (z + b) μ := by
  simp [shiftMat, point, affMat_mulVec_evalVec, ← Sum.elim_add_add]

lemma Machine.scanM_mulVec (m : e.Machine R) (b a) (z : e.B → R) :
    m.scanM b a *ᵥ z = (e.n * z m.r) • m.ctl.speed b a := by
  funext i
  simp [scanM, mulVec, dotProduct, ite_mul]
  ring

lemma Machine.scan_point (m : e.Machine R) (b a s z μ) :
    m.scanMat b a s *ᵥ point z μ =
      point z (μ + (e.n * z m.r + m.scanCarry b a s) • m.ctl.speed b a) := by
  rw [scanMat, read_point, scanM_mulVec, add_smul]

/-! ## Change of rings -/

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

private theorem reg_apply (f : AGL e.B R) :
    reg f = affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0) := rfl

lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg_apply, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]

lemma reg_linear (g : GL e.B R) :
    reg (AGL.linear g) = registerMat e g.val := by
  simp [reg_apply, registerMat]

namespace Gauge

variable (g h : e.Gauge R)

lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl

end Gauge

section Twist

variable (g h : e.Gauge R) (A : e.FullMat R)

lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]

variable {g h A} {B : e.FullMat R} {t : e.Sector}

lemma MatchAt.twist_eq (hm : MatchAt g h A B t) (s) :
    blk (twist g h A) s (h.perm t) = blk B s (h.perm t) := by
  obtain ⟨s, rfl⟩ := g.perm.surjective s
  rw [blk_twist, hm, mul_assoc, ← _root_.map_mul]
  simp

lemma twist_eq_of_match (hm : ∀ t, MatchAt g h A B t) : twist g h A = B := by
  apply blk_ext; intro s t
  obtain ⟨t, rfl⟩ := h.perm.surjective t
  exact (hm t).twist_eq s

lemma match_routed {P Q : e.Sector → Matrix e.MonIdx e.MonIdx R}
    {p q : Equiv.Perm e.Sector}
    (hp : g.perm (p t) = q (h.perm t))
    (hm : reg (g.aff (p t)) * P t = Q (h.perm t) * reg (h.aff t)) :
    MatchAt g h (routed p P) (routed q Q) t := by
  intro s
  rw [blk_routed, blk_routed, ← hp]
  by_cases hst : s = p t
  · subst s; simpa using hm
  · simp [hst]

end Twist

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

lemma moveGauge_def (D : GL e.B R) :
    moveGauge D = routed 1 (fun _ => reg (AGL.linear D)) := by
  rw [moveGauge, kron_as_routed, reg_linear]

@[simp] lemma moveGauge_one : moveGauge (1 : GL e.B R) = 1 := by
  simp [moveGauge_def, routed_one]

namespace Alignment

variable (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R)
  (g h : GL e.B e.Z)

section
variable {p D g h} {g' : GL e.B e.Z} {m m' : e.Machine R}
    (a : Alignment m m' p D g g' h)
include a

lemma carry (b i s) : m'.scanCarry b i (change p g h true s) = m.scanCarry b i s := by
  have hs : m'.position true (change p g h true s) = g'.val *ᵥ m.position true s := by
    change (m'.handle true (p true s.2)).val *ᵥ (h.val *ᵥ _) = g'.val *ᵥ (_ *ᵥ _)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun x : GL e.B e.Z => x.val *ᵥ _) (a.probe s.2)
  rw [Machine.scanCarry, hs, a.finite_obs]
  rfl

lemma pulse (b s) :
    change p g h false (m.pulsePerm b s) = m'.pulsePerm b (change p g h false s) := by
  let f := (m.handle false s.2)⁻¹
  let q := (m'.handle false (p false s.2))⁻¹
  have h1 : h * f = q * g := by
    unfold f
    rw [mul_inv_eq_iff_eq_mul, mul_assoc]
    exact (inv_mul_eq_iff_eq_mul.mpr (a.base s.2).symm).symm
  have h1' : h.val * f.val = q.val * g.val := congrArg Units.val h1
  refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
  · rw [Machine.pulsePerm_u]
    change h.val *ᵥ (s.1.u + signed b (f.val *ᵥ m.tagLabel s.1.tag)) =
      h.val *ᵥ s.1.u + signed b (q.val *ᵥ m'.tagLabel s.1.tag)
    rw [a.label, signed_mulVec, signed_mulVec, signed_mulVec,
      mulVec_add, mulVec_mulVec, h1', mulVec_mulVec]
  · rw [Machine.pulsePerm_S]
    change h.val * (s.1.S + signed b f.val) * g⁻¹.val =
      h.val * s.1.S * g⁻¹.val + signed b q.val
    cases b <;> simp [mul_add, add_mul, h1']

lemma step_match (v i t) :
    MatchAt (dress p D g h (!v)) (dress p D g h v)
      (m.op (.step v i)) (m'.op (.step v i)) t := by
  intro s
  have h' := congrArg (fun A => blk A s.2 t.2) (a.step v i)
  simp only [Machine.op, blk_copied, aff_dress, perm_dress, change_fst, change_snd,
    EmbeddingLike.apply_eq_iff_eq]
  split
  · rw [moveGauge_def, moveGauge_def] at h'
    rw [show s.2 = (1 : Equiv.Perm e.J) s.2 from rfl, blk_routed_mul, blk_mul_routed] at h'
    exact h'
  · simp

end

lemma exact_op [Field K] [Infinite K]
    {m m' : e.Machine K} {p} {D} {g g' h} (a : Alignment m m' p D g g' h) :
    worn (dress p D g h) m.op = m'.op := by
  funext opcode
  apply twist_eq_of_match; intro t
  cases opcode with
  | step => exact a.step_match _ _ t
  | scan =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec, reg_point,
      Machine.scan_point, a.carry, a.ctl, AGL.act_linear, a.obs]
    rfl
  | pulse b =>
    rw [Machine.op, Machine.op]
    refine match_routed (a.pulse b t) ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec,
      reg_point, shift_point, a.eta, signed_mulVec, AGL.act_linear, mulVec_add]
    rfl
  | write =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, ← mulVec_mulVec, reg_point,
      write_point, a.ctl, Control.push, AGL.act_linear, mulVec_add]

end Alignment

/-- Remarking after archimedean conjugation. -/
lemma remark_op {w : e.WorldData} {σ g} (hr : w.Remarks σ g)
    (z : e.SampleData) {u} (hu : UnitBound u) (v ctl) :
    ∃ (u' : w.Param → ℂ) (G : e.Dress ℂ), UnitBound u' ∧ (∀ b s, (G b).aff s = 1) ∧
      worn G (load w z (conjHom σ) u v ctl).op = (remarked w z σ g u' v ctl).op := by
  obtain ⟨p, ⟨g', h, hb, hp, ho⟩, hr⟩ := hr
  obtain ⟨u', hu', hr⟩ := hr u hu
  refine ⟨u', Alignment.dress p 1 g h, hu', by simp, Alignment.exact_op (g' := g') ?_⟩
  refine ⟨hb, hp, ho, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load, hr]

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace VecSmall

variable {K : Type} [NormedField K] {x y : B → K}

lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le

end VecSmall

namespace GLBound

variable [Fintype B] [DecidableEq B]

variable {K : Type} [NormedField K]

lemma one : GLBound 0 (1 : GL B K) :=
  ⟨MatSmall.one, by rw [inv_one]; exact MatSmall.one⟩

end GLBound

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox

variable {e : Layout}

variable {w : e.WorldData} {R : ℝ}

lemma exists_net {u precision} (hw : w.Valid) (hr : (e.s : ℝ) ≤ R)
    (h : w.LocalAt u R precision) :
    ∃ f : Net w R, ∀ v a,
      Near (e.moveRank e.B e.J) (-precision) (w.atPlace refHom u v a) (f.move v a) := by
  obtain ⟨F, hf, hu⟩ := h
  choose U hU hn using hu
  exact ⟨⟨F, U, hr, hf, hw, hU⟩, hn⟩

namespace Gauge.Tame
variable {K : Type} [NormedField K] {g h : e.Gauge K} {r q : ℝ}

lemma of_linear (D : e.Sector → GL e.B K) (hb : ∀ s, GLBound r (D s))
    (ha : ∀ s, g.aff s = AGL.linear (D s)) : g.Tame r where
  linear s := by rw [ha]; exact hb s
  offset s := by rw [ha]; exact VecSmall.zero
  offsetInv s := by rw [ha, ← _root_.map_inv]; exact VecSmall.zero

end Gauge.Tame

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma copied_kron [DecidableEq S] (A : Matrix (I × V) (I × U) K) :
    copied A =
      ((1 : Matrix S S K) ⊗ₖ A).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  ext; simp [copied, Matrix.one_apply, ite_mul]

variable [DecidableEq S]

lemma near_copied [Fintype S] [Fintype I] [Fintype U] [Fintype V]
    {A B : Matrix (I × V) (I × U) K}
    (h : Near a b A B) : Near (Fintype.card S * a) b (copied (S := S) A) (copied B) := by
  rw [copied_kron, copied_kron, ← zero_add b]
  exact (h.kronecker_left MatSmall.one).submatrix _ _

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

lemma small_sub_routed (p : Equiv.Perm S) {A B : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i - B i)) : MatSmall a (routed p A - routed p B) := by
  convert small_routed p h using 1
  all_goals try with_reducible_and_instances rfl
  ext i j; by_cases h : i.1 = p j.1 <;> simp [routed, h]

end Blocks

/-! ## Size -/

/-! ## Perturbations -/

lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity

lemma dust_eq (e : Layout) :
    e.dust = Fintype.card e.Slot * (e.moveRank e.B e.J) := by
  rw [dust, Config.moveRank]
  change _ = _ * (_ * (Fintype.card (e.J × e.MonIdx) : ℝ))
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

namespace Machine
variable {p : ℝ}

lemma approx_of_shift
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hs : ∀ s v, MatSmall (-p) (shiftMat (signed v (m.η s)) - shiftMat (signed v (m'.η s)))) :
    Approx e.dust p m m' := by
  cases m; cases m'
  dsimp only at hl hh hr hc
  subst_vars
  intro o
  cases o with
  | step =>
    rw [op, op, dust_eq]
    exact near_copied (hm _ _)
  | write => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | scan => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | pulse =>
    rw [op, op]
    refine (small_sub_routed _ ?_).near.mono e.dust_nonneg le_rfl
    exact fun _ => hs _ _

lemma approx_move
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl) (he : m.η = m'.η)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i)) :
    Approx e.dust p m m' :=
  approx_of_shift hl hh hr hc hm fun s v => by rw [he, sub_self]; exact MatSmall.zero

end Machine

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

variable [CharZero K]

namespace Trail

lemma align (h : Trail G t R r p m') {g : e.Dress K}
    (he : worn g m.op = m'.op) (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) :
    Trail G t R r p' m :=
  h.wear_s841 hg ha (fun _ => by rw [he, sub_self]; exact LowRank.zero) (add_zero _).le hp

end Trail

/-! ## Whole gate operations -/

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

namespace Tray

variable (v : e.Tray)

lemma find_net (hw : w.Valid) (hr : (e.s : ℝ) ≤ R) (h : w.LocalAt u R p) :
    ∃ f : Net w R, ∀ (v : e.Tray) ctl,
      Machine.Approx e.dust p (v.actual w ctl u) (v.localized f ctl) := by
  obtain ⟨f,hf⟩ := exists_net hw hr h
  exact ⟨f, fun _ _ => Machine.approx_move rfl rfl rfl rfl rfl hf⟩

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_pos : 0 < e.quota := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))).1 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) h))))))) ((by decide +kernel))))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

variable {σ : GQ} {g : GL e.B e.Z}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Remark exactly, then enter the localization. -/
lemma via_local_s841_oai (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (cont : ∀ y, UnitBound y →
      let v := marked z σ g y
      (∀ i, VecSmall (e.k * e.ℓ) (v.η i)) →
      ∀ ctl u (f : Net w e.frameBound),
      (∀ v' : e.Tray, Machine.Approx e.dust (e.stepPrec w.H) (v'.actual w ctl u) (v'.localized f ctl)) →
      Trail G t r (3*e.dust) (e.stepPrec w.H - 5*e.quota) (v.localized f ctl)) :
    LocalStep G w z t r (conjHom σ) := by
  intro u y hu hy hb ctl
  obtain ⟨u',_,hu',ha,he⟩ := remark_op hr z hu y ctl
  have hloc : w.LocalAt u' e.frameBound (e.stepPrec w.H) := hl _ hu'
  obtain ⟨f,hf⟩ := Tray.find_net hw (by 
                                          exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) fun (h : Not (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200)))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (Nat.add (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 19899)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))) (Nat.add (Nat.add (Nat.mul (nat_lit 200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (Nat.mul (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (Nat.mul (Nat.succ (nat_lit 198))
    (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 19899)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))) (Nat.add (Nat.add (Nat.mul (nat_lit 200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (Nat.mul (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))
    (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 19899)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (nat_lit 1)))))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s
    (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real
    (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200)))) h) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))).1 (@OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s
    (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.mul (Nat.succ (nat_lit 19899)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1)))) (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat
    (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1))) Bool.true (nat_lit 19899) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat
    (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) Bool.false (nat_lit 198) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.add (Nat.mul (nat_lit 200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (Nat.mul (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))
    (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (Nat.mul (nat_lit 200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s
    (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))) ((by decide +kernel))).2.2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.mul (Nat.succ (nat_lit 198)) (Nat.add (Nat.mul (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (Nat.mul
    (Nat.succ (nat_lit 198)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.add (Nat.mul (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (nat_lit 1)))))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) Bool.false (nat_lit 198) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (Nat.mul (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (nat_lit 1)) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))
    (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996)
    (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841
    (nat_lit 100))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))))) Bool.false (nat_lit 198) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100)
    (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81996) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false
    (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81996) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81996))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))).1)))))) ((by decide +kernel))))) hloc
  have ht := cont y hy hb ctl u' f (fun v => hf v ctl)
  have ht' : Trail G t r (4*e.dust) (e.stepPrec w.H - 6*e.quota)
      (remarked w z σ g u' y ctl) := by
    refine ht.approx_s841 (hf (marked z σ g y) ctl) ?_ ?_ ?_ <;> linarith only [e.one_le_quota_s841]
  refine ht'.align he (a := 0) ?_ le_rfl ?_
  · intro b
    exact Gauge.Tame.of_linear (fun _ => 1) (fun _ => GLBound.one) (fun s => by simp [ha])
  · linarith only [e.dye_le_s841 e.cap_pos_s841.le, precision_room_s841 hw, e.quota_pos]

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.via_local_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.via_local_s841_oai
