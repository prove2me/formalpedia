-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:34:34.262557+00:00
-- url     : https://prove2.me/submissions/d120f710-61ef-4887-aca2-7529ded52d16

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
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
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
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_01.hex_87.Def_OAIQ841OZ010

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
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Actions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

namespace Plays
variable {R : Type} [Semiring R] [Fintype V]
variable {A : Matrix (S × V) (S × U) R}
  {i j : S} {x : V → R} {y : U → R}

theorem coeff [DecidableEq S] (h : Plays A i x j y) (k : S) (u : U) :
    ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0 := by
  by_cases e : j = k <;> simpa only [e, ite_true, if_true, ite_false, if_false] using h k u

end Plays

/-! ## Monomial exponents -/

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

/-! ## Kernel chains -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)

/-! ## Additional lemmas -/
open MvPolynomial

@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)

theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}

variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}

theorem isClosed_defeated [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    IsClosed {M : Gate p K | G.defeated t r M} := by
  have hc : Continuous (Gate.asFn : Gate p K → _) :=
    continuous_pi fun _ => continuous_id.matrix_elem _ _
  convert (isClosed_zcl (Gate.asFn '' {M : Gate p K | G.defeated t r M})).preimage hc
  ext M
  exact ⟨fun h => subset_zcl _ ⟨M,h,rfl⟩, G.of_mem_zcl⟩

section
variable {G}

theorem defeated.mono (h : G.defeated t' r' M) (ht : t ≤ t') (hr : r ≤ r') :
    G.defeated t r M :=
  G.mono ht hr h

theorem defeated.restrict (h : G.defeated t r M) (g : Restr p q K) :
    G.defeated t r (g.act M) :=
  G.restrict g h

theorem defeated.add_rank (h : G.defeated t r' M) (hx : LowRank d X) (hr : r + d ≤ r') :
    G.defeated t r (M + X) :=
  G.add_rank (h.mono le_rfl hr) hx

/-- Absorb a low-rank error into the defeated gate. -/
theorem defeated.near {F : Type} [NormedField F] [CharZero F] {a : ℝ}
    {A B : Gate p F} (h : G.defeated t r' B) (he : Near d a A B) (hr : r + d ≤ r') :
    ∃ C : Gate p F, G.defeated t r C ∧ MatSmall a (A - C) := by
  rcases he with ⟨Y,hY,hS⟩
  exact ⟨_, h.add_rank hY hr, by rwa [← sub_sub]⟩

end

open MvPolynomial

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

namespace Tensor.Sensor.Game

variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}

namespace lost

theorem transform (h : G.lost t r M)
    (c : Matrix C' C K) (b : Matrix B' B K)
    (a : Matrix A A' K) (w : Matrix W W' K) :
    G.lost t r ((c ⊗ₖ b) * M * (a ⊗ₖ w)) :=
  defeated.restrict (q := ⟨A',W',C',B'⟩) h ⟨a,w,c,b⟩

theorem submatrix (h : G.lost t r M)
    (c : C' → C) (b : B' → B) (a : A' → A) (w : W' → W) :
    G.lost t r (M.submatrix (Prod.map c b) (Prod.map a w)) := by
  classical
  convert transform h
    (Matrix.of fun i j => if c i = j then 1 else 0)
    (Matrix.of fun i j => if b i = j then 1 else 0)
    (Matrix.of fun i j => if a j = i then 1 else 0)
    (Matrix.of fun i j => if w j = i then 1 else 0) using 1
  all_goals try with_reducible_and_instances rfl
  ext
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Prod.map, mul_ite, ite_mul]

theorem near {F : Type} [NormedField F] [CharZero F] {d a r' : ℝ}
    {X Y : Matrix (C × B) (A × W) F}
    (h : G.lost t r Y) (he : Near d a X Y) (hr : r' + d ≤ r) :
    ∃ Z, G.lost t r' Z ∧ MatSmall a (X - Z) :=
  defeated.near h he hr

end lost
end Tensor.Sensor.Game

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))

theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)

end LowRank
end rank

section near

variable [NormedField K] [Fintype n]

namespace Near

@[symm]
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Idle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Permanent idle copies

Lift a Sensor game on *inflated* gates to a game on ordinary gates,
identifying a gate with that gate carrying an extra idle wire (i.e.,
stacked copies). Rank tolerance scales accordingly. This allows a
permanent catalyst of idle copies throughout all good-node and
terminal-node tests, invisible in the interface. Useful because a
packing grid in a terminal node may be bootstrapped out of such copies
without changing the precision hypotheses.

We also prove that to contradict the good-node condition for the inflated
gate it suffices to reach a target defined without these copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Idle

open Tensor.Sensor MatrixApprox
open scoped Kronecker

variable (D : Type) [Fintype D] [DecidableEq D]
variable {p q : Ports} {K K' : Type} {L cost : ℝ}

theorem defeated (G : Game L cost) {t r : ℝ} [Field K] [CharZero K] (M : Gate p K) :
    (game D G).defeated t r M ↔ G.defeated t (Fintype.card D * r) (inflate D M) := Iff.rfl

theorem split_ideal (s : Target) [Zero K] [One K] :
    (target D s).ideal K = (inflate D (s.ideal K)).submatrix
      (Prod.map (split D s) id) (Prod.map (split D s) id) := by
  ext ⟨⟨⟨d',i'⟩,w',y'⟩,z,h'⟩ ⟨⟨⟨d,i⟩,w,h⟩,x,y⟩
  simp only [Target.ideal, target, ports, Target.ports, Matrix.of_apply, inflate,
    Matrix.submatrix_apply, stack_apply, Prod.map, split, Equiv.prodAssoc_apply, id_eq]
  split_ifs with h₁ h₂ h₃ h₂ h₃ <;> try rfl
  · cases h₁; exact (h₃ rfl).elim
  · cases h₁; exact (h₂ rfl).elim
  · cases h₃; cases h₂; exact (h₁ rfl).elim

theorem good {s : Target} (G : Defender (target D s)) {M : Gate s.ports ℂ}
    (h : (game D G.toGame).defeated 0 0 M)
    (he : MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ)) : False := by
  let f := Prod.map (split D s) (@id s.ports.B)
  let g := Prod.map (split D s) (@id s.ports.W)
  apply G.good (M := (inflate D M).submatrix f g)
  · rw [defeated, mul_zero] at h
    exact Game.lost.submatrix h (split D s) id (split D s) id
  · have e := small D he
    rw [sub] at e
    rw [split_ideal]
    exact fun i j => e (f i) (g j)

end Idle

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Numeric
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters and bit costs for the Sensor target
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor Real
open Fintype (card)

variable (s : Setup)

theorem cardI : (card s.sensor.I : ℝ) = (s.k : ℝ)^s.b * card s.I := by
  simp [sensor, Idle.target, raw, Extra]

theorem cardX : (card s.sensor.X : ℝ) = (s.k : ℝ)^s.b := by
  simp [sensor, Idle.target, raw, XGrid, b]

theorem cardY : (card s.sensor.Y : ℝ) = (s.k : ℝ)^s.h := by
  simp [sensor, Idle.target, raw, YGrid, h]

theorem cardZ : (card s.sensor.Z : ℝ) = (2*(s.k : ℝ))^s.b := by
  simp [sensor, Idle.target, raw, ZGrid, b]

theorem bitX : s.sensor.bitX = s.b * s.bits := by
  rw [Target.bitX, s.cardX, logb_pow]
  rfl

theorem bitY : s.sensor.bitY = s.h * s.bits := by
  rw [Target.bitY, s.cardY, logb_pow]
  rfl

private theorem log2_low : 1/2 ≤ log 2 := by
  have := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at this
  linarith

private theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

private theorem log2_high : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)]

private theorem logb_high {x : ℝ} (hx : 0 ≤ log x) : logb 2 x ≤ 2 * log x := by
  rw [logb, div_le_iff₀ log2_pos]
  nlinarith [log2_low]

private theorem rate (w : ℝ) : (2 : ℝ) ^ (w * s.bits) = exp (w * log s.k) := by
  rw [rpow_def_of_pos (by norm_num), bits, logb]
  congr 1
  field_simp [log2_pos.ne']

namespace Valid

variable {s} (v : s.Valid)
include v

theorem slack100 : 100 ≤ s.Λ := by
  have hb : (0 : ℝ) ≤ s.b := by positivity
  have hh : (0 : ℝ) ≤ s.h := by positivity
  linarith [v.slack]

theorem slack1 : 1 ≤ s.Λ := (by norm_num : (1 : ℝ) ≤ 100).trans v.slack100

theorem slack0 : 0 < s.Λ := zero_lt_one.trans_le v.slack1

theorem slack_sum : (s.b : ℝ) + s.h ≤ s.Λ := by linarith [v.slack]

theorem slack_b : (s.b : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_right (by positivity)).trans v.slack_sum

theorem slack_h : (s.h : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_left (by positivity)).trans v.slack_sum

theorem rise {n : ℕ} (hn : 1 ≤ n) : s.Λ ≤ s.Λ^n := by
  simpa using pow_le_pow_right₀ v.slack1 hn

theorem square_big : 10000 ≤ s.Λ^2 := by nlinarith [v.slack100]

theorem log_low {n : ℕ} (hn : n ≤ 100) : s.Λ^n ≤ log s.k :=
  (pow_le_pow_right₀ v.slack1 hn).trans v.size

theorem log_slack : s.Λ ≤ log s.k := (v.rise (by decide)).trans v.size

theorem log_pos : 0 < log s.k := v.slack0.trans_le v.log_slack

theorem k_one : (1 : ℝ) ≤ s.k :=
  (lt_of_not_ge fun e => v.log_pos.not_ge (log_nonpos (by positivity) e)).le

theorem k_pos : (0 : ℝ) < s.k := zero_lt_one.trans_le v.k_one

theorem k_nat : 0 < s.k := by exact_mod_cast v.k_pos

theorem k_log : log s.k ≤ (s.k : ℝ) :=
  (log_le_sub_one_of_pos v.k_pos).trans (sub_le_self _ zero_le_one)

theorem k_slack : s.Λ ≤ s.k := v.log_slack.trans v.k_log

theorem idle_one : (1 : ℝ) ≤ card s.I := by
  let := v.idle
  exact_mod_cast (Fintype.card_pos (α := s.I))

theorem idle_pos : (0 : ℝ) < card s.I := zero_lt_one.trans_le v.idle_one

theorem L_pow {n : ℕ} (hn : n ≤ s.b + 1) : (s.k : ℝ)^n ≤ s.L := by
  apply (pow_le_pow_right₀ v.k_one hn).trans
  apply le_trans _ v.length
  have kp := pow_nonneg v.k_pos.le (s.b+1)
  linarith [log_nonneg v.idle_one]

theorem L_sq : (s.k : ℝ)^2 ≤ s.L :=
  v.L_pow (by have := v.pos; omega)

theorem L_k : (s.k : ℝ) ≤ s.L := by
  simpa using (v.L_pow (n := 1) (by omega))

theorem L_pos : 0 < s.L := v.k_pos.trans_le v.L_k

theorem log_bits : log s.k ≤ s.bits := by
  rw [bits, logb, le_div_iff₀ log2_pos]
  exact mul_le_of_le_one_right v.log_pos.le log2_high

theorem bits_pos : 0 < s.bits := v.log_pos.trans_le v.log_bits

theorem bitI : s.sensor.bitI = s.b * s.bits + logb 2 (card s.I) := by
  rw [Target.bitI, s.cardI, logb_mul (pow_ne_zero _ v.k_pos.ne') v.idle_pos.ne', logb_pow]
  rfl

theorem bitZ : s.sensor.bitZ = s.b + s.sensor.bitX := by
  have log2 : logb 2 2 = 1 := div_self log2_pos.ne'
  rw [Target.bitZ, s.cardZ, logb_pow, logb_mul (by norm_num) v.k_pos.ne',
    log2, mul_add, mul_one, s.bitX]
  rfl

theorem gamma_pos : 0 < s.sensor.γ :=
  div_pos (pow_pos v.slack0 _) v.bits_pos

theorem state : s.sensor.N ≤ s.sensor.L := by
  rw [Target.N, Target.M, v.bitI, s.bitX, s.bitY, ← add_mul]
  have hid := log_nonneg v.idle_one
  have I := logb_high hid
  have bits := v.bits_pos
  have sq := pow_le_pow_right₀ v.k_one (show 2 ≤ s.b + 1 by have := v.pos; omega)
  have B : s.Λ * s.bits ≤ 2 * (s.k : ℝ)^2 := calc
    _ ≤ (s.k : ℝ) * (2 * (s.k : ℝ)) :=
      mul_le_mul v.k_slack
        ((logb_high v.log_pos.le).trans (by gcongr; exact v.k_log))
        bits.le v.k_pos.le
    _ = _ := by ring
  change _ ≤ s.L
  linarith [mul_le_mul_of_nonneg_right v.slack_sum bits.le,
    mul_le_mul_of_nonneg_right v.slack_b bits.le, v.length, sq_nonneg (s.k : ℝ)]

theorem gap : 1000 * s.sensor.C ≤
    s.sensor.γ * (s.sensor.bitX + 2 * s.sensor.bitY - s.sensor.ν - 2 * s.sensor.τ) := by
  rw [s.bitX, s.bitY]
  have f := v.slack0
  have b := v.bits_pos
  simp only
  have cube : 4000 ≤ s.Λ^3 := calc
    _ ≤ s.Λ^2 := le_trans (by norm_num) v.square_big
    _ ≤ _ := pow_le_pow_right₀ v.slack1 (by decide)
  calc
    _ ≤ s.Λ^3 / 4 * s.Λ^4 := by gcongr; linarith
    _ = _ := by field_simp <;> ring

theorem excess : s.sensor.γ * s.sensor.M ≤ s.sensor.R := by
  have b := v.bits_pos
  rw [Target.M, s.bitX, s.bitY, ← add_mul]
  simp only [R]
  calc
    _ = s.Λ^8 * ((s.b : ℝ) + s.h) := by field_simp
    _ ≤ s.Λ^8 * s.Λ^2 :=
      mul_le_mul_of_nonneg_left (v.slack_sum.trans (v.rise (by decide)))
        (pow_nonneg v.slack0.le _)
    _ = _ := by ring

theorem valid_sensor : s.sensor.Valid where
  idle := by
    have : (0 : ℝ) < card s.sensor.I := by
      rw [s.cardI]
      exact mul_pos (pow_pos v.k_pos _) v.idle_pos
    exact Fintype.card_pos_iff.mp (by exact_mod_cast this)
  read := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  swap := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  inj_left w x y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_right_cancel (m := (w i).val) h)
  inj_right x w y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_left_cancel (n := (x i).val) h)
  expansion := by
    rw [v.bitZ, add_comm]
    exact add_le_add le_rfl (v.slack_b.trans (v.rise (n := 4) (by decide)))
  slope_pos := v.gamma_pos
  slope := by
    rw [show s.sensor.γ = _ / s.bits from rfl, div_le_iff₀ v.bits_pos]
    have low := (v.log_low (n := 9) (by decide)).trans v.log_bits
    have nn := pow_nonneg v.slack0.le 8
    linarith [mul_le_mul_of_nonneg_right v.slack100 nn]
  cells := by
    have hb : (1 : ℝ) ≤ s.b := by exact_mod_cast v.pos
    change 0 ≤ (_ - _) * s.bits
    exact mul_nonneg (by linarith [inv_le_one_of_one_le₀ v.slack1]) v.bits_pos.le
  slants := by
    have := v.slack0
    have := v.bits_pos
    change 0 ≤ (_ + _) * s.bits
    positivity
  slack := by
    change 10 ≤ s.Λ^4
    linarith [v.slack100, v.rise (n := 4) (by decide)]
  gap := v.gap
  slack_le := pow_le_pow_right₀ v.slack1 (by decide : 4 ≤ 10)
  excess := v.excess
  excess_le := (v.log_low (n := 10) (by decide)).trans (v.k_log.trans v.L_k)
  state := v.state
  catalyst := by
    rw [s.cardX]
    exact v.L_pow (by omega)

theorem M_eq : (2 : ℝ)^s.sensor.M = (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.M, rpow_add (by norm_num), Target.bitX, Target.bitY, s.cardX, s.cardY,
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _),
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _), pow_add]

theorem N_eq : (2 : ℝ)^s.sensor.N =
    (s.k : ℝ)^s.b * card s.I * (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.N, rpow_add (by norm_num), Target.bitI, s.cardI, v.M_eq,
    rpow_logb (by norm_num) (by norm_num) (mul_pos (pow_pos v.k_pos _) v.idle_pos)]

theorem budget_sensor :
    card s.Extra * s.budget ≤ s.sensor.rankBudget := by
  have loss : exp (-(s.Λ^12)) ≤ (2 : ℝ)^(-(1000*s.sensor.R)) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp, mul_neg, neg_le_neg_iff]
    change log 2 * (1000 * s.Λ^10) ≤ s.Λ^12
    rw [← mul_assoc, show s.Λ^12 = s.Λ^2 * s.Λ^10 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [log2_high, v.square_big])
      (pow_nonneg v.slack0.le _)
  rw [budget, Target.rankBudget, sub_eq_add_neg, rpow_add (by norm_num),
    rpow_add (by norm_num), v.N_eq, v.M_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left loss (by positivity))
  simp only [Extra, Fintype.card_fin, Nat.cast_pow, two_mul, pow_add]
  apply le_of_eq
  ring

/-! ## Terminal costs -/

private theorem pad {n : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (d : ℕ) (hd : d ≤ s.b) :
    ((s.k : ℝ) + n)^d ≤ exp (2*s.Λ^2) * (s.k : ℝ)^d := by
  have sum : (s.k : ℝ) + n ≤ exp (2*s.Λ) * s.k := by
    calc
      _ ≤ (1 + exp s.Λ) * s.k := by linarith
      _ ≤ _ := by
        rw [two_mul, exp_add]
        have h : 2 ≤ exp s.Λ := by linarith [v.slack1, add_one_le_exp s.Λ]
        exact mul_le_mul_of_nonneg_right (by nlinarith) v.k_pos.le
  refine (pow_le_pow_left₀ (by positivity) sum _).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  have : (d : ℝ) ≤ s.Λ := (Nat.cast_le.mpr hd).trans v.slack_b
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by nlinarith [v.slack0]))
    (by positivity)

private theorem reserve : 100*s.Λ^2 ≤ s.Λ⁻¹ * log s.k := by
  rw [← div_eq_inv_mul, le_div_iff₀ v.slack0]
  have low := v.log_low (n := 4) (by decide)
  linarith [mul_le_mul_of_nonneg_right v.slack100 (pow_nonneg v.slack0.le 3)]

theorem count {n d : ℕ} {g : ℝ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b)
    (hg₀ : 0 ≤ g)
    (hg : g * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)) :
    g * ((s.k : ℝ) + n)^d ≤ (2 : ℝ)^s.sensor.ν := by
  refine (mul_le_mul_of_nonneg_left (v.pad hn d hd) hg₀).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans ?_
  rw [← exp_add, show s.sensor.ν = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.square_big]

private theorem double : 2 * exp s.Λ ≤ exp (2*s.Λ) := by
  rw [two_mul s.Λ, exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith [v.slack1, add_one_le_exp s.Λ]) (exp_pos _).le

theorem slant : 2 * exp s.Λ * (s.k : ℝ)^s.h ≤ (2 : ℝ)^s.sensor.τ := by
  refine (mul_le_mul_of_nonneg_right v.double (by positivity)).trans ?_
  conv_lhs => rhs; rw [← exp_log v.k_pos, ← exp_nat_mul]
  rw [← exp_add, show s.sensor.τ = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.rise (n := 2) (by decide), v.slack0]

/-- Mass bound using actual slant, not its budget. -/
theorem mass {n d : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b) :
    ((s.k : ℝ)+n)^d *
      ((s.k : ℝ)^(s.b-d) * (exp s.Λ * card s.I * (s.k : ℝ)^s.b)) *
      (2 * exp s.Λ * (s.k : ℝ)^s.h)
      ≤ (2 : ℝ)^(s.sensor.N + s.sensor.C) := by
  have cost : exp (2*s.Λ^2) * exp s.Λ * (2 * exp s.Λ) ≤ (2 : ℝ)^s.sensor.C := by
    refine (mul_le_mul_of_nonneg_left v.double (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, rpow_def_of_pos (by norm_num), exp_le_exp]
    change _ ≤ log 2 * s.Λ^4
    have h4 := pow_nonneg v.slack0.le 4
    linarith [mul_le_mul_of_nonneg_right v.square_big (sq_nonneg s.Λ),
      v.rise (n := 2) (by decide), mul_le_mul_of_nonneg_right log2_low h4]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (v.pad hn d hd) (by positivity)) (by positivity)).trans ?_
  rw [rpow_add (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  rw [v.N_eq, pow_add]
  conv_rhs =>
    lhs; lhs; lhs
    rw [← Nat.sub_add_cancel hd, pow_add]
  apply le_of_eq
  ring

theorem vertical {n : ℕ} (hn : log n ^ 4 ≤ log s.k) :
    2 * √s.sensor.γ * logb 2 n ≤ s.sensor.C ∧ logb 2 n ≤ s.sensor.L := by
  have hn₀ : 0 ≤ log n := by
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · exact log_nonneg (by exact_mod_cast h)
  have a : 16 * log n ^ 2 ≤ log s.k := by
    have low := v.log_low (n := 2) (by decide)
    linarith [sq_nonneg (log n ^ 2 - 16), v.square_big]
  constructor
  · refine (mul_le_mul_of_nonneg_left (logb_high hn₀) (by positivity)).trans ?_
    have c : 0 ≤ s.sensor.C := pow_nonneg v.slack0.le 4
    apply (sq_le_sq₀ (by positivity) c).mp
    rw [mul_pow, mul_pow, sq_sqrt v.gamma_pos.le]
    calc
      _ = s.sensor.γ * (16 * log n ^ 2) := by ring
      _ ≤ s.sensor.γ * s.bits :=
        mul_le_mul_of_nonneg_left (a.trans v.log_bits) v.gamma_pos.le
      _ = _ := by
        change s.Λ ^ 8 / s.bits * s.bits = (s.Λ^4)^2
        rw [div_mul_cancel₀ _ v.bits_pos.ne', ← pow_mul]
  · apply (logb_high hn₀).trans
    apply le_trans _ (v.k_log.trans v.L_k)
    linarith [v.log_slack, v.slack100, sq_nonneg (log n - 1)]

end Valid

/-! ## Good costs -/

namespace Valid
variable {s} (v : s.Valid) {q : ℝ}
include v

theorem fee_ge (hq : 0 ≤ q) : q ≤ s.fee q := by
  have add : q ≤ s.L + q := le_add_of_nonneg_left v.L_pos.le
  exact add.trans (le_mul_of_one_le_left (hq.trans add) (one_le_pow₀ v.slack1))

theorem coeff_cost (hq : 0 ≤ q) {a r : ℕ} (ha₁ : (a : ℝ) ≤ s.Λ) (hr : r ≤ 3*s.k) :
    a * (r * (2 * ((3*s.k : ℕ) : ℝ) + 1)) ≤ s.fee q := by
  have slack := v.slack0
  have r' : (r : ℝ) ≤ 3*s.k := by exact_mod_cast hr
  push_cast
  calc
    _ ≤ s.Λ * ((3*s.k) * (7*s.k)) := by
      gcongr
      linarith [v.k_one]
    _ = s.Λ * 21 * (s.k : ℝ)^2 := by ring
    _ ≤ s.Λ^2 * (s.L + q) := by
      rw [sq s.Λ]
      gcongr
      · linarith [v.slack100]
      · linarith [v.L_sq]

theorem sample_cost (hq : 0 ≤ q) :
    s.b * (s.k * (2 * ((3*s.k : ℕ) : ℝ) + 2) + ((s.k - 1 : ℕ) : ℝ) * (q / s.k))
      ≤ s.fee q := by
  have slack := v.slack0
  have qk := div_nonneg hq v.k_pos.le
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ s.Λ * (s.k * (8*s.k) + s.k * (q / s.k)) := by
      gcongr
      · exact v.slack_b
      · linarith [v.k_one]
      · omega
    _ = s.Λ * (8 * (s.k : ℝ)^2 + q) := by
      rw [mul_div_cancel₀ _ v.k_pos.ne']
      ring
    _ ≤ s.Λ * (s.Λ * (s.L + q)) := by
      rw [mul_add _ s.L]
      gcongr
      · linarith [v.slack100]
      · exact v.L_sq
      · exact le_mul_of_one_le_left hq v.slack1
    _ = _ := by rw [← mul_assoc, ← sq, fee]

theorem threshold_fee (hq : 0 ≤ q) :
    14 * s.fee q + s.R^100 * s.L ≤ s.threshold q := by
  have big := v.rise (n := 10) (by decide)
  have R₂ : s.Λ ^ 2 ≤ s.R := pow_le_pow_right₀ v.slack1 (by decide)
  have R₁ : 1 ≤ s.R := v.slack1.trans big
  have R₀ := pow_nonneg (zero_le_one.trans R₁) 100
  have le : s.Λ^2 ≤ s.R^100 := by
    apply R₂.trans
    simpa using pow_le_pow_right₀ R₁ (show 1 ≤ 100 by decide)
  have c : 14 * s.Λ^2 + s.R^100 ≤ s.R^101 := calc
    _ ≤ s.R^100 * 15 := by linarith
    _ ≤ s.R^100 * s.R := mul_le_mul_of_nonneg_left
      (le_trans (by norm_num) (v.slack100.trans big)) R₀
    _ = _ := (pow_succ _ _).symm
  calc
    _ ≤ (14 * s.Λ^2 + s.R^100) * (s.L + q) := by
      rw [add_mul, mul_assoc, fee]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq) R₀)
    _ ≤ _ := mul_le_mul_of_nonneg_right c (add_nonneg v.L_pos.le hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Grid_Vandermonde
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vandermonde transforms on finite grids

`vander n z`: rows indexed by samples `i : ι`, columns powers `0,...,n-1`. Entry
`z i ^ j` at `(i,j)`. The Lagrange matrix is inverse when there are exactly
`n` distinct samples. We bundle this change of basis in `vanderCoord`, and
estimate its norm. Logs in the estimates are natural.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)

theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl

theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

end Vander

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!

theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)

end Interp

/-! ## Bounds

We first bound the Lagrange coefficients for an absolute value. The parameter
`c` in `v(x-y) ≤ c * max(v x, v y)` can be set to 2 in general or 1 if nonarchimedean.
-/

section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub

private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this

private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k

theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _

theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _

open Real (exp)

theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply Finset.prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)

end Abv

open Real (exp)

section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}

theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this

variable [Fintype ι]

theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]

end Norm

end OAI.NumberTheory.Transcendence.Grid
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Grid_Mv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multivariate Lagrange interpolation with coefficient bounds

For an affine box grid with finitely many nodes on each axis, take the
tensor product of the univariate basis. Here we package the basis elements
as polynomials; we take the number of nodes the same on each axis.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]

theorem toExp_injective {n : ℕ} :
    Function.Injective (toExp (B := B) (n := n)) :=
  fun _ _ h => funext fun b => Fin.ext (DFunLike.congr_fun h b)

local notation "n" => Fintype.card ι

section
variable [Field K]

variable (z : B → ι → K) (i : B → ι)

theorem coeff_toExp_mvL (e : B → Fin n) :
    coeff (toExp e) (mvL z i) = ∏ b : B, lagrange n (z b) (e b) (i b) := by
  classical
  simp [mvL, coeff_sum, coeff_monomial, toExp_injective.eq_iff]

theorem support_mvL {m : B →₀ ℕ} (hm : m ∈ (mvL z i).support) :
    ∃ e : B → Fin n, toExp e = m := by
  classical
  by_contra! h
  rw [mem_support_iff] at hm
  exact hm (by simp [mvL, coeff_sum, coeff_monomial, h])

theorem degreeOf_mvL (b : B) : degreeOf b (mvL z i) < n := by
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i b⟩
  apply lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  exact Nat.le_pred_of_lt (e b).isLt

theorem totalDegree_mvL : (mvL z i).totalDegree ≤ Fintype.card B * (n - 1) := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.card_univ (α := B), ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => Nat.le_pred_of_lt (e b).isLt

theorem eval_mvL (x : B → K) :
    eval x (mvL z i) =
      ∏ b, ∑ j : Fin n, x b ^ j.val * lagrange n (z b) j (i b) := by
  classical
  rw [mvL, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm,
    ← Finset.prod_mul_distrib]
  rfl

variable {z}

theorem eval_mvL_grid [DecidableEq (B → ι)] (hz : ∀ b, Function.Injective (z b))
    (j : B → ι) :
    eval (fun b => z b (j b)) (mvL z i) = if j = i then 1 else 0 := by
  classical
  rw [eval_mvL]
  have h (b : B) :
      (∑ k : Fin n, z b (j b) ^ k.val * lagrange n (z b) k (i b)) =
      if j b = i b then 1 else 0 := by
    change (vander n (z b) * lagrange n (z b)) (j b) (i b) = _
    rw [vander_mul_lagrange_of_le le_rfl (hz b), Matrix.one_apply]
  simp_rw [h]
  split
  · subst j; simp
  · rename_i hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

/-- Interpolation formula on a box grid. -/
theorem mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < n) :
    ∑ i : B → ι, C (eval (fun b => z b (i b)) p) * mvL z i = p := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun b => Finset.univ.image (z b))
  · intro b
    rw [Finset.card_image_of_injective _ (hz b), Finset.card_univ]
    apply (degreeOf_sub_le ..).trans_lt
    refine max_lt ?_ (hp b)
    apply (degreeOf_sum_le ..).trans_lt
    have hn := (Nat.zero_le _).trans_lt (hp b)
    rw [Finset.sup_lt_iff hn]
    intro i _
    apply (degreeOf_mul_le ..).trans_lt
    rw [degreeOf_C, zero_add]
    exact degreeOf_mvL ..
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    choose i hi using hx
    rw [← show (fun b => z b (i b)) = x from funext hi]
    simp [eval_mvL_grid _ hz]

theorem eval_mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < n) (x : B → K) :
    ∑ i : B → ι, eval (fun b => z b (i b)) p * eval x (mvL z i) = eval x p := by
  simpa only [map_sum, map_mul, eval_C] using congrArg (eval x) (mvL_interp hz hp)

end

open Real (exp)

theorem norm_coeff_mvL [NormedField K] {h : ℝ} {z : B → ι → K}
    (hz : ∀ b, Tame h (z b)) (i : B → ι) (m : B →₀ ℕ) :
    ‖coeff m (mvL z i)‖ ≤ exp (Fintype.card B * (n * (2 * h + 1))) := by
  by_cases h0 : coeff m (mvL z i) = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨e, rfl⟩ := support_mvL z i (mem_support_iff.mpr h0)
  rw [coeff_toExp_mvL, norm_prod, Real.exp_nat_mul,
    ← Finset.card_univ (α := B), ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ => (hz b).small_lagrange ..

end OAI.NumberTheory.Transcendence.Grid
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm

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

@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)

lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]

lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c

lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p

end affine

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
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Samples
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resolving samples and plane covers

Interpolation criteria and stability rules. Also estimates for the
multivariate Lagrange basis, and affine-plane covering criteria.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix

namespace Grid
variable {B ι K : Type*} [Fintype B] [Fintype ι] [NormedField K]
  {z : B → ι → K} {x : B → K} {h t : ℝ}

theorem norm_eval_mvL (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t) (hx : ∀ b, ‖x b‖ ≤ exp t)
    (i : B → ι) :
    ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+2) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  rw [eval_mvL, norm_prod, Real.exp_nat_mul, ← Finset.card_univ (α := B),
    ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro b _
  let D := exp (((card ι - 1 : ℕ) : ℝ) * t) * exp (card ι * (2*h+1))
  refine (norm_sum_le _ _).trans ?_
  have hj (j : Fin (card ι)) : ‖x b‖ ^ j.val ≤ exp (((card ι - 1 : ℕ) : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx b) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp ht) (Nat.le_pred_of_lt j.isLt))
  refine (Finset.sum_le_card_nsmul _ _ D (fun j _ => ?term)).trans ?_
  case term =>
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hj j) ((hz b).small_lagrange j _) (norm_nonneg _) (Real.exp_nonneg _)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ D by unfold D; positivity)).trans ?_
  unfold D
  rw [← Real.exp_add, ← Real.exp_add]
  exact (congrArg exp (by ring)).le

end Grid

namespace Grid

theorem norm_natCast_sub_ge_one (i j : ℕ) (hij : i ≠ j) :
    1 ≤ ‖(i : ℂ) - j‖ := by
  rcases lt_or_gt_of_ne hij with lt|gt
  · rw [norm_sub_rev, ← Nat.cast_sub lt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt lt
  · rw [← Nat.cast_sub gt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt gt

theorem unitPoint_tame (n : ℕ) : Tame n (unitPoint n) where
  nonneg := by positivity
  norm_le i := (unitPoint_norm i).trans (Real.one_le_exp (by positivity))
  sep i j h := by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    rw [unitPoint, unitPoint, ← sub_div, norm_div, Complex.norm_natCast, Real.exp_neg,
      ← one_div]
    exact div_le_div₀ (norm_nonneg _) (norm_natCast_sub_ge_one _ _ (mt Fin.ext h)) hn
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end Grid

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Encode
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomials for the reading operation

Use two nested cube grids, both in the unit polydisk, of width k
and 3k. The latter provides padding so that evaluating at `z - w`
always lands exactly on-grid at target queries w and z.

`pin` is the small-grid Lagrange indicator (used both on the base
point and on the exchanging state variable).
`ask` is a joint large-grid Lagrange indicator (on both memory
variables).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MvPolynomial
open Fintype (card)
open Real (exp)

/-! ## Coefficients in spanning exponents -/

theorem norm_extend {A B V : Type} [SeminormedAddCommGroup V]
    {h : ℝ} (f : A → B) (g : A → V)
    (hg : ∀ a, ‖g a‖ ≤ exp h) (b : B) :
    ‖Function.extend f g (fun _ => 0) b‖ ≤ exp h := by
  rw [Function.extend]
  split
  · exact hg _
  · rw [norm_zero]
    exact (Real.exp_pos _).le

namespace Spans
open PolyAction

variable {σ U : Type} {d : ℕ} {a : U → σ →₀ ℕ} (h : Spans d a)

theorem letter_val (m : Mon σ d) : a (h.letter m) = m.val := (h m.val m.le).choose_spec

theorem inj : Function.Injective h.letter := by
  intro m n e
  apply Mon.ext
  rw [← letter_val h, ← letter_val h, e]

theorem norm_encode {p : MvPolynomial σ ℂ} {t : ℝ} (hp : ∀ m, ‖coeff m p‖ ≤ exp t)
    (u : U) : ‖h.encode p u‖ ≤ exp t :=
  norm_extend _ _ (fun _ => hp _) u

theorem decode [Finite σ] [Fintype U] {p : MvPolynomial σ ℂ} (hp : p.totalDegree ≤ d)
    (x : σ → ℂ) :
    ∑ u, powMon (a u) x * h.encode p u = eval x p := by
  rw [← coeffVec_dotProduct x hp]
  symm
  unfold dotProduct
  refine Fintype.sum_of_injective h.letter h.inj _ _ ?_ ?_
  · intro u hu
    rw [encode, Function.extend_apply' _ _ _ hu, mul_zero]
  · intro m
    rw [h.letter_val, encode, h.inj.extend_apply, mul_comm]
    rfl

end Spans

theorem norm_powMon_le_one {σ : Type} (m : σ →₀ ℕ) {x : σ → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖powMon m x‖ ≤ 1 := by
  rw [powMon, Finsupp.prod, norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx _)

/-! ## Nested grids -/

namespace Setup

open Classical Grid
variable (s : Setup) {σ : Type}

theorem tiny_tame : Tame ((3*s.k : ℕ) : ℝ) s.tiny where
  nonneg := by positivity
  norm_le i := (unitPoint_tame _).norm_le _
  sep i j h := (unitPoint_tame _).sep _ _ (fun e => by
    have t := congrArg Fin.val e
    exact h (Fin.ext t))

theorem zNode_norm (z : s.ZGrid) (i) : ‖s.zNode z i‖ ≤ 1 := unitPoint_norm _

theorem joint_diff (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    s.diff z w t = s.joint x y ↔ z = s.plus x w ∧ t = y := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inl i))
      simp only [diff, joint, zShift, Sum.elim_inl] at hi
      apply Fin.ext
      change (z i).val = (x i).val + (w i).val
      have := (w i).isLt
      omega
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inr i))
      exact Fin.ext hi
  · rintro ⟨rfl,rfl⟩
    funext i
    cases i with
    | inr => rfl
    | inl i =>
      apply Fin.ext
      simp only [diff, joint, Sum.elim_inl, zShift, plus]
      omega

theorem query_diff (z : s.ZGrid) (w : s.XGrid) (t : s.YGrid) :
    Sum.elim (s.zNode z - s.node w) (s.node t) =
      fun i => unitPoint _ (s.diff z w t i) := by
  funext i
  cases i with
  | inr => rfl
  | inl i =>
    have le : (w i).val ≤ (s.zShift z i).val :=
      (w i).isLt.le.trans (Nat.le_add_left ..)
    simp only [Sum.elim_inl, Pi.sub_apply, zNode, unitPoint, node, tiny, shortFin, diff,
      Nat.cast_sub le, sub_div]

variable [Fintype σ]

theorem pin_eval (x w : σ → Fin s.k) :
    eval (s.node w) (s.pin x) = if w = x then 1 else 0 :=
  eval_mvL_grid x (fun _ => s.tiny_tame.injective) w

theorem ask_eval (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y) =
      if z = s.plus x w ∧ t = y then 1 else 0 := by
  rw [s.query_diff]
  exact (eval_mvL_grid (s.joint x y) (fun _ => (unitPoint_tame _).injective) (s.diff z w t)).trans
    (if_congr (s.joint_diff ..) rfl rfl)

theorem pin_deg (x : σ → Fin s.k) :
    (s.pin x).totalDegree ≤ card σ * s.k := by
  refine (totalDegree_mvL _ x).trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem ask_deg (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ (s.b+s.h) * (3*s.k) := by
  refine (totalDegree_mvL _ (s.joint x y)).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem pin_ok (y : s.YGrid) : (s.pin y).totalDegree ≤ s.degree :=
  (s.pin_deg y).trans
    (Nat.mul_le_mul_right _ (show s.h ≤ 4 * (s.b+s.h) by omega))

theorem combined_deg :
    s.b * s.k + (s.b+s.h) * (3*s.k) ≤ s.degree := by
  calc
    _ ≤ (s.b+s.h) * s.k + (s.b+s.h) * (3*s.k) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) le_rfl
    _ = _ := by unfold degree; ring

theorem ask_ok (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ s.degree :=
  (s.ask_deg x y).trans ((Nat.le_add_left ..).trans s.combined_deg)

theorem response (w x : s.XGrid) (y : s.YGrid) (z : s.ZGrid) (t : s.YGrid) :
    ∃ p : MvPolynomial s.B ℂ, p.totalDegree ≤ s.degree ∧
      ∀ u, eval u p = eval u (s.pin w) *
        eval (Sum.elim (s.zNode z - u) (s.node t)) (s.ask x y) := by
  let f : s.B ⊕ s.H → MvPolynomial s.B ℂ :=
    Sum.elim (fun i => C (s.zNode z i) - X i) (fun i => C (s.node t i))
  refine ⟨s.pin w * bind₁ f (s.ask x y), ?_, fun u => ?_⟩
  · have hf (i) : (f i).totalDegree ≤ 1 := by
      cases i with
      | inl => exact (totalDegree_sub _ _).trans (by simp)
      | inr => simp [f]
    have hg := totalDegree_bind₁_le hf (s.ask x y)
    rw [mul_one] at hg
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (s.pin_deg w) (hg.trans (s.ask_deg x y))).trans s.combined_deg)
  · have e : Sum.elim (s.zNode z - u) (s.node t) = fun i => eval u (f i) := by
      funext i
      cases i <;> simp [f]
    rw [map_mul, e]
    exact congrArg (_ * ·) (eval₂Hom_bind₁ (.id ℂ) u f _)

namespace Valid

variable {s} (v : s.Valid) {q : ℝ}
include v

theorem pin_cost (hq : 0 ≤ q) (y : s.YGrid) (m) :
    ‖coeff m (s.pin y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => s.tiny_tame) y m).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq v.slack_h (by omega))

theorem ask_cost (hq : 0 ≤ q) (x : s.XGrid) (y : s.YGrid) (m) :
    ‖coeff m (s.ask x y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => unitPoint_tame _) (s.joint x y) m).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq (by rw [Nat.cast_add]; exact v.slack_sum) le_rfl)

theorem base_cost (hq : 0 ≤ q) (w : s.XGrid)
    {u : s.B → ℂ} (hu : ∀ i, ‖u i‖ ≤ exp (q / s.k)) :
    ‖eval u (s.pin w)‖ ≤ exp (s.fee q) := by
  refine (norm_eval_mvL (fun _ => s.tiny_tame)
    (div_nonneg hq v.k_pos.le) hu w).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.sample_cost hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler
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
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Extract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MumfordTate.L.layout_one _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.act_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.id_act
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open Classical
open Tensor.Sensor MatrixApprox MvPolynomial
open MumfordTate.L (layout)
open Real (exp)

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
variable {A : Matrix (S × Y' × M') (S × Y × M) ℂ}

theorem Plays.contract {i j : S} {x y}
    (h : Plays A i x j y)
    {U : Type} (R : Matrix ((S × Y) × M) U ℂ) (u : U) :
    ∑ v : Y' × M', x v * (layout A * R) ((i,v.1),v.2) u =
      ∑ b, ∑ m, y (b,m) * R ((j,b),m) u := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [layout, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Prod.mk.eta,
    ← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true]

namespace Setup.Demonstration

variable {s : Setup} {q : ℝ} (d : s.Demonstration A q)

theorem sector_inj (i : s.I) : Function.Injective (d.sector i) :=
  fun _ _ e => (Prod.mk.inj (d.inj e)).2

/-! ## Decoding reduces to selected sectors -/

theorem decode (i : s.I) (w : s.XGrid) (t : s.YGrid) (z : s.ZGrid) (v : s.YGrid)
    {U : Type} (T : Matrix ((S × Y') × M') U ℂ) (u : U) :
    (d.extraction.c.kronecker d.extraction.b * T) ((i,w,t), z,v) u =
      ∑ j, d.weight i w j *
        ∑ m : Y' × M',
          ev₂ d.y' d.m' (s.node t) (Sum.elim (s.zNode z) (s.node v)) m *
          T ((d.sector i j,m.1),m.2) u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [extraction, Matrix.kroneckerMap_apply, Matrix.kronecker, Matrix.of_apply]
  symm
  refine Fintype.sum_of_injective (d.sector i) (d.sector_inj i) _ _ ?_ ?_
  · intro k hk
    simp [Function.extend_apply' _ _ _ (show ¬∃ j, d.sector i j = k from hk)]
  · intro j
    simp only [(d.sector_inj i).extend_apply, Fintype.sum_prod_type, Finset.mul_sum,
      ev₂, mul_assoc]

/-! ## Reading at one sample -/

theorem play (i : s.I) (j : d.J) (r : s.H → ℂ) (p : s.B → ℂ) (l : s.H → ℂ)
    (k : s.I) (w : s.XGrid) (h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    ∑ m : Y' × M',
      ev₂ d.y' d.m' r (Sum.elim p l) m *
      (layout A * d.extraction.a.kronecker d.extraction.w)
        ((d.sector i j,m.1),m.2) ((k,w,h), x,y) =
    if i = k then
      (eval (d.sample i j) (s.pin w) *
        eval (Sum.elim (p - d.sample i j) r) (s.ask x y)) *
      eval l (s.pin h)
    else 0 := by
  rw [sector, (d.action i j r p l).contract]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, extraction, Matrix.of_apply,
    d.inj.extend_apply, ev₂]
  by_cases e : i = k
  · simp only [ite_eq_left e]
    rw [← d.memory.decode (s.ask_ok x y), ← d.states.decode (s.pin_ok h)]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · simp [e]

/-! ## Interpolate -/

theorem at_node (i k : s.I) (w u : s.XGrid) (t : s.YGrid) (z : s.ZGrid)
    (v h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    d.extraction.act (layout A) ((i,w,t), z,v) ((k,u,h), x,y) =
    if i = k then
      (eval (s.node w) (s.pin u) *
        eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y)) *
      eval (s.node v) (s.pin h)
    else 0 := by
  rw [Restr.act, Matrix.mul_assoc, d.decode]
  simp_rw [d.play]
  by_cases e : i = k
  · obtain ⟨p,hp,h⟩ := s.response u x y z t
    simp only [ite_eq_left e, ← h]
    rw [(d.recovers i w).choose_spec.2 p hp, Finset.sum_mul]
    simp only [weight, mul_assoc]
  · simp [e]

theorem extraction_eq : d.extraction.act (layout A) = s.raw.ideal ℂ := by
  apply Matrix.ext
  rintro ⟨⟨i,w,t⟩, z,v⟩ ⟨⟨k,u,h⟩, x,y⟩
  rw [d.at_node, s.pin_eval, s.ask_eval, s.pin_eval]
  simp only [Target.ideal, raw, Target.ports, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp only [← ite_and]
  split_ifs with left right right <;> try rfl
  · obtain ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩ := left
    exact (right rfl).elim
  · cases right
    exact (left ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩).elim

/-! ## Bounds on the restriction -/

theorem weight_cost (i : s.I) (w : s.XGrid) (j : d.J) :
    ‖d.weight i w j‖ ≤ exp q :=
  (Finset.single_le_sum (f := fun k => ‖d.weight i w k‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (d.recovers i w).choose_spec.1

theorem c_cost : MatSmall q d.extraction.c := by
  rintro ⟨i,w,t⟩ ⟨k,m⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun j => ?_) k
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (norm_powMon_le_one _ (s.node_norm t))).trans (d.weight_cost i w j)

theorem b_cost : MatSmall 0 d.extraction.b := by
  rintro ⟨z,v⟩ m
  rw [Real.exp_zero]
  change ‖powMon _ (Sum.elim (s.zNode z) (s.node v))‖ ≤ 1
  apply norm_powMon_le_one
  rintro (i|i)
  · exact s.zNode_norm z i
  · exact s.node_norm v i

theorem a_cost (v : s.Valid) : MatSmall (s.fee q + s.fee q) d.extraction.a := by
  rintro ⟨k,m⟩ ⟨i,w,h⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun ij => ?_) k
  split
  · exact norm_mul_le_exp
      (v.base_cost d.sufficient w (d.size _ _))
      (d.states.norm_encode (v.pin_cost d.sufficient h) m)
  · rw [norm_zero]
    exact (Real.exp_pos _).le

theorem w_cost (v : s.Valid) : MatSmall (s.fee q) d.extraction.w := by
  rintro m ⟨x,y⟩
  exact d.memory.norm_encode (v.ask_cost d.sufficient x y) m

open Fintype (card)

private theorem log_format (hq : 0 ≤ q)
    (hs : (card S : ℝ) ≤ exp q) (hy : (card Y : ℝ) ≤ exp q) (hm : (card M : ℝ) ≤ exp q) :
    Real.log (card ((S × Y) × M)) ≤ q + q + q := by
  rcases (Nat.cast_nonneg (α := ℝ) (card ((S × Y) × M))).eq_or_lt with e|p
  · rw [← e, Real.log_zero]
    positivity
  rw [Real.log_le_iff_le_exp p, Real.exp_add, Real.exp_add,
    Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  gcongr

theorem stable (v : s.Valid)
    {T : Matrix ((S × Y') × M') ((S × Y) × M) ℂ}
    (he : MatSmall (-s.threshold q) (layout A - T)) :
    MatSmall (-(s.R^100 * s.L)) (d.extraction.act T - s.raw.ideal ℂ) := by
  rw [← d.extraction_eq, Restr.act, Restr.act, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← neg_sub (layout A) T]
  apply (((d.c_cost.kronecker d.b_cost).mul he.neg).mul
    ((d.a_cost v).kronecker (d.w_cost v))).mono
  have Li := log_format d.sufficient d.sectors d.stateIn d.memIn
  have Lo := log_format d.sufficient d.sectors d.stateOut d.memOut
  linarith [d.sufficient, v.fee_ge d.sufficient, v.threshold_fee d.sufficient]

include d in
theorem good (v : s.Valid) (G : Defender s.sensor)
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {r : ℝ}
    (hn : Near r (-s.threshold q) N (layout A)) :
    ¬ (s.inducedGame G).lost 0 r N := by
  intro h
  obtain ⟨T,hT,he⟩ := h.near hn.symm (show 0 + r ≤ r by simp)
  apply Idle.good s.Extra (s := s.raw) G (M := d.extraction.act T)
  · exact (s.inducedGame G).restrict d.extraction hT
  · exact d.stable v he

end Setup.Demonstration

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Compiler_Core_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.act_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.id_act
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Terminal packing by degeneration

Given a terminal expansion, cover the sector points by planes, and
choose lifts to plane coordinates consistently within each sector-point
fiber. Each plane gets a standard interpolation grid. We cannot pay the
grid cardinality factor in horizontal mass without somehow packing. But it may be
impossible to choose a grid that physically contains the sector points!
Our solution:

* Borrow k^d permanent idle copies (one small grid of plane coordinates).
* Use these to split each sector point into a tiny grid in plane
  coordinates. Perturb the plane kernel accordingly; we only have to
  pack this perturbed gate since it tends to the desired one.
* Interpolate between the tiny and standard grids, allowing degree
  padding by the degree of the kernel.
* Thus make one cell per plane and standard-grid point on it.
  The horizontal only carries a sector (and remaining copies), and
  the slants only state letters other than sector. The vertical carries
  the terminal tag.

No size estimates on the planes, kernels, or interpolants are needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor MvPolynomial Grid PolyAction
open MumfordTate.L (layout)
open Fintype (card)
open Real (exp log)
open scoped Matrix

/-! ## Cell lemma -/

theorem wired_cell {p : Ports}
    {P U V : Type} [Fintype P] [Fintype U] [Fintype V]
    (ok : P → Prop) [DecidablePred ok]
    (ai : p.A → P) (ci : p.C → P) (ax : p.A → U) (cy : p.C → U)
    (α : p.A → ℂ) (β : p.C → ℂ)
    (D : P → P → V → ℂ)
    (E : p.B → p.W → U → U → V → ℂ)
    {T : Gate p ℂ}
    (h : ∀ c b a w, T (c,b) (a,w) =
      if ok (ai a) ∧ ok (ci c) then
        ∑ v, α a * β c * D (ai a) (ci c) v * E b w (ax a) (cy c) v
      else 0) :
    IsCell ⟨Subtype ok, U, V⟩ T := by
  let A (a) (i : Subtype ok) (x) :=
    if ha : ok (ai a) then
      if (⟨ai a,ha⟩ : Subtype ok) = i then
        if ax a = x then α a else 0
      else 0
    else 0
  let C (c) (j : Subtype ok) (y) :=
    if hc : ok (ci c) then
      if (⟨ci c,hc⟩ : Subtype ok) = j then
        if cy c = y then β c else 0
      else 0
    else 0
  refine ⟨A, C, fun i j => D i.val j.val, E, fun c b a w => ?_⟩
  rw [h]
  by_cases ha : ok (ai a)
  · by_cases hc : ok (ci c)
    · rw [ite_eq_left ⟨ha,hc⟩]
      simp only [C, dite_eq_left hc, mul_ite, mul_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true]
      simp only [A, dite_eq_left ha, ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, if_true]
    · simp [C, hc]
  · simp [A, ha]

/-! ## The grid interpolation identity -/

namespace Tiny

variable {d k n : ℕ}

theorem shift_zero (z : Fin d → ℂ) (a : Point d k) : shift z 0 a = z := by
  funext b; simp [shift, axis]

theorem cont_shift (z : Fin d → ℂ) (a : Point d k) :
    Continuous (fun ε => shift z ε a) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

theorem pack {ε : ℂ} (hε : ε ≠ 0) (z : Fin d → ℂ) (x : ℂ)
    (p : MvPolynomial (Fin d) ℂ) (hp : p.totalDegree ≤ n) (a b : Point d k) :
    ∑ m : Point d (k+n), left z ε a m * right z ε b m * x * eval (coord m) p =
      if b = a then x * eval (shift z ε b) p else 0 := by
  have hs i : Function.Injective (@std d (k+n) i) := by
    intro u v h
    apply Fin.ext
    unfold std at h
    exact_mod_cast h
  have ht i : Function.Injective (@axis d k z ε i) := by
    intro u v h
    apply Fin.ext
    unfold axis at h
    have e := mul_left_cancel₀ hε (add_left_cancel h)
    exact_mod_cast e
  let f := mvL (axis z ε) a
  have hd i : degreeOf i (f * p) < card (Fin (k+n)) := by
    have hi : degreeOf i f < k := by
      simpa using degreeOf_mvL (axis z ε) a i
    rw [Fintype.card_fin]
    exact (degreeOf_mul_le ..).trans_lt
      (Nat.add_lt_add_of_lt_of_le hi ((degreeOf_le_totalDegree ..).trans hp))
  calc
    _ = x * eval (shift z ε b) (f*p) := by
      rw [← eval_mvL_interp hs hd, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [left, right, f, map_mul]
      unfold coord
      ring
    _ = _ := by
      have e : eval (shift z ε b) f = if b = a then 1 else 0 := eval_mvL_grid a ht b
      rw [map_mul, e]
      split <;> simp

end Tiny

/-! ## Planar model -/

variable {D S Y M Y' M' : Type}
variable {W : S → D → ℂ}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

variable {s : Setup} {E : Expansion W (Y' × M') (Y × M)}

omit [Fintype M] [Fintype M'] in
theorem Terminal.plan (h : s.Terminal E) : Nonempty (Plan s E) := by
  obtain ⟨n,hn,hk⟩ := h.kernel
  obtain ⟨d,hd,_,hg,G,hG,hc,L,c,hl⟩ := h.planes
  have lift (w : Set.range W) : ∃ g z, w.val = L g *ᵥ z + c g := by
    rcases w with ⟨_,i,rfl⟩
    exact hl i
  choose group pos spec using lift
  let a : S → Set.range W := fun i => ⟨W i,i,rfl⟩
  exact ⟨{
    terminal := h
    n := n
    hn := hn
    d := d
    hd := hd
    G := G
    hg := (mul_le_mul_of_nonneg_right hc (by positivity)).trans hg
    group := fun i => group (a i)
    pos := fun i => pos (a i)
    consistent := fun t i j ne => by
      have eq : a i = a j := Subtype.ext (E.respect t i j ne)
      exact ⟨congrArg group eq, congrArg pos eq⟩
    poly := fun g t u v => bind₁ (affine (L g) (c g)) (E.ker t u v)
    deg := fun _ t u v => (totalDegree_bind₁_affine_le ..).trans (hk t u v)
    center := fun i t u v => by
      have e : W i = fun j => eval (pos (a i)) (affine (L (group (a i))) (c (group (a i))) j) :=
        (spec (a i)).trans (funext fun j => (eval_affine ..).symm)
      rw [e]
      exact eval₂Hom_bind₁ (.id ℂ) _ _ _
  }⟩

namespace Plan

variable (p : Plan s E)

theorem perturbed_zero :
    p.perturbed 0 =
      Idle.inflate s.Extra (p := ⟨S × Y, M, S × Y', M'⟩) (layout E.mat) := by
  apply Matrix.ext
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  simp only [perturbed, Matrix.of_apply, Tiny.shift_zero, p.center, Idle.inflate, Idle.ports,
    stack_apply, portsOf]
  rfl

theorem continuous : Continuous p.perturbed := by
  apply continuous_matrix
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  simp only [perturbed, Matrix.of_apply]
  by_cases e : b = a
  · simp only [ite_eq_left e]
    exact continuous_finsetSum _ fun t _ =>
      continuous_const.mul ((continuous_eval _).comp (Tiny.cont_shift _ _))
  · simp only [ite_eq_right e]
    exact continuous_const

/-! ## Cells -/

theorem isCell (ε : ℂ) (l : p.Index) : IsCell (p.shape l) (p.cell ε l) := by
  refine wired_cell (p := s.portsOf E) (U := Y ⊕ Y')
    (fun i : p.Wire => p.group i.2 = l.1)
    (fun a => ((p.idle a.1).1,a.2.1))
    (fun b => ((p.idle b.1).1,b.2.1))
    (fun a => .inl a.2.2) (fun b => .inr b.2.2)
    (fun a => Tiny.left (p.pos a.2.1) ε (p.idle a.1).2 l.2)
    (fun b => Tiny.right (p.pos b.2.1) ε (p.idle b.1).2 l.2)
    p.wireCoeff
    (fun w' w x y t =>
      Sum.elim (fun a => Sum.elim (fun _ => 0)
        (fun b => eval (Tiny.coord l.2) (p.poly l.1 t (b,w') (a,w))) y)
        (fun _ => 0) x) ?_
  rintro ⟨b,i,y'⟩ w' ⟨a,j,y⟩ w
  simp only [cell, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.ite_sum_zero, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : E.aux t i j = 0
  · simp [wireCoeff, e]
  obtain ⟨eg,ez⟩ := p.consistent t i j e
  simp only [← eg, and_self, ← ez]
  split
  · rename_i eq; rw [eq]
  · rfl

theorem sum_cells {ε : ℂ} (hε : ε ≠ 0) : ∑ l, p.cell ε l = p.perturbed ε := by
  apply Matrix.ext
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [cell, perturbed, Matrix.of_apply, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, if_true]
  rw [Finset.sum_comm, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Tiny.pack hε _ _ _ (p.deg ..)]
  simp only [wireCoeff, ite_mul, zero_mul, ← ite_and]
  apply if_congr _ rfl rfl
  exact ⟨fun e => p.idle.injective (Prod.ext e.2 e.1), by rintro rfl; exact ⟨rfl,rfl⟩⟩

/-! ## Accounting -/

omit [Fintype M] [Fintype M'] in
include p in
theorem slant :
    (card (Y ⊕ Y') : ℝ) ≤ 2 * exp s.Λ * (s.k : ℝ)^s.h := by
  rw [Fintype.card_sum, Nat.cast_add]
  linarith [p.terminal.slopeIn, p.terminal.slopeOut]

omit [Fintype M] [Fintype M'] in
theorem wire_sum :
    ∑ l, (card (p.shape l).P : ℝ) =
      ((s.k : ℝ) + p.n)^p.d * ((s.k : ℝ)^(s.b - p.d) * card S) := by
  have h : ∑ g, (card {w : p.Wire // p.group w.2 = g} : ℝ) = card p.Wire := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun w : p.Wire => p.group w.2))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ _ : Tiny.Point p.d (s.k+p.n),
    ∑ g, (card {w : p.Wire // p.group w.2 = g} : ℝ) = _
  rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Tiny.Point, Wire, Rest]

omit [Fintype M] [Fintype M'] in
theorem bounds (v : s.Valid) : CellBounds s.sensor p.shape where
  count := by
    simpa [Index, Tiny.Point] using v.count p.hn p.hd (by positivity) p.hg
  slant _ := p.slant.trans v.slant
  vertical _ := (v.vertical p.terminal.alphabet).1
  tag _ := (v.vertical p.terminal.alphabet).2
  mass := by
    change ∑ l, (card (p.shape l).P : ℝ) * card (Y ⊕ Y') ≤ _
    rw [← Finset.sum_mul, p.wire_sum]
    apply le_trans _ (v.mass p.hn p.hd)
    gcongr
    · exact p.terminal.sectors
    · exact p.slant

theorem seam (v : s.Valid) {ε : ℂ} (hε : ε ≠ 0) :
    Seam s.sensor (p.perturbed ε) :=
  ⟨p.Index, inferInstance, p.shape, p.cell ε,
    p.bounds v, p.isCell ε, (p.sum_cells hε).symm⟩

end Plan

theorem Terminal.lost (h : s.Terminal E) (v : s.Valid) (G : Defender s.sensor)
    {t r : ℝ} (ht : t ≤ 1) (hr : r ≤ s.budget) :
    (s.inducedGame G).lost t r (layout E.mat) := by
  obtain ⟨p⟩ := h.plan
  rw [inducedGame, Game.lost]
  erw [Idle.defeated, ← p.perturbed_zero]
  let r' : ℝ := card s.Extra * r
  have hr' : r' ≤ s.sensor.rankBudget :=
    (mul_le_mul_of_nonneg_left hr (by positivity)).trans v.budget_sensor
  have c : IsClosed {ε | G.defeated t r' (p.perturbed ε)} :=
    G.toGame.isClosed_defeated.preimage p.continuous
  refine closure_minimal ?_ c (dense_compl_singleton (0 : ℂ) 0)
  exact fun ε hε => G.terminal ht hr' (p.seam v hε)

end Setup

/-! ## Compiler principle -/

theorem Principle.assemblyStep_s841_oai [Tensor.Sensor.SensorPrinciple] : Principle := by
  constructor
  intro s v
  obtain ⟨G⟩ := Tensor.Sensor.SensorPrinciple.defender s.sensor v.valid_sensor
  exact ⟨{
    toGame := s.inducedGame G
    terminal := fun h => h.lost v G
    good := fun d => d.good v G
  }⟩

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep_s841_oai := @OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep_s841_oai
