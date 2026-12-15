-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.Down.unwear
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:07.998942+00:00
-- url     : https://prove2.me/submissions/932d92b3-ec8e-46de-8426-312b913ab10f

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
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section
variable {G}

theorem defeated.restrict (h : G.defeated t r M) (g : Restr p q K) :
    G.defeated t r (g.act M) :=
  G.restrict g h

end

open MvPolynomial

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor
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

end lost
end Tensor.Sensor.Game

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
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

section

variable [CommMonoid R] [CommMonoid S]

lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end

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

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Span
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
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

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag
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

variable [DecidableEq S]

lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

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

/-! ## Change of rings -/

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

lemma reg_apply (f : AGL e.B R) :
    reg f = affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0) := rfl

lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg_apply, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]

namespace Gauge

variable (g h : e.Gauge R)

lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl

lemma mat_mul : (g * h).mat = g.mat * h.mat := _root_.map_mul _ _ _

@[simp] lemma mat_inv_mul : g⁻¹.mat * g.mat = 1 := by rw [← mat_mul]; simp
@[simp] lemma mat_mul_inv : g.mat * g⁻¹.mat = 1 := by rw [← mat_mul]; simp

end Gauge

section Twist

variable (g h : e.Gauge R) (A : e.FullMat R)

lemma twist_twist (g' h') :
    twist g h (twist g' h' A) = twist (g * g') (h * h') A := by
  simp [twist, Gauge.mat_mul, mul_assoc]

@[simp] lemma twist_cancel : twist g⁻¹ h⁻¹ (twist g h A) = A := by simp [twist_twist]

@[simp] lemma twist_one : twist g g 1 = 1 := by simp [twist]

end Twist

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MumfordTate_L_TapeAlgebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix identities for jets

`pack n` stacks the first `n` coefficients of a power series matrix vertically.
Multiplying power series = lower triangular convolution on coefficients.
For polynomials (`packPoly`), we also consider translation.

Also `probe`, stacking coefficients horizontally in reverse order:
`probe n A * pack n B` is a single coefficient of a product.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker Polynomial PowerSeries

variable {K I J S T : Type}

section Layout
variable {X Y P Q U : Type}

theorem layout_apply (A : Matrix (I × X × P) (J × Y × Q) K) (i j) :
    layout A i j = A (i.1.1, i.1.2, i.2) (j.1.1, j.1.2, j.2) := rfl

theorem layout_mul [AddCommMonoid K] [Mul K] [Fintype S] [Fintype T] [Fintype U]
    (A : Matrix (I × X × P) (S × T × U) K) (B : Matrix (S × T × U) (J × Y × Q) K) :
    layout (A * B) = layout A * layout B :=
  (Matrix.submatrix_mul_equiv ..).symm

end Layout

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Rect
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_inv_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_mul_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.twist_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum versus product monomial coordinates

Use row selections along the two embeddings to pass between joint and
rectangular degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

section
variable [Semiring R]

lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]

lemma select_mulVec [Fintype J] (f : I → J) (x : J → R) :
    select R f *ᵥ x = x ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, select_apply]

lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]

end

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {a b d : ℕ}

lemma fuse_val (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val = mn.1.val.sumElim mn.2.val := rfl

section
variable [CommSemiring R]

lemma select_fuse_evalVec (h : a+b ≤ d) (x : σ → R) (y : τ → R) :
    select R (fuse h) *ᵥ evalVec d (Sum.elim x y) = ev a b x y := by
  rw [select_mulVec]
  ext
  simp [fuse_val, ev, evalVec_prod, Fintype.prod_sum_type]

lemma select_split_ev (x : σ → R) (y : τ → R) :
    select R split *ᵥ ev d d x y = evalVec d (Sum.elim x y) := by
  rw [select_mulVec]
  ext
  simp [Rect.split, ev, evalVec_prod, Fintype.prod_sum_type]

lemma affMat_one_mulVec_ev [DecidableEq τ]
    (M : Matrix σ σ R) (c : σ → R) (x : σ → R) (y : τ → R) :
    (affMat a M c ⊗ₖ (1 : Matrix (Mon τ b) _ R)) *ᵥ ev a b x y =
    ev a b (M *ᵥ x + c) y := by
  ext ⟨m,n⟩
  rw [ev, ← affMat_mulVec_evalVec]
  simp [mulVec, dotProduct, ev, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]

end

lemma ev_ext [Field K] [Infinite K] {A B : Matrix I (Mon σ a × Mon τ b) K}
    (h : ∀ x y, A *ᵥ ev a b x y = B *ᵥ ev a b x y) : A = B := by
  classical
  have : A * select K (fuse le_rfl) = B * select K (fuse le_rfl) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext_on (span_evalVec (a+b))
    rintro _ ⟨x, rfl⟩
    rw [← Sum.elim_comp_inl_inr x]
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec, select_fuse_evalVec]
    exact h _ _
  ext
  rw [← mul_select_apply A (fuse le_rfl), this, mul_select_apply]

end OAI.NumberTheory.Transcendence.PolyAction.Rect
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

lemma head_ev (z : e.B → R) (x : e.Memory → R) :
    e.head R *ᵥ ev e.deg e.deg z x = point z x :=
  select_split_ev z x

lemma tail_point (z : e.B → R) (x : e.Memory → R) :
    e.tail R *ᵥ point z x = ev e.edge e.edge z x :=
  select_fuse_evalVec e.edge2_le z x

/-! ## Endpoint transformations -/

lemma regPort_ev (d) (f : AGL e.B R) (z x) :
    regPort d f *ᵥ ev d d z x = ev d d (f.act z) x :=
  affMat_one_mulVec_ev _ _ _ _

lemma vertical_regPort (g : e.Gauge R) (d) :
    Vertical (routed g.perm fun s => regPort d (g.aff s)) := by
  refine ⟨routed g.perm (fun s => (AGL.sym d (g.aff s)).val), ?_⟩
  ext
  simp [MumfordTate.L.layout_apply, routed, regPort, ite_mul]

lemma slides_gauge [Field K] [Infinite K] (g : e.Gauge K) : Slides g.mat := by
  constructor <;> refine ⟨_, vertical_regPort g _, ?_⟩ <;> rw [g.mat_def]
  · rw [entry, kron_as_routed, routed_mul_routed, routed_mul_routed, mul_one, one_mul]
    congr 1
    funext s
    apply ev_ext; intro z x
    simp only [← mulVec_mulVec, head_ev, regPort_ev, reg_point]
    rfl
  · rw [exit, kron_as_routed, routed_mul_routed, routed_mul_routed, one_mul, mul_one]
    congr 1
    funext s
    apply point_ext; intro z x
    simp only [← mulVec_mulVec, reg_point, tail_point, regPort_ev]
    rfl

/-! ## Defeat predicate -/

section

variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}

lemma Down.sides (h : Down G t r A) {L R : e.FullMat K} (hl : Slides L) (hr : Slides R) :
    Down G t r (L * A * R) := by
  obtain ⟨l, ⟨x,hx⟩,hel⟩ := hl.2
  obtain ⟨q, ⟨y,hy⟩,heq⟩ := hr.1
  have : rectified (L*A*R) = l * rectified A * q := by
    unfold rectified
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hel]
    simp only [Matrix.mul_assoc, heq]
  rw [Down, formatted, this]
  change G.toGame.lost t r (layout _)ᵀ
  rw [MumfordTate.L.layout_mul, MumfordTate.L.layout_mul, hx, hy, transpose_mul, transpose_mul,
    ← Matrix.mul_assoc]
  exact Game.lost.transform h yᵀ (1 : Matrix _ _ K)ᵀ xᵀ (1 : Matrix _ _ K)ᵀ

lemma Down.wear (h : Down G t r A) (g g') : Down G t r (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _)

lemma Down.unwear_oai {g g'} (h : Down G t r (twist g g' A)) : Down G t r A := by
  simpa only [twist_cancel] using h.wear g⁻¹ g'⁻¹

end

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.Down.unwear_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.Down.unwear_oai
