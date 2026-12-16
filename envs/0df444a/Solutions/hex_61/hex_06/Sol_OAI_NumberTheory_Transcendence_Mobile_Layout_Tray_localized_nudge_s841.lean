-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.localized_nudge_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:39:53.785246+00:00
-- url     : https://prove2.me/submissions/9ef39690-7970-46ee-a7a8-ef616db3d864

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
import Definitions.hex_cc.hex_24.Def_OAIQ841OZ009

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_AGL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine matrices

Pairs of an invertible matrix and a column vector, representing `x ↦ A x + b`.
Used for arithmetic path translations, labeling auxiliary sheets, etc.
-/

section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

namespace AGL

variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]

section
variable (x y : ι → R)

lemma shift_neg : shift (-x) = (shift x)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by simp [← shift_add]) |>.symm

end

end AGL
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B

/-- Rank bound by number of possibly nonzero columns. -/
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]

end LowRank
end rank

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

lemma signed_add {X : Type*} [AddCommGroup X] (b) (x y : X) :
    signed b (x + y) = signed b x + signed b y := by
  cases b <;> simp [add_comm]

namespace Machine

section
omit [CommRing R]

variable (m : e.Machine R) (b : Bool) (i : e.Sector)

lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl
lemma pulsePerm_S : (m.pulsePerm b i).1.S =
    i.1.S + signed b (m.handle false i.2)⁻¹.val := rfl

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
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

lemma blk_copied [DecidableEq S] (A : Matrix (I × V) (I × U) R) (i j : S × I) :
    blk (copied A) i j = if i.1 = j.1 then blk A i.2 j.2 else 0 := by
  ext
  by_cases h : i.1 = j.1 <;> simp [blk_apply, copied, h]

variable [DecidableEq S]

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

lemma register_point (T : Matrix e.B e.B R) (z μ) :
    registerMat e T *ᵥ point z μ = point (T *ᵥ z) μ := by
  simp [registerMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec]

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

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section Saw
variable {n : ℕ}

variable [NeZero n]

lemma abs_saw_mul_lt {k : ℕ} (hk : 0 < k) (x : ZMod n) :
    |saw k x| * k < (n : ℤ) := by
  rw [saw, abs_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))]
  apply (Int.ediv_mul_le _ (by positivity)).trans_lt
  exact_mod_cast ZMod.val_lt _

private lemma potential_est {x y : ZMod n} {t : ℤ} (h : y = x + t) :
    let charge := |t| + potential t x - potential t y
    (charge = 0 ∧ (y.val : ℤ) = x.val + t) ∨ (n : ℤ) ≤ charge := by
  have hx := x.val_lt
  have hy := y.val_lt
  intro charge
  have hdiv : (n : ℤ) ∣ charge := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold charge potential
    split
    · rw [abs_of_nonneg ‹_›]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
    · rw [abs_of_neg (by omega)]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
  rcases lt_trichotomy charge 0 with hc | hc | hc
  · have hle := Int.le_of_dvd (neg_pos.mpr hc) (dvd_neg.mpr hdiv)
    have := abs_nonneg t
    unfold charge potential at hle; split at hle <;> omega
  · left; refine ⟨hc, ?_⟩
    unfold charge potential at hc; split at hc
    · rw [abs_of_nonneg ‹_›] at hc; omega
    · rw [abs_of_neg (by omega)] at hc; omega
  · exact .inr (Int.le_of_dvd hc hdiv)

variable {I : Type*} [Fintype I]

lemma Mostly.imp {δ : ℝ} {P Q : I → Prop} (h : Mostly δ P) (hp : ∀ i, P i → Q i) :
    Mostly δ Q := by
  obtain ⟨s, hc, hm⟩ := h
  exact ⟨s, hc, fun i hi => hp i (hm i hi)⟩

lemma Mostly.mono {δ ε : ℝ} {P : I → Prop} (h : Mostly δ P) (hδε : δ ≤ ε) :
    Mostly ε P := by
  obtain ⟨s, hs, hm⟩ := h
  exact ⟨s, hs.trans (by gcongr), hm⟩

lemma mostly_all {δ : ℝ} (hδ : 0 ≤ δ) {P : I → Prop} (h : ∀ i, P i) : Mostly δ P :=
  ⟨∅, by simp <;> positivity, fun i _ => h i⟩

lemma mostly_forall {J : Type*} [Fintype J] {δ : ℝ} {P : J → I → Prop}
    (h : ∀ j, Mostly δ (P j)) : Mostly (Fintype.card J * δ) (fun i => ∀ j, P j i) := by
  classical
  choose s hs hm using h
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    apply le_trans (Finset.sum_le_sum (fun j _ => hs j))
    simp [mul_assoc]
  · exact fun i hi j => hm j i fun hj => hi (Finset.mem_biUnion.mpr ⟨j, by simp, hj⟩)

lemma mostly_val {δ : ℝ} (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly δ (fun i => ((x (p i)).val : ℤ) = (x i).val + t i) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let bad i := ((x (p i)).val : ℤ) ≠ (x i).val + t i
  refine ⟨Finset.univ.filter bad, ?_, by simp [bad]⟩
  let w i : ℝ := potential (t i) (x i)
  have bound (i) : (if bad i then (1:ℝ) else 0) * n ≤
      δ * n + w i - w (p i) := by
    have aux : (if bad i then (1:ℤ) else 0) * n ≤
        |t i| + potential (t i) (x i) - potential (t (p i)) (x (p i)) := by
      rw [ht]
      rcases potential_est (hx i) with ⟨he, hg⟩|hle
      · rw [he, ite_eq_right (not_not.mpr hg), zero_mul]
      · apply le_trans _ hle; split <;> simp
    calc
      _ ≤ |(t i : ℝ)| + w i - w (p i) := by unfold w; exact_mod_cast aux
      _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ hn).mp (hb i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.sum_mul, Finset.sum_boole, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Equiv.sum_comp p w, add_sub_cancel_right,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h
  rw [mul_comm]
  exact le_of_mul_le_mul_right h hn

lemma mostly_saw {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly (k * δ) (fun i => saw k (x (p i)) = saw k (x i) + t i) := by
  refine Mostly.imp (mostly_val p (fun i => (k : ZMod n) * x i) (fun i => k * t i)
    (by simp [hx, mul_add]) (by simp [ht]) ?_) ?_
  · intro i
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _)
  · intro i hi
    unfold saw
    rw [hi, Int.add_mul_ediv_left _ _ (by positivity)]

end Saw

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace VecSmall

variable {K : Type} [NormedField K] {x y : B → K}

lemma signed (hx : VecSmall r x) (b : Bool) : VecSmall r (Layout.signed b x) := by
  cases b
  · exact hx
  · exact hx.neg

end VecSmall

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩

end

variable {K : Type} [NormedField K]

lemma one : GLBound 0 (1 : GL B K) :=
  ⟨MatSmall.one, by rw [inv_one]; exact MatSmall.one⟩

end GLBound

namespace Layout

lemma smul_signed {G X : Type} [Group G] [AddGroup X] [DistribMulAction G X]
    (g : G) (b) (x : X) : g • signed b x = signed b (g • x) := by cases b <;> simp

end Layout

section Reduce
variable (n : ℕ) (x y : B → ℤ)

lemma reduce_add : reduce n (x+y) = reduce n x + reduce n y := by ext; simp [reduce]
lemma reduce_neg : reduce n (-x) = - reduce n x := by ext; simp [reduce]

lemma reduce_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    reduce n (g • x) = glCast (ZMod n) g • reduce n x := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom _) g.val x i

lemma frac_neg : frac n (-x) = - frac n x := by ext; simp [frac, neg_div]

open Layout

lemma reduce_signed (b) : reduce n (signed b x) = signed b (reduce n x) := by
  cases b <;> simp [reduce_neg]

lemma frac_signed (b) : frac n (signed b x) = signed b (frac n x) := by
  cases b <;> simp [frac_neg]

end Reduce

section SawVec
variable {n : ℕ}

variable [NeZero n]

lemma sawVec_bound (r : ℝ) (x : B → ZMod n) :
    VecSmall (-r) (frac n (sawVec r x)) := by
  intro i
  rw [norm_frac, Real.exp_neg, div_le_iff₀ (by exact_mod_cast NeZero.pos n),
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (abs_nonneg _))
  exact_mod_cast (abs_saw_mul_lt (k := ⌈exp r⌉₊) (by positivity) (x i)).le

lemma mostly_sawVec [Fintype B] [Nonempty B] {I : Type*} [Fintype I] (hr : 0 ≤ r)
    (p : Equiv.Perm I) (x : I → B → ZMod n) (t : I → B → ℤ)
    (hx : ∀ i, x (p i) = x i + reduce n (t i)) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, VecSmall s (frac n (t i))) :
    Mostly (exp (log (Fintype.card B) + (r + 1 + s)))
      (fun i => sawVec r (x (p i)) = sawVec r (x i) + t i) := by
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_add]
  suffices ∀ j : B, Mostly (exp (r+1) * exp s)
      (fun i => sawVec r (x (p i)) j = sawVec r (x i) j + t i j) from
    (mostly_forall this).imp (fun _ h => funext h)
  intro j
  refine (mostly_saw (k := ⌈exp r⌉₊) (by positivity) p (fun i => x i j) (fun i => t i j)
    (fun i => congrFun (hx i) j) (by simp [ht])
    (δ := exp s) (fun i => by simpa only [norm_frac] using hb i j)).mono ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
  linarith [Nat.ceil_lt_add_one (Real.exp_pos r).le, Real.one_le_exp hr]

end SawVec

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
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

namespace Net
variable (f : Net w R)

include f

lemma range_one : 1 ≤ R := e.one_le_s.trans f.wide

lemma log_le : log (Fintype.card e.B) ≤ R := e.log_cardB.trans f.wide

lemma port_eq {v a i j} (h : f.U v a i j ≠ 0) :
    f.port (!v) i = f.port v j := by
  rw [port, port, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
  simpa only [map_mul, map_inv] using (f.active v a i j h).symm

lemma hop_eq (v i j) :
    f.hop v i j = w.action v (f.F (!v) i * (f.F v j)⁻¹) := by
  simp [hop, chart, World.action, mul_assoc]

lemma blk_move (v a i j) :
    blk (f.move v a) i j = f.U v a i j • registerMat e (f.hop v i j).val := by
  rw [hop_eq]
  rfl

lemma blk_step {m} (hm : f.Local m) (v a s t) :
    blk (m.op (.step v a)) s t =
      if s.1 = t.1 then f.U v a s.2 t.2 • registerMat e (f.hop v s.2 t.2).val
      else 0 := by
  rw [Machine.op, blk_copied, hm.step, blk_move]

end Net

lemma Net.Local.nudge {f : Net w R} {m} (hm : f.Local m) (P d) :
    f.Local (m.nudge P d) :=
  ⟨hm.handle, hm.r, hm.step⟩

namespace ClockShift
variable (f : Net w R) (d : e.SampleIdx → e.B → ℤ)

lemma bound_jump (v s) : VecSmall (-8 * R) (frac e.n (jump f d v s)) := by
  rw [jump, frac_gsmul]
  exact ((sawVec_bound _ _).gsmul (f.bounded v s.2).complex).mono (by linarith [f.log_le])

lemma bound_offset (v s) : VecSmall 0 (offset f d v s) :=
  ((bound_jump f d v s).gsmul (f.valid.P_bound v)).neg.mono (by
    linarith [f.wide, f.log_le, f.range_one])

lemma offset_eq (v s) :
    offset f d v s = -(f.chart v s.2 •
      frac e.n (sawVec (10 * R) (tick d (f.port v s.2) s.1))) := by
  rw [offset, jump, frac_gsmul, Net.chart, mul_smul]

lemma perm_fst (v s) :
    (perm f d v s).1 = slot d R (f.port v s.2) s.1 := rfl

lemma perm_u (v s) :
    (perm f d v s).1.u =
      s.1.u + (w.handle v s.2)⁻¹ • reduce e.n (jump f d v s) := by
  rw [jump, reduce_gsmul, ← mul_smul]
  have h : (w.handle v s.2)⁻¹ * glCast e.Z (f.F v s.2) = (f.port v s.2)⁻¹ := by
    simp [Net.port]
  rw [h]
  rfl

variable {m : e.Machine ℂ} (hm : f.Local m)

lemma write (m : e.Machine ℂ) (t) : Safe f d m .write t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  apply point_ext; intro z μ
  simp only [Inst.dst, Inst.src, dress_aff, Equiv.Perm.one_apply,
    ← mulVec_mulVec, reg_point, write_point, AGL.act_shift]
  rw [add_right_comm]
  rfl

include hm

lemma step (v i t) : Safe f d m (.step v i) t := by
  intro s
  simp only [Inst.src, Inst.dst, dress_aff, dress_perm, f.blk_step hm,
    f.blk_step (hm.nudge _ _), perm_snd, perm_fst]
  by_cases hu : f.U v i s.2 t.2 = 0
  · simp [hu]
  have hp := f.port_eq hu
  simp only [hp, Equiv.apply_eq_iff_eq]
  split
  case isFalse => simp
  rename_i hst
  rw [Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (_ • ·)
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, register_point, AGL.act_shift, mulVec_add,
    ← gsmul]
  rw [offset_eq, offset_eq, hst, hp, Net.hop, mul_smul, mul_smul]
  simp

lemma perm_position (v s) :
    m.position v (perm f d v s) = m.position v s + reduce e.n (jump f d v s) := by
  simp only [Machine.position, hm.handle, perm_u, perm_snd, ← gsmul,
    smul_add, smul_inv_smul]

lemma scan_at (b i t)
    (he : ((m.position true (perm f d true t) m.r).val : ℤ) =
      (m.position true t m.r).val + jump f d true t m.r) :
    Safe f d m (.scan b i) t := by
  let πt := perm f d true t
  have hc : m.scanCarry b i πt = m.scanCarry b i t + jump f d true t m.r := by
    have hx : ((m.position true πt m.r).val : ℂ) =
        ((m.position true t m.r).val : ℂ) + jump f d true t m.r := by
      exact_mod_cast he
    rw [Machine.scanCarry, Machine.scanCarry, hx,
        show πt.1.guess = t.1.guess from rfl]
    abel
  have hr (x : e.B → ℂ) : (w.P true • x) m.r = x m.r := by
    rw [hm.r]; exact f.valid.reader x
  have hd : (e.n : ℂ) * offset f d true t m.r = -(jump f d true t m.r : ℂ) := by
    rw [offset, Pi.neg_apply, hr, mul_neg, cast_mul_frac]
  unfold Safe
  rw [Machine.op, Machine.op]
  refine match_routed rfl ?_
  change reg (AGL.shift (offset f d true t)) * m.scanMat b i t =
    m.scanMat b i πt * reg (AGL.shift (offset f d true t))
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, reg_point, Machine.scan_point, AGL.act_shift]
  rw [Pi.add_apply, mul_add, hd, hc]
  rw [add_add_add_comm _ (- _), neg_add_cancel, add_zero]

lemma scan (b i) :
    Mostly (exp (-R)) (Safe f d m (.scan b i)) := by
  have hv := mostly_val (perm f d true)
    (fun t => m.position true t m.r)
    (fun t => jump f d true t m.r)
    (fun t => congrFun (perm_position f d hm true t) m.r)
    (by simp)
    (δ := exp (-8 * R))
    (fun t => by simpa only [norm_frac] using bound_jump f d true t m.r)
  exact (hv.imp (scan_at f d hm b i)).mono (Real.exp_le_exp.mpr (by linarith [f.range_one]))

lemma pulse_tick (b t) :
    tick d (f.port false t.2) (m.pulsePerm b t).1 =
      tick d (f.port false t.2) t.1 +
      reduce e.n ((f.F false t.2)⁻¹ • signed b (d t.1.tag)) := by
  rw [tick, tick, Machine.pulsePerm_S, Machine.pulsePerm_tag, hm.handle,
    add_mulVec, smul_add, reduce_gsmul, reduce_signed, map_inv]
  rw [add_right_inj]
  rw [Net.port, mul_smul]
  cases b <;> simp only [signed_false, signed_true, neg_mulVec, ← gsmul, smul_neg, smul_inv_smul]

lemma pulse_at (b t)
    (he : jump f d false (m.pulsePerm b t) = jump f d false t + signed b (d t.1.tag)) :
    Safe f d m (.pulse b) t := by
  unfold Safe
  rw [Machine.op, Machine.op]
  simp only [Inst.src, Inst.dst]
  refine match_routed ?_ ?_
  · simp only [dress_perm]
    refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
    · rw [Machine.pulsePerm_u, perm_u, perm_u, he, Machine.pulsePerm_u]
      simp only [Machine.nudge, perm_snd, Machine.pulsePerm_j,
        show (perm f d false t).1.tag = t.1.tag from rfl, hm.handle, reduce_add, reduce_signed,
        ← gsmul, smul_add, smul_signed, signed_add]
      abel
    · rw [Machine.pulsePerm_S]
      change (m.pulsePerm b t).1.S = _
      rw [Machine.pulsePerm_S]
      rfl
  · apply point_ext
    intro z μ
    simp only [dress_aff, dress_perm, ← mulVec_mulVec, reg_point, shift_point, AGL.act_shift,
      Machine.nudge, show (perm f d false t).1.tag = t.1.tag from rfl]
    rw [offset, he, frac_add, frac_signed, smul_add, smul_signed, offset]
    apply congrArg (fun z => point z μ)
    cases b <;> simp only [signed_false, signed_true] <;> abel

lemma pulse (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (b) :
    Mostly (exp (-R)) (Safe f d m (.pulse b)) := by
  have logb := f.log_le
  have hr := f.range_one
  refine Mostly.mono (Mostly.imp (mostly_sawVec (r := 10 * R) (by linarith)
    (s := -50 * R) (m.pulsePerm b)
    (fun t => tick d (f.port false t.2) t.1)
    (fun t => (f.F false t.2)⁻¹ • signed b (d t.1.tag))
    (fun t => pulse_tick f d hm b t)
    (fun t => rfl)
    ?_) ?_) (Real.exp_le_exp.mpr (by linarith))
  · intro t
    rw [frac_gsmul, frac_signed]
    exact (((hd _).signed b).gsmul (f.bounded false t.2).inv.complex).mono (by linarith)
  · intro t ht
    apply pulse_at f d hm
    rw [jump, ht, Machine.pulsePerm_j, smul_add, smul_inv_smul]
    rfl

lemma safe (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) (a : e.Inst) :
    Mostly (exp (-R)) (Safe f d m a) := by
  cases a with
  | step v i => exact mostly_all (by positivity) (step f d hm v i)
  | scan b i => exact scan f d hm b i
  | write => exact mostly_all (by positivity) (write f d m)
  | pulse b => exact pulse f d hm hd b

end ClockShift

lemma lowRank_of_match {K : Type} [Field K] {A B : e.FullMat K} {g h : e.Gauge K} {δ : ℝ}
    (hm : Mostly δ (MatchAt g h A B)) :
    LowRank (δ * Fintype.card e.Full) (twist g h A - B) := by
  obtain ⟨s, hs, hm⟩ := hm
  let bad : Finset e.Full := (s.map h.perm.toEmbedding) ×ˢ Finset.univ
  refine (LowRank.of_cols (· ∈ bad) ?_).mono ?_
  · rintro ⟨i, u⟩ ⟨j, v⟩ hj
    obtain ⟨t, rfl⟩ := h.perm.surjective j
    have ht : t ∉ s := fun ht => hj (Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, Finset.mem_univ _⟩)
    exact sub_eq_zero.mpr (congrFun (congrFun ((hm t ht).twist_eq i) u) v)
  · rw [Fintype.card_coe, Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    unfold bad
    rw [Finset.card_product, Finset.card_map, Finset.card_univ, Nat.cast_mul]
    gcongr

namespace Gauge.Tame
variable {K : Type} [NormedField K] {g h : e.Gauge K} {r q : ℝ}

lemma of_shift (hr : 0 ≤ r) (x : e.Sector → e.B → K) (hb : ∀ s, VecSmall r (x s))
    (ha : ∀ s, g.aff s = AGL.shift (x s)) : g.Tame r where
  linear s := by rw [ha]; exact GLBound.one.mono hr
  offset s := by rw [ha]; exact hb s
  offsetInv s := by rw [ha, ← AGL.shift_neg]; exact (hb s).neg

end Gauge.Tame

/-- The clock argument. An exact change of samples costs very little rank
and a small gauge change on localized moves. -/
lemma tiny_nudge {m} {f : Net w R} (hm : f.Local m)
    {d} (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i))) :
    ∃ g : e.Dress ℂ, (∀ v, (g v).Tame 0) ∧
      ∀ a, LowRank (exp (-R) * Fintype.card e.Full)
        (worn g m.op a - (m.nudge (w.P false) d).op a) :=
  ⟨ClockShift.dress f d,
    fun v => Gauge.Tame.of_shift le_rfl _ (ClockShift.bound_offset f d v) (fun _ => rfl),
    fun a => lowRank_of_match (ClockShift.safe f d hm hd a)⟩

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
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## Whole gate operations -/

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

namespace Tray

variable (v : e.Tray)

lemma localized_local (f : Net w R) (ctl) :
    f.Local (v.localized f ctl) :=
  ⟨rfl,rfl,rfl⟩

lemma localized_nudge_s841_oai (f : Net w R) (ctl) {d}
    (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i)))
    (hr : (e.s : ℝ)^50 ≤ R) :
    ∃ g : e.Dress ℂ, (∀ i, (g i).Tame 0) ∧
      ∀ op, LowRank e.dust (worn g (v.localized f ctl).op op -
        ((v.nudge (w.P false) d).localized f ctl).op op) := by
  obtain ⟨g,hg,h⟩ := tiny_nudge (v.localized_local f ctl) hd
  refine ⟨g,hg,fun op => (h op).mono ?_⟩
  unfold dust Config.rankRatio
  gcongr

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.localized_nudge_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.localized_nudge_s841_oai
