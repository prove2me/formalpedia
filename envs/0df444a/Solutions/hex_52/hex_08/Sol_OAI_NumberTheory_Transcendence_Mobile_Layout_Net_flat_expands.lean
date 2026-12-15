-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.Net.flat_expands
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:39:07.244225+00:00
-- url     : https://prove2.me/submissions/d830c0a6-4456-44df-b017-87109eb7d9b5

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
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
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_71.hex_c8.Def_OAIQ840LP003
import Definitions.hex_08.hex_9f.Def_OAIQ840LP004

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

theorem one [DecidableEq V] [DecidableEq (S × V)] :
    Expands W (Kernel.constant B (1 : Matrix V V ℂ)) 1 := by
  classical
  apply single _ (1 : Matrix S S ℂ)
  · simp +contextual [Matrix.one_apply]
  intro i j v u
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Expands

/-! ## Kernel chains -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end

end Machine

lemma Walk.append {v w z : Bool} {l l' : List e.Inst}
    (h : Walk w z l) (h' : Walk v w l') : Walk v z (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact Walk.cons a ih

lemma walk_scanList (b : Bool) (i : e.B) : Walk false false (scanList b i) :=
  Walk.cons (.step true i) (Walk.cons (.scan b i) (Walk.cons (.step false i) (Walk.nil false)))

lemma walk_sweepList (b : Bool) : Walk false false (e.sweepList b) := by
  suffices ∀ l : List e.B, Walk false false (l.flatMap (scanList b)) from this _
  intro l
  induction l with
  | nil => exact Walk.nil _
  | cons i _ ih => exact (walk_scanList b i).append ih

lemma walk_recipe : Walk false false e.recipe := by
  unfold recipe
  refine Walk.append ?_ (Walk.cons .write (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList false)
  refine Walk.append ?_ (Walk.cons (.pulse false) (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList true)
  exact Walk.cons .write (Walk.cons (.pulse true) (Walk.nil false))

end Layout
end OAI.NumberTheory.Transcendence.Mobile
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

section

variable [CommMonoid R] [CommMonoid S]

lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

end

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

section Weight

lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h

variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)

variable [Preorder W] [IsOrderedAddMonoid W]

lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h

lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)

lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h

end Weight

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
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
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

section Map
variable [CommRing K] (φ : R →+* K)

lemma map_shiftMat (b : e.B → R) :
    (shiftMat b).map φ = shiftMat (φ ∘ b) := by
  simp only [shiftMat, map_affMat, Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  ext (i|i) <;> simp

end Map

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

@[simp] lemma twist_one : twist g g 1 = 1 := by simp [twist]

lemma twist_mul (B : e.FullMat R) (k) :
    twist g h (A * B) = twist g k A * twist k h B := by
  simp only [twist, ← mul_assoc]
  rw [mul_assoc _ k⁻¹.mat k.mat, Gauge.mat_inv_mul, mul_one]

lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]

end Twist

lemma Walk.twist_prod {v w} {li : List e.Inst} (h : Walk v w li)
    (g : e.Dress R) (ops) :
    twist (g w) (g v) (li.map ops).prod = (li.map (worn g ops)).prod := by
  induction h with
  | nil => exact twist_one _
  | cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [twist_mul _ _ _ _ (g a.src), ih]
    rfl

lemma twist_full (g : e.Dress R) (m : e.Machine R) :
    twist (g false) (g false) m.full = (e.recipe.map (worn g m.op)).prod :=
  walk_recipe.twist_prod ..

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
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
lemma frac_zero : frac n (0 : B → ℤ) = 0 := by ext; simp [frac]

open Layout

lemma reduce_signed (b) : reduce n (signed b x) = signed b (reduce n x) := by
  cases b <;> simp [reduce_neg]

lemma frac_signed (b) : frac n (signed b x) = signed b (frac n x) := by
  cases b <;> simp [frac_neg]

end Reduce

namespace Layout

variable {n : ℕ}

variable [NeZero n]

variable {e : Layout}

/-- Read formula relative to a chosen lift, phrased with the sum point. -/
lemma scan_read (m : e.Machine ℂ) (b a) {P : GL e.B ℂ}
    (h : ∀ y : e.B → ℂ, (P • y) m.r = y m.r) {t : e.Sector} {x : e.B → ℤ}
    (hx : reduce e.n x = m.position true t) (z : e.B → ℂ) :
    e.n * z m.r + m.scanCarry b a t =
      (e.n : ℂ) * (SumPoint P e.n z x m.r +
        (excess e.n x m.r - (t.1.guess b a).val)) := by
  have hz : (P⁻¹ • z) m.r = z m.r := by rw [← h (P⁻¹ • z), smul_inv_smul]
  rw [Machine.scanCarry, SumPoint, Pi.add_apply, ← gsmul, hz,
    cast_excess, hx]
  have he : (e.n : ℂ) * frac e.n (vals (m.position true t)) m.r =
      ((m.position true t m.r).val : ℂ) := by
    rw [cast_mul_frac, vals, Int.cast_natCast]
  rw [← he]
  ring

/-- Sum point in terms of the GL action. -/
lemma sumPoint_def [Fintype B] [DecidableEq B] (P : GL B ℂ) (l : ℕ) (z x) :
    SumPoint P l z x = P⁻¹ • z + frac l x := rfl

end Layout

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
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

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

namespace Net
variable (f : Net w R)

lemma act_flat (v s z) :
    ((f.flat v).aff s).act z = (f.chart v s.2)⁻¹ • z + frac e.n (f.liftPort v s) := rfl

lemma flat_worn (m : e.Machine ℂ) (a s t) :
    blk (worn f.flat m.op a) s t =
      reg ((f.flat a.dst).aff s) * blk (m.op a) s t * reg ((f.flat a.src).aff t)⁻¹ :=
  blk_twist (f.flat a.dst) (f.flat a.src) (m.op a) s t

lemma flat_eq (m : e.Machine ℂ) (a s t) {B}
    (h : reg ((f.flat a.dst).aff s) * blk (m.op a) s t =
      B * reg ((f.flat a.src).aff t)) :
    blk (worn f.flat m.op a) s t = B := by
  rw [flat_worn, h, mul_assoc, ← _root_.map_mul]; simp

lemma carried (v j) {x : e.B → ℤ} (hx : VecSmall (6 * R) (frac e.n x))
    (g : e.Carry) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j ∧ τ.carry = excess e.n x ∧ τ.guess = g := by
  have hr := f.range_one
  refine ⟨⟨f.F v j, excess e.n x, g, (f.bounded v j).mono (by linarith),
      (excess_bound hx).mono ?_⟩, rfl, rfl, rfl⟩
  rw [max_eq_right (by linarith : 0 ≤ 6 * R)]
  linarith

lemma blank (v j) :
    ∃ τ : e.Tile (7 * R), τ.frame = f.F v j := by
  obtain ⟨τ, hτ, -⟩ := f.carried v j (x := 0) (by rw [frac_zero]; exact VecSmall.zero)
    (Classical.ofNonempty)
  exact ⟨τ, hτ⟩

variable {m : e.Machine ℂ} (l : Lifts m R)

lemma colored_write : f.Colored l .write := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  obtain ⟨τ, hτ⟩ := f.blank false t.2
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, ite_eq_left rfl, flatBlock, hτ, one_smul]
  apply point_ext; intro z μ
  simp only [← mulVec_mulVec, write_point, reg_point, act_flat, smul_add, Inst.dst, Inst.src]
  rw [add_right_comm]
  rfl

variable (hm : f.Local m)
include hm

lemma colored_step (v i) : f.Colored l (.step v i) := by
  intro s t h
  rw [f.blk_step hm] at h
  have hst : s.1 = t.1 := by by_contra hn; simp [hn] at h
  have hu : f.U v i s.2 t.2 ≠ 0 := by intro hn; simp [hn] at h
  obtain ⟨τ, -⟩ := f.blank v t.2
  refine ⟨by rw [hst], τ, f.U v i s.2 t.2, ?_⟩
  apply f.flat_eq
  rw [f.blk_step hm, ite_eq_left hst, flatBlock, Matrix.mul_smul, Matrix.smul_mul, one_mul]
  apply congrArg (f.U v i s.2 t.2 • ·)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, register_point, reg_point, reg_point, act_flat, act_flat, Inst.dst,
    Inst.src, ← gsmul, hop, mul_smul, inv_smul_smul, liftPort, liftPort, f.port_eq hu, hst]

lemma colored_scan (b a) : f.Colored l (.scan b a) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.F true t.2 • f.liftPort true t
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_gsmul]
    exact ((vals_bound _).gsmul (f.bounded true t.2).complex).mono (by
      linarith [f.log_le, f.range_one])
  have hx' : reduce e.n x = m.position true t := by
    unfold x
    rw [reduce_gsmul, liftPort, reduce_vals, port, mul_smul, smul_inv_smul,
      Machine.position, hm.handle]
    rfl
  obtain ⟨τ, hτ, hc, hg⟩ := f.carried true t.2 hx (t.1.guess b a)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, Equiv.Perm.one_apply, ite_eq_left rfl, flatBlock, hτ, hc, hg, one_smul]
  apply point_ext; intro z μ
  have hr (y : e.B → ℂ) : (w.P true • y) m.r = y m.r := by
    rw [hm.r]; exact f.valid.reader y
  have hz : glCast ℂ (f.F true t.2) • (((f.flat true).aff t).act z) =
      SumPoint (w.P true) e.n z x := by
    unfold x
    rw [act_flat, chart, _root_.mul_inv_rev, mul_smul, smul_add, smul_inv_smul, sumPoint_def,
      frac_gsmul]
  rw [Inst.dst, Inst.src, ← mulVec_mulVec, ← mulVec_mulVec, Machine.scan_point, reg_point,
    reg_point, read_point, ← mulVec_mulVec, ← gsmul, hz, Machine.scanM_mulVec,
    scan_read m b a hr hx', mul_add, add_smul]

lemma colored_pulse (b) : f.Colored l (.pulse b) := by
  intro s t h
  rw [Machine.op, blk_routed] at h
  have hst : s = m.pulsePerm b t := by by_contra hn; simp [hn] at h
  subst s
  let x := f.liftPort false t + (f.F false t.2)⁻¹ • signed b (l.x t.1.tag)
  have hx : VecSmall (6 * R) (frac e.n x) := by
    unfold x
    rw [frac_add, frac_gsmul, frac_signed]
    exact ((vals_bound _).add (((l.bounded _).signed b).gsmul (f.bounded false t.2).inv.complex)).mono
      (by
        rw [← max_add_add_right]
        apply max_le <;> linarith [f.log_le, f.range_one])
  have hx' : f.liftPort false (m.pulsePerm b t) = vals (reduce e.n x) := by
    unfold x
    rw [reduce_add, reduce_gsmul, reduce_signed, l.lifts, map_inv,
      liftPort, liftPort, reduce_vals, Machine.pulsePerm_j, Machine.pulsePerm_u, hm.handle,
      smul_add, smul_signed, ← gsmul]
    rw [port, mul_smul, mul_smul, smul_inv_smul, smul_signed]
  obtain ⟨τ, hτ, hc, -⟩ := f.carried false t.2 hx (Classical.ofNonempty)
  refine ⟨rfl, τ, 1, ?_⟩
  apply f.flat_eq
  rw [Machine.op, blk_routed, ite_eq_left rfl, flatBlock, one_smul]
  have he : (fun i => (τ.carry i : ℂ)) =
      frac e.n (f.liftPort false (m.pulsePerm b t)) - frac e.n x := by
    rw [hx', hc]
    exact funext (cast_excess x)
  apply point_ext; intro z μ
  rw [← mulVec_mulVec, ← mulVec_mulVec, shift_point, reg_point, reg_point, shift_point,
    Inst.dst, Inst.src, act_flat, act_flat, Machine.pulsePerm_j, Tile.addend, hτ, he]
  apply congrArg (fun z => point z μ)
  unfold x
  simp only [chart, Lifts.point, sumPoint_def, frac_add, frac_gsmul, frac_signed,
    signed_add, smul_add, smul_signed, _root_.mul_inv_rev, map_inv, mul_smul]
  abel

lemma flat_colored (a s t) (h : blk (worn f.flat m.op a) s t ≠ 0) :
    s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a := by
  have h0 : blk (m.op a) s t ≠ 0 := fun he => h (by rw [flat_worn, he, mul_zero, zero_mul])
  suffices f.Colored l a from this s t h0
  cases a with
  | write => exact f.colored_write l
  | step v i => exact f.colored_step l hm v i
  | scan b a => exact f.colored_scan l hm b a
  | pulse b => exact f.colored_pulse l hm b

end Net
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n

lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _

end Graded

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Polynomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Compiler.Kernel.size_transpose _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomiality after localization

This file handles two uses of low degree.

* In flat gauges, produce the expansion used for terminal behavior.
* For amplification of good behavior, show polynomial dependence
  of an entire sample-sliced recipe on the sample grid coordinates
  after labels have been made zero (at a fine localization). Here
  degree relative to row degree matters, for resampling with a
  prescribed number of samples.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction
open Compiler (Kernel Expands)
open MvPolynomial (totalDegree eval C)

variable {e : Layout}

namespace BlockDeg
variable {A B : e.PBlock} {k l : ℕ}

lemma shift {z : e.B → e.Coeff} (hz : ∀ i, (z i).totalDegree ≤ k) :
    BlockDeg k (shiftMat z) where
  triangular _ _ h := degree_le_of_affMat h
  row m n := by
    rw [shiftMat, affMat]
    apply totalDegree_subMat_le
    intro i
    apply coeff_affine_prop (fun f => totalDegree f ≤ k) (by simp)
    · intro j
      rw [Matrix.one_apply]
      split <;> simp
    · cases i <;> simp [hz]

end BlockDeg

lemma shiftPoly_deg (A : Matrix e.B e.B ℂ) (b c) :
    BlockDeg 1 (shiftPoly A b c) :=
  BlockDeg.shift (totalDegree_affine_le _ _)

lemma eval_shiftPoly (A : Matrix e.B e.B ℂ) (b c) (x : e.B → ℂ) :
    (shiftPoly A b c).map (eval x) = shiftMat (signed b (A *ᵥ x) + c) := by
  rw [shiftPoly, map_shiftMat]
  congr 1
  funext i
  rw [Function.comp_apply, eval_affine]
  cases b <;> simp [neg_mulVec]

/-! ## Flat block expansion -/

lemma eval_const {I J : Type} (A : Matrix I J ℂ) (x : e.B → ℂ) :
    (A.map C).map (eval x) = A := by ext; simp

lemma expands_of_colored {S B U V : Type} {W : S → B → ℂ}
    {K : Kernel B V U} {A : Matrix (S × V) (S × U) ℂ}
    (h : ∀ i j, blk A i j ≠ 0 → W i = W j ∧
      ∃ (t : K.Tag) (c : ℂ), blk A i j = c • (K.ker t).map (eval (W j))) :
    Expands W K A := by
  classical
  have he (i j : S) : ∃ f : K.Tag → ℂ, (∀ t, f t ≠ 0 → W i = W j) ∧
      ∀ v u, blk A i j v u = ∑ t, f t * eval (W i) (K.ker t v u) := by
    by_cases hz : blk A i j = 0
    · exact ⟨fun _ => 0, by simp, by simp [hz]⟩
    obtain ⟨hw, t, c, hb⟩ := h i j hz
    exact ⟨fun x => if t = x then c else 0, fun _ _ => hw, by simp [hb, ite_mul, hw]⟩
  choose f hf heq using he
  exact ⟨fun t => Matrix.of (fun i j => f i j t), fun t i j => hf i j t, heq⟩

lemma flat_poly (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (a) :
    ∃ Q : e.PBlock, (∀ i j, (Q i j).totalDegree ≤ e.deg) ∧
      ∀ W, Q.map (eval W) = flatBlock m P t W a := by
  cases a
  case pulse b =>
    refine ⟨shiftPoly (glCast ℂ t.frame)⁻¹.val b (fun i => t.carry i), ?_, ?_⟩
    · intro i j
      exact ((shiftPoly_deg ..).row i j).trans (by simpa using i.le)
    · intro W
      rw [eval_shiftPoly, flatBlock, Tile.addend, smul_signed, gsmul]
  all_goals
    simp only [flatBlock]
    refine ⟨Matrix.map _ C, ?_, fun W => eval_const _ W⟩
    simp

namespace Net
variable {w : e.WorldData} {R : ℝ} (f : Net w R) {m : e.Machine ℂ}

lemma opcode_expands (l : Lifts m R) (hm : f.Local m) (a) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg e.deg ∧
      K.size = Fintype.card (e.Tile (7 * R)) ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K (worn f.flat m.op a) := by
  choose Q hq he using fun t : e.Tile (7 * R) => flat_poly m (w.P false) t a
  refine ⟨⟨_, Q⟩, hq, rfl, expands_of_colored ?_⟩
  intro i j h
  obtain ⟨hw, t, c, hb⟩ := f.flat_colored l hm a i j h
  rw [← he] at hb
  exact ⟨congrArg _ hw, t, c, hb⟩

lemma flat_expands_oai (l : Lifts m R) (hm : f.Local m) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg (e.recipe.length * e.deg) ∧
      K.size = (Fintype.card (e.Tile (7 * R))) ^ e.recipe.length ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K
        (twist (f.flat false) (f.flat false) m.full) := by
  rw [twist_full]
  generalize e.recipe = li
  induction li with
  | nil =>
    simp only [List.length_nil, zero_mul, pow_zero, List.map_nil, List.prod_nil]
    exact ⟨Kernel.constant _ 1, Kernel.constant_lowDeg _ _, Kernel.size_constant .., Expands.one⟩
  | cons a li ih =>
    obtain ⟨K, dk, sk, hk⟩ := f.opcode_expands l hm a
    obtain ⟨L, dl, sl, hl⟩ := ih
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ e.deg]
    exact ⟨_, dk.mul dl, by rw [Kernel.size_mul, sk, sl, pow_succ'], hk.mul hl⟩

end Net

/-! ## Zero-label family and slicing by sample -/

/-! ## Resampling the clean slices -/

open MatrixApprox

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.Net.flat_expands_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.Net.flat_expands_oai
