-- Prove2me | solution 1 for SqrtCDS.quantumQubit
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:49:00.023483+00:00
-- url     : https://prove2.me/submissions/f3247407-2443-423c-bb73-807e16e5807c

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery
import Lean.Elab.Tactic.ElabTerm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Theorems.hex_c9.hex_09.Thm_QuantumCDS_local_bound

-- Quantum/Interfaces.lean

section

namespace QuantumCDS

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def mass (v : Wave X Y) : ℝ := ∑ s, ∑ x, ∑ y, ‖v s x y‖ ^ 2

def classMean {n : ℕ} (b : Bool) (f : Word n → Word n → ℝ) : ℝ :=
  let cells := Finset.univ.filter fun z : Word n × Word n => ip z.1 z.2 = b
  (∑ z ∈ cells, f z.1 z.2) / cells.card

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

/-- A constant gap in optimal recovery on the two classes of inputs
forces both resources to grow. The referee knows x and y. -/
def DisclosureBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V),
      g ≤ classMean true (optimal w e) - classMean false (optimal w e) →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

variable {Z : Type} [Fintype Z]

def Effect.prob (h : Effect Z Y) (v : Z → Y → ℂ) : ℝ :=
  ∑ k, ‖∑ z, ∑ y, h.amp k z y * v z y‖ ^ 2

def decoded (v : Z → X → Y → ℂ) (d : Decoder Y) (h : Effect Z Q) : ℝ :=
  ∑ t, ∑ j : d.Env, h.prob fun z s => ∑ y, d.op.amp (s,j) y * v z t y

def delivered (w : Source L R) (p : Operations n L R X Y U V) (d : Decoders n X Y U V)
    (x y : Word n) (ξ : Z → Q → ℂ) (h : Effect Z Q) : ℝ :=
  ∑ i, w.p i * (if ip x y then decoded (p.out x y (w.state i) ξ) (d.b x y) h
    else decoded (fun z u t => p.out x y (w.state i) ξ z t u) (d.a x y) h)

def rawErrorAtMost (w : Source L R) (p : Operations n L R X Y U V)
    (d : Decoders n X Y U V) (x y : Word n) (ε : ℝ) : Prop :=
  ∀ (Z : Type) [Fintype Z] (ξ : Z → Q → ℂ), (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1 →
    ∀ h : Effect Z Q, 2 * |delivered w p d x y ξ h - h.prob ξ| ≤ ε

/-- On one-inputs a decoder must approximate the identity. On zero-inputs
a state prepared independently of the secret must simulate both messages.
The matrix of amplitudes m purifies this state with environment K. -/
def QubitErrors (w : Source L R) (p : Operations n L R X Y U V) (u v : ℝ) : Prop :=
  (∀ x y, ip x y = true → ∃ d : Decoder (U × V),
    ∀ (Z : Type) [Fintype Z] (ξ : Z → Q → ℂ), (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1 →
    ∀ h : Effect Z Q, 2 * |(∑ i, w.p i * decoded (p.out x y (w.state i) ξ) d h)
                            - h.prob ξ| ≤ u) ∧
  (∀ x y, ip x y = false → ∃ (K : Type) (_ : Fintype K) (m : K → U × V → ℂ),
    (∑ k, ∑ t, ‖m k t‖ ^ 2) = 1 ∧
    ∀ (Z : Type) [Fintype Z] (ξ : Z → Q → ℂ), (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1 →
    ∀ h : Effect Z (U × V), 2 * |(∑ i, w.p i * ∑ t, h.prob (fun z b =>
      p.out x y (w.state i) ξ z t b)) -
      (∑ i, ∑ k, h.prob (fun z b => ξ z i * m k b))| ≤ v)

def QubitBound : Prop :=
  ∀ u v : ℝ, u + v < 3 / 2 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (p : Operations n L R X Y U V),
      QubitErrors w p u v →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-- An outcome with amplitude matrix A has effect A†A. -/
def Effect.matrix (h : Effect Z Y) : Matrix (Z × Y) (Z × Y) ℂ :=
  fun i j => ∑ k, star (h.amp k i.1 i.2) * h.amp k j.1 j.2

/-- For any two output states, measuring all binary effects is equivalent to
testing the unhalved trace norm of their difference. The reference Z is arbitrary. -/
def TraceDuality : Prop :=
  ∀ (Z Y : Type) [Fintype Z] [Fintype Y] [DecidableEq Z] [DecidableEq Y]
    (ρ σ : Matrix (Z × Y) (Z × Y) ℂ), ρ.IsHermitian → σ.IsHermitian →
    ρ.trace = σ.trace → ∀ ε : ℝ, nuclear (ρ - σ) ≤ ε ↔
      ∀ h : Effect Z Y, 2 * |((ρ - σ) * h.matrix).trace.re| ≤ ε

/-- The probability formula agrees with the trace pairing on a pure input. -/
def EffectEvaluation : Prop :=
  ∀ (Z Y : Type) [Fintype Z] [Fintype Y] (h : Effect Z Y) (v : Z → Y → ℂ),
    let ρ : Matrix (Z × Y) (Z × Y) ℂ := fun i j => v i.1 i.2 * star (v j.1 j.2)
    h.prob v = (ρ * h.matrix).trace.re

def DiamondEquivalence : Prop :=
  ∀ (n : ℕ) (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (w : Source L R) (p : Operations n L R X Y U V),
    (∀ d x y ε, routingError w p d x y ε ↔ rawErrorAtMost w p d x y ε) ∧
    (∀ u v, recoveryErrors w p u v ↔ QubitErrors w p u v)

end
end QuantumCDS
end


-- Quantum/LossBasic.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

def D (s : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (s i : ℂ))

lemma D_mul (s t : I → ℝ) : D s * D t = D (fun i => s i * t i) := by
  simp [D, diagonal_mul_diagonal]

omit [Fintype I] in
lemma D_add (s t : I → ℝ) : D s + D t = D (fun i => s i + t i) := by
  simp [D, diagonal_add]

omit [Fintype I] in
lemma D_star (s : I → ℝ) : (D s)ᴴ = D s := by
  ext i j
  by_cases h : i = j <;> simp [D, h, Ne.symm]

lemma sum_singular_of_gram {M U : Matrix I I ℂ} {s : I → ℝ}
    (hu : U * Uᴴ = 1) (hs : ∀ i, 0 ≤ s i)
    (h : (M * U)ᴴ * (M * U) = D (fun i => s i ^ 2)) (f : ℝ → ℝ) :
    ∑ i, f (singular M i) = ∑ i, f (s i) := by
  have hc : (Mᴴ * M).charpoly = (D (fun i => s i ^ 2)).charpoly := by
    rw [← h, conjTranspose_mul, mul_assoc, charpoly_mul_comm Uᴴ, mul_assoc, mul_assoc, hu, mul_one]
  have hr := (posSemidef_conjTranspose_mul_self M).isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc, D, charpoly_diagonal, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) hr.symm
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Real.sqrt_sq (hs _)] at hh
    exact hh
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

end Loss
end
end QuantumCDS
end


-- Quantum/Singleton.lean

section

namespace QuantumCDS

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R]

def Source.pure (v : Pure L R) : Source L R where
  count := 1
  p := fun _ => 1
  nonneg := fun _ => by norm_num
  total := by simp
  state := fun _ => v

end
end QuantumCDS
end


-- Quantum/Monogamy.lean

section

namespace QuantumCDS

/-- A single Bell projection cannot increase the squared norm. -/
theorem bell_le_one (v : Fin 2 → Fin 2 → ℂ) :
    ‖∑ s, v s s‖ ^ 2 / 2 ≤ ∑ s, ∑ a, ‖v s a‖^2 := by
  simp only [Fin.sum_univ_two]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v 0 0) (v 1 1)) 2
  nlinarith only [h, sq_nonneg (‖v 0 0‖ - ‖v 1 1‖), sq_nonneg ‖v 0 1‖, sq_nonneg ‖v 1 0‖]

end QuantumCDS
end


-- Quantum/Decode.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Collect the two outputs of an isometric decoder. -/
private theorem preserve (d : Decoder X) (v : X → ℂ) :
    (∑ i : d.Env, ∑ a : Q, ‖∑ x, d.op.amp (a,i) x * v x‖ ^ 2) = ∑ x, ‖v x‖ ^ 2 := by
  have h := d.op.preserves v
  rw [Fintype.sum_prod_type_right] at h
  exact h

theorem score_le_mass (v : Wave X Y) (b : Decoder Y) : score v b ≤ mass v := by
  unfold score mass
  rw [sum_comm (f := fun s x => ∑ y, ‖v s x y‖ ^ 2), sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [sum_div]
  calc
    _ ≤ ∑ j : b.Env, ∑ s, ∑ z : Q, ‖∑ y, b.op.amp (z,j) y * v s x y‖ ^ 2 :=
      sum_le_sum fun j _ => bell_le_one (fun s z => ∑ y, b.op.amp (z,j) y * v s x y)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun s _ => preserve b (v s x)

end
end QuantumCDS
end


-- Quantum/Optimal.lean

section

namespace QuantumCDS

open Finset

noncomputable section

/-- Output the zero qubit and pass the input on to the environment. -/
def Decoder.discard (Y : Type) [Fintype Y] : Decoder Y := by
  classical
  refine ⟨Y, ⟨fun p y => if p.1 = 0 ∧ p.2 = y then 1 else 0, ?_⟩⟩
  intro v
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

variable {X Y : Type} [Fintype X] [Fintype Y]

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

theorem encode_mass (v : Pure L R) (a : Iso L (Q × X × U)) (b : Iso R (Y × V)) :
    mass (encode v a b) = 1 := by
  unfold mass
  simp only [Fintype.sum_prod_type, encode]
  calc
    _ = ∑ s, ∑ x, ∑ u, ∑ y, ∑ z, ‖∑ l, a.amp (s,x,u) l * ∑ r,
          b.amp (y,z) r * v.amp l r‖ ^ 2 := by
        exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ sxu : Q × X × U, ∑ yz : Y × V, ‖∑ l, a.amp sxu l * ∑ r,
          b.amp yz r * v.amp l r‖ ^ 2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ yz : Y × V, ∑ l, ‖∑ r, b.amp yz r * v.amp l r‖ ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun yz _ => a.preserves (fun l => ∑ r, b.amp yz r * v.amp l r)
    _ = 1 := by
        rw [sum_comm, ← v.normalized]
        exact sum_congr rfl fun l _ => b.preserves (v.amp l)

theorem score_nonneg (v : Wave X Y) (d : Decoder Y) : 0 ≤ score v d := by
  unfold score
  positivity

theorem recover_mem (w : Source L R) (e : Encoders n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) : recover w e x y d ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (score_nonneg _ _)
  · calc
      _ ≤ ∑ i, w.p i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((score_le_mass _ _).trans_eq (encode_mass (w.state i) (e.a x) (e.b y))) (w.nonneg i)
      _ = 1 := by simpa only [mul_one] using w.total

theorem optimal_mem (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n) :
    optimal w e x y ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Real.sSup_nonneg (by rintro _ ⟨d,rfl⟩; exact (recover_mem w e x y d).1)
  · exact csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ (by
      rintro _ ⟨d,rfl⟩; exact (recover_mem w e x y d).2)

theorem recover_le_optimal (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) : recover w e x y d ≤ optimal w e x y := by
  apply le_csSup _ (Set.mem_range_self d)
  exact ⟨1, by rintro _ ⟨d',rfl⟩; exact (recover_mem w e x y d').2⟩

end
end QuantumCDS
end


-- Quantum/Basis.lean

section

namespace QuantumCDS

namespace Compression

noncomputable section

open Finset Matrix

open scoped ComplexOrder

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

def pair (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) (j : B) : ℂ :=
  ∑ l, a.amp i l * ∑ r, b.amp j r * v l r

theorem pair_swap (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) (j : B) :
    pair a b v i j = pair b a (fun r l => v l r) j i := by
  simp only [pair, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_row (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) :
    (∑ j, ‖pair a b v i j‖ ^ 2) = ∑ r, ‖∑ l, a.amp i l * v l r‖ ^ 2 := by
  simp_rw [pair_swap a b]
  exact b.preserves (fun r => ∑ l, a.amp i l * v l r)

theorem pair_preserves (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) :
    (∑ i, ∑ j, ‖pair a b v i j‖ ^ 2) = ∑ l, ∑ r, ‖v l r‖ ^ 2 := by
  simp_rw [pair_row]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun r _ => a.preserves (fun l => v l r)

end
end Compression
end QuantumCDS
end


-- Quantum/Inputs.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {n : ℕ}

def total (b : Bool) (f : Word n → Word n → ℝ) :=
  ∑ x, ∑ y, if ip x y = b then f x y else 0

def size (n : ℕ) (b : Bool) := total b (fun (_ _ : Word n) => 1)

def side (n : ℕ) : ℝ := 2^n

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem side_sq (n : ℕ) : side n ^ 2 = 4^n := by
  rw [side, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem total_add (f : Word n → Word n → ℝ) :
    total false f + total true f = ∑ x, ∑ y, f x y := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by cases ip x y <;> simp

private def flipAt (i : Fin n) (y : Word n) : Word n :=
  fun j => if i = j then !(y j) else y j

private theorem flip_twice (i : Fin n) (y : Word n) : flipAt i (flipAt i y) = y := by
  funext j
  by_cases h : i = j <;> simp [flipAt,h]

private theorem flip_false (x y : Word n) (i : Fin n) (hx : x i = true) (hy : y i = false) :
    ip x (flipAt i y) = !(ip x y) := by
  have he : (univ.filter fun j => x j && flipAt i y j) =
      insert i (univ.filter fun j => x j && y j) := by
    ext j
    by_cases h : i = j
    · subst j; simp [flipAt,hx,hy]
    · simp [flipAt,h,Ne.symm h]
  have hi : i ∉ (univ.filter fun j => x j && y j) := by simp [hy]
  unfold ip
  rw [he, card_insert_of_notMem hi]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private theorem flip_ip (x y : Word n) (i : Fin n) (hx : x i = true) :
    ip x (flipAt i y) = !(ip x y) := by
  cases h : y i with
  | false => exact flip_false x y i hx h
  | true =>
    have he := flip_false x (flipAt i y) i hx (by simp [flipAt,h])
    rw [flip_twice] at he
    rw [he, Bool.not_not]

private theorem row_total (x : Word n) (c : ℝ) :
    (∑ y, if ip x y = false then c else 0) - (∑ y, if ip x y = true then c else 0) =
      if x = (fun _ => false) then side n * c else 0 := by
  by_cases h : x = (fun _ => false)
  · subst x
    simp [ip, side, Word]
  simp only [h, ↓reduceIte, sub_eq_zero]
  obtain ⟨i,hi⟩ : ∃ i, x i = true := by
    by_contra! h'
    exact h (funext fun i => Bool.eq_false_iff.mpr (h' i))
  let σ : Equiv.Perm (Word n) := ⟨flipAt i,flipAt i,flip_twice i,flip_twice i⟩
  rw [← Equiv.sum_comp σ (fun y => if ip x y = false then c else 0)]
  refine sum_congr rfl fun y _ => ?_
  change (if ip x (flipAt i y) = false then c else 0) = _
  rw [flip_ip _ _ _ hi]
  simp

theorem total_left (f : Word n → ℝ) :
    total false (fun x _ => f x) - total true (fun x _ => f x) =
      side n * f (fun _ => false) := by
  unfold total
  rw [← sum_sub_distrib]
  simp_rw [row_total]
  simp

theorem size_gap (n : ℕ) : size n false - size n true = side n := by
  simpa [size] using total_left (fun _ : Word n => (1:ℝ))

theorem size_sum (n : ℕ) : size n false + size n true = 4^n := by
  unfold size
  rw [total_add, ← side_sq]
  simp [side, Word, sq]

theorem size_pos (hn : 1 ≤ n) (b : Bool) : 0 < size n b := by
  have hl : 1 < side n := one_lt_pow₀ (by norm_num) (by omega)
  have he := size_sum n
  rw [← side_sq] at he
  cases b <;> nlinarith [size_gap n]

theorem classMean_eq (b) (f : Word n → Word n → ℝ) : classMean b f = total b f / size n b := by
  have he : ((univ.filter fun z : Word n × Word n => ip z.1 z.2 = b).card : ℝ) =
      size n b := by
    rw [← sum_boole, Fintype.sum_prod_type]
    rfl
  dsimp only [classMean]
  rw [he, sum_filter, Fintype.sum_prod_type]
  rfl

theorem size_classMean (hn : 1 ≤ n) (b) (f : Word n → Word n → ℝ) :
    size n b * classMean b f = total b f := by
  rw [classMean_eq, mul_div_cancel₀ _ (size_pos hn b).ne']

theorem size_false (n : ℕ) : size n false = (side n ^ 2 + side n) / 2 := by
  linarith [size_gap n, size_sum n, side_sq n]

theorem size_true (n : ℕ) : size n true = (side n ^ 2 - side n) / 2 := by
  linarith [size_gap n, size_sum n, side_sq n]

theorem bias_eq (f : Word n → Word n → ℝ) :
    bias f = (total false f - total true f) / 4^n := by
  unfold bias mean total
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by cases hxy : ip x y <;> simp [hxy]

/-- On uniform inputs, the all-zero row contributes a correction to
the difference of the two conditional means. -/
theorem bias_eq_classMeans (hn : 1 ≤ n) (f : Word n → Word n → ℝ) :
    bias f = (classMean false f - classMean true f) / 2 +
      (classMean false f + classMean true f) / (2 * side n) := by
  rw [bias_eq, ← size_classMean hn, ← size_classMean hn, size_false, size_true,
    ← side_sq]
  have hs := side_pos n
  field_simp
  ring

theorem bias_of_gap (hn : 1 ≤ n) {g : ℝ} (f : Word n → Word n → ℝ)
    (hf : ∀ x y, f x y ∈ Set.Icc (0:ℝ) 1)
    (hg : g ≤ classMean true f - classMean false f) :
    bias f ≤ -g/2 + 1/side n := by
  have hc (b : Bool) : classMean b f ≤ 1 := by
    rw [classMean_eq, div_le_one (size_pos hn b)]
    unfold size total
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases h : ip x y = b
    · simpa only [h, ↓reduceIte] using (hf x y).2
    · simp [h]
  rw [bias_eq_classMeans hn]
  refine add_le_add (by linarith) ?_
  have hs := side_pos n
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add (hc false) (hc true)) hs.le]

end
end QuantumCDS
end


-- Quantum/Reduction.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem side_threshold {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ 1 / side n ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1/ε)
  refine ⟨max 1 m, fun n hn => ⟨le_of_max_le_left hn, ?_⟩⟩
  have hs : (n : ℝ) ≤ side n := by
    unfold side
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [div_le_iff₀ (side_pos n), mul_comm]
  exact (div_le_iff₀ he).mp (hm.trans ((Nat.cast_le.mpr (le_of_max_le_right hn)).trans hs))

theorem disclosure_of_local (main : LocalBound) : DisclosureBound := by
  intro g hg
  obtain ⟨c, hc, m, H⟩ := main (g/4) (by positivity)
  obtain ⟨k, hk⟩ := side_threshold (ε := g/4) (by positivity)
  refine ⟨c, hc, max k m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  obtain ⟨hn1, hs⟩ := hk n (le_of_max_le_left hn)
  apply H n (le_of_max_le_right hn) L R X Y U V w e
  have hh := bias_of_gap hn1 (optimal w e) (optimal_mem w e) h
  exact le_trans (by linarith : g/4 ≤ -bias (optimal w e)) (neg_le_abs _)

end
end QuantumCDS
end


-- Quantum/Bell.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def halfAmp : ℂ := (Real.sqrt (1/2) : ℝ)

theorem half_sq : ‖halfAmp‖ ^ 2 = 1/2 := by
  simp [halfAmp, Real.sq_sqrt]

def bell (s i : Q) : ℂ := if i = s then halfAmp else 0

theorem bell_norm : (∑ s, ∑ i, ‖bell s i‖ ^ 2) = 1 := by
  simp [bell, Q, Fin.sum_univ_two, half_sq]
  norm_num

def bellIso (a : Iso (Q × L) (X × U)) : Iso L (Q × X × U) where
  amp := fun z l => halfAmp * a.amp z.2 (z.1,l)
  preserves := by
    intro v
    have H (s : Q) : (∑ x, ‖∑ l, a.amp x (s,l) * v l‖ ^ 2) = ∑ l, ‖v l‖ ^ 2 := by
      have h := a.preserves (fun p => if p.1 = s then v p.2 else 0)
      simp [Fintype.sum_prod_type, apply_ite] at h
      simpa only [Fintype.sum_prod_type] using h
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← mul_sum, norm_mul, mul_pow, half_sq, H]
    simp [Q]

def Operations.bellEnc (p : Operations n L R X Y U V) : Encoders n L R X Y U V :=
  ⟨fun x => bellIso (p.a x), p.b⟩

theorem Operations.out_bell (p : Operations n L R X Y U V) (x y : Word n)
    (v : Pure L R) : p.out x y v bell = p.bellEnc.wave v x y := by
  funext z t u
  simp [Operations.out, bell, ite_mul, Operations.bellEnc, Encoders.wave,
    encode, bellIso, mul_assoc, mul_sum]

private theorem contract_bell (v : Q → Q → ℂ) :
    ‖∑ s, ∑ a, bell s a * v s a‖^2 = ‖∑ s, v s s‖^2 / 2 := by
  simp only [bell, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    ← mul_sum, norm_mul, mul_pow, half_sq]
  ring

def bellTest : Effect Q Q where
  K := Unit
  amp := fun _ => bell
  contraction v := by rw [Fintype.sum_unique, contract_bell]; exact bell_le_one v

theorem bellTest_prob (v : Q → Q → ℂ) :
    bellTest.prob v = ‖∑ s, v s s‖^2 / 2 := by
  change (∑ _ : Unit, ‖∑ s, ∑ a, bell s a * v s a‖^2) = _
  rw [Fintype.sum_unique, contract_bell]

theorem bell_success : bellTest.prob bell = 1 := by
  rw [bellTest_prob]
  simp only [bell, ↓reduceIte, Fin.sum_univ_two, ← two_mul, norm_mul, mul_pow, half_sq]
  norm_num

theorem decoded_bell (v : Wave X Y) (d : Decoder Y) :
    decoded v d bellTest = score v d := by
  simp only [decoded, bellTest_prob, score, sum_div]

private theorem decoder_prob (d : Decoder Y) (j : d.Env) (v : Q → Y → ℂ) :
    ‖∑ s, ∑ y, halfAmp * d.op.amp (s,j) y * v s y‖ ^ 2 =
      ‖∑ s, ∑ y, d.op.amp (s,j) y * v s y‖ ^ 2 / 2 := by
  simp only [mul_assoc, ← mul_sum, norm_mul, mul_pow, half_sq]
  ring

def decoderTest (d : Decoder Y) : Effect Q Y where
  K := d.Env
  amp := fun j s y => halfAmp * d.op.amp (s,j) y
  contraction v := by
    simp only [decoder_prob]
    calc
      _ ≤ ∑ j : d.Env, ∑ s, ∑ a : Q, ‖∑ y, d.op.amp (a,j) y * v s y‖ ^ 2 :=
        sum_le_sum fun j _ => bell_le_one (fun s a => ∑ y, d.op.amp (a,j) y * v s y)
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        have h := d.op.preserves (v s)
        rw [Fintype.sum_prod_type_right] at h
        exact h

theorem decoderTest_prob (d : Decoder Y) (v : Q → Y → ℂ) :
    (decoderTest d).prob v =
    ∑ j : d.Env, ‖∑ s, ∑ y, d.op.amp (s,j) y * v s y‖ ^ 2 / 2 := by
  simp only [decoderTest, Effect.prob, decoder_prob]
  rfl

theorem decoderTest_score (v : Wave X Y) (d : Decoder Y) :
    (∑ t, (decoderTest d).prob (fun s y => v s t y)) = score v d := by
  simp only [decoderTest_prob, score, sum_div]

theorem simulator_quarter {K : Type} [Fintype K] (m : K → Y → ℂ)
    (hm : (∑ k, ∑ y, ‖m k y‖^2) = 1) (d : Decoder Y) :
    (∑ i, ∑ k, (decoderTest d).prob (fun z b => bell z i * m k b)) = 1/4 := by
  have H (k : K) (i : Q) (j : d.Env) :
      ‖∑ z, ∑ b, d.op.amp (z,j) b * (bell z i * m k b)‖ ^ 2 =
       1/2 * ‖∑ b, d.op.amp (i,j) b * m k b‖ ^ 2 := by
    have h : (∑ z, ∑ b, d.op.amp (z,j) b * (bell z i * m k b)) =
        halfAmp * ∑ b, d.op.amp (i,j) b * m k b := by
      rw [sum_eq_single i]
      · simp only [bell, ↓reduceIte, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      · intro z _ hzi
        simp [bell, Ne.symm hzi]
      · simp
    rw [h, norm_mul, mul_pow, half_sq]
  simp only [decoderTest_prob,H]
  rw [sum_comm]
  have hk (k : K) := d.op.preserves (m k)
  simp only [Fintype.sum_prod_type] at hk
  simp only [← sum_div, ← mul_sum, hk, hm]
  norm_num

end
end QuantumCDS
end


-- Quantum/ClassMean.lean

section

namespace QuantumCDS

open Finset

variable {n : ℕ}

theorem classMean_lower (hn : 1 ≤ n) {b : Bool} {c : ℝ} {f : Word n → Word n → ℝ}
    (h : ∀ x y, ip x y = b → c ≤ f x y) : c ≤ classMean b f := by
  rw [classMean_eq, le_div_iff₀ (size_pos hn b)]
  unfold size total
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : ip x y = b <;> simp [hxy, h]

theorem classMean_upper (hn : 1 ≤ n) {b : Bool} {c : ℝ} {f : Word n → Word n → ℝ}
    (h : ∀ x y, ip x y = b → f x y ≤ c) : classMean b f ≤ c := by
  rw [classMean_eq, div_le_iff₀ (size_pos hn b)]
  unfold size total
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : ip x y = b <;> simp [hxy, h]

end QuantumCDS
end


-- Quantum/Diamond.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem qubit_gap {u v : ℝ} (hn : 1 ≤ n) (w : Source L R)
    (p : Operations n L R X Y U V) (h : QubitErrors w p u v) :
    3/4 - (u+v)/2 ≤ classMean true (optimal w p.bellEnc) -
      classMean false (optimal w p.bellEnc) := by
  have h₁ : 1-u/2 ≤ classMean true (optimal w p.bellEnc) := by
    apply classMean_lower hn
    intro x y he
    obtain ⟨d,hd⟩ := h.1 x y he
    have ht := hd Q bell bell_norm bellTest
    simp only [Operations.out_bell, decoded_bell, bell_success] at ht
    apply le_trans _ (recover_le_optimal w p.bellEnc x y d)
    change 2 * |recover w p.bellEnc x y d - 1| ≤ u at ht
    linarith [neg_le_abs (recover w p.bellEnc x y d - 1)]
  have h₀ : classMean false (optimal w p.bellEnc) ≤ 1/4 + v/2 := by
    apply classMean_upper hn
    intro x y he
    obtain ⟨K, inst, m, hm, hs⟩ := h.2 x y he
    refine csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ ?_
    rintro _ ⟨d,rfl⟩
    have ht := hs Q bell bell_norm (decoderTest d)
    rw [simulator_quarter m hm d] at ht
    simp only [Operations.out_bell, decoderTest_score] at ht
    change 2 * |recover w p.bellEnc x y d - 1/4| ≤ v at ht
    linarith [le_abs_self (recover w p.bellEnc x y d - 1/4)]
  linarith

theorem qubit_of_disclosure (main : DisclosureBound) : QubitBound := by
  intro u v huv
  obtain ⟨c,hc,m,H⟩ := main (3/4 - (u+v)/2) (by linarith)
  refine ⟨c,hc,max 1 m,?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w p h
  exact H n (le_of_max_le_right hn) L R X Y U V w p.bellEnc
    (qubit_gap (le_of_max_le_left hn) w p h)

end
end QuantumCDS
end


-- Quantum/ChoiBasic.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

abbrev Op (K : Type) := Matrix (Q × K) (Q × K) ℂ

variable {K : Type}

def block (Z : Op K) (s t : Q) : Matrix K K ℂ := Z.submatrix (s, ·) (t, ·)

def marginal (Z : Op K) : Matrix K K ℂ := block Z 0 0 + block Z 1 1

def includeAt (s : Q) (Z : Matrix K K ℂ) : Op K :=
  fun i j => if i.1 = s ∧ j.1 = s then Z i.2 j.2 else 0

theorem marginal_apply (Z : Op K) (i j : K) :
    marginal Z i j = ∑ s, Z (s,i) (s,j) := by
  rw [Fin.sum_univ_two]
  rfl

theorem marginal_add (Z Y : Op K) : marginal (Z + Y) = marginal Z + marginal Y := by
  ext i j
  simp only [marginal_apply, Matrix.add_apply, sum_add_distrib]

theorem marginal_includeAt (s : Q) (Z : Matrix K K ℂ) : marginal (includeAt s Z) = Z := by
  ext i j
  simp [marginal_apply, includeAt]

variable [Fintype K]

theorem factor {Z : Matrix K K ℂ} (h : 0 ≤ Z) : ∃ T : Matrix K K ℂ, Tᴴ * T = Z := by
  classical
  refine ⟨CFC.sqrt Z, ?_⟩
  rw [(CFC.sqrt_nonneg Z).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Z h]

theorem trace_nonneg {Z Y : Matrix K K ℂ} (hz : 0 ≤ Z) (hy : 0 ≤ Y) :
    0 ≤ (Z * Y).trace.re := by
  obtain ⟨T, rfl⟩ := factor hz
  rw [trace_mul_cycle, trace_mul_cycle]
  exact (Complex.le_def.mp (hy.posSemidef.mul_mul_conjTranspose_same T).trace_nonneg).1

theorem includeAt_nonneg (s : Q) {Z : Matrix K K ℂ} (hz : 0 ≤ Z) :
    0 ≤ includeAt s Z := by
  classical
  let T : Matrix (Q × K) K ℂ := of fun i j => if i.1 = s ∧ i.2 = j then 1 else 0
  have he : includeAt s Z = T * Z * Tᴴ := by
    ext i j
    by_cases hi : i.1 = s <;> by_cases hj : j.1 = s <;>
      simp [includeAt, Matrix.mul_apply, T, Matrix.conjTranspose_apply, hi, hj]
  rw [he]
  exact (hz.posSemidef.mul_mul_conjTranspose_same T).nonneg

end
end Choi
end QuantumCDS
end


-- Quantum/Choi.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

variable {K E : Type} [Fintype K] [Fintype E]

private theorem sum_sq (v : K → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private theorem sum_sq_mul (A : Matrix E K ℂ) (v : K → ℂ) :
    ((∑ i, ‖∑ j, A i j * v j‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ (Aᴴ * A) *ᵥ v := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  exact sum_sq (A *ᵥ v)

private def unstack (H : Matrix E (Q × K) ℂ) : Matrix (Q × E) K ℂ :=
  of fun i u => H i.2 (i.1,u)

omit [Fintype K] in
private theorem gram_unstack (H : Matrix E (Q × K) ℂ) :
    (unstack H)ᴴ * unstack H = marginal (Hᴴ * H) := by
  ext i j
  simp only [marginal_apply, Matrix.mul_apply, Fintype.sum_prod_type, unstack, of_apply,
    conjTranspose_apply]

def rows (d : Decoder K) : Matrix d.Env (Q × K) ℂ := of fun j i => d.op.amp (i.1,j) i.2

def choi (d : Decoder K) : Op K := (rows d)ᴴ * rows d

variable [DecidableEq K]

theorem gram_iff (A : Matrix E K ℂ) :
    (∀ v : K → ℂ, ∑ i, ‖∑ j, A i j * v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2) ↔ Aᴴ * A = 1 := by
  constructor
  · intro h
    have he (v : K → ℂ) : star v ⬝ᵥ (Aᴴ * A) *ᵥ v = star v ⬝ᵥ v := by
      rw [← sum_sq_mul, h v, sum_sq]
    have hp := (posSemidef_conjTranspose_mul_self A).isHermitian
    have hi := (PosSemidef.one (n := K) (R := ℂ)).isHermitian
    refine le_antisymm (posSemidef_iff_dotProduct_mulVec.mpr ⟨hi.sub hp, ?_⟩)
      (posSemidef_iff_dotProduct_mulVec.mpr ⟨hp.sub hi, ?_⟩)
    all_goals
      intro v
      rw [sub_mulVec, dotProduct_sub, one_mulVec, he, sub_self]
  · intro h v
    apply Complex.ofReal_injective
    rw [sum_sq_mul, h, one_mulVec, sum_sq]

theorem of_marginal {W : Op K} (hw : 0 ≤ W) (hm : marginal W = 1) :
    ∃ d : Decoder K, choi d = W := by
  obtain ⟨H, rfl⟩ := factor hw
  have hh := (gram_unstack H).trans hm
  let d : Decoder K := ⟨Q × K, ⟨unstack H, (gram_iff _).mpr hh⟩⟩
  exact ⟨d,rfl⟩

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiPair.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K]

def pair (X Y : Matrix K K ℂ) : ℝ := (X*Y).trace.re

theorem pair_comm (X Y : Matrix K K ℂ) : pair X Y = pair Y X :=
  congrArg Complex.re (trace_mul_comm X Y)

theorem pair_sub (X Y Z : Matrix K K ℂ) : pair (X-Y) Z = pair X Z - pair Y Z := by
  rw [pair, sub_mul, trace_sub, Complex.sub_re]; rfl

theorem pair_sub' (X Y Z : Matrix K K ℂ) : pair X (Y-Z) = pair X Y - pair X Z := by
  rw [pair, mul_sub, trace_sub, Complex.sub_re]; rfl

theorem pair_nonneg {X Y : Matrix K K ℂ} (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ pair X Y :=
  trace_nonneg hx hy

theorem pair_mono {X Y Z : Matrix K K ℂ} (hx : 0 ≤ X) (h : Y ≤ Z) :
    pair X Y ≤ pair X Z := by
  have hh := pair_nonneg hx (sub_nonneg.mpr h)
  rwa [pair_sub',sub_nonneg] at hh

variable [DecidableEq K]

theorem pair_one (X : Matrix K K ℂ) : pair X 1 = X.trace.re := by simp [pair]

end
end Choi
end QuantumCDS
end


-- Quantum/Resolvent.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

abbrev Mat (K : Type) := Matrix K K ℂ

end
end Uniform
end QuantumCDS
end


-- Quantum/Radial.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

open Loss

variable [DecidableEq K] {P : Mat K}

def diagOf (h : P.IsHermitian) (f : K → ℝ) :=
  h.eigenvectorUnitary.val * D f * h.eigenvectorUnitary.valᴴ

theorem diag_self (h : P.IsHermitian) : diagOf h h.eigenvalues = P := by
  exact h.spectral_theorem.symm

theorem diag_one (h : P.IsHermitian) : diagOf h (fun _ => 1) = 1 := by
  have he : D (fun _ : K => 1) = 1 := by ext i j; simp [D, Matrix.one_apply, diagonal_apply]
  rw [diagOf, he, mul_one]
  exact h.eigenvectorUnitary.property.2

theorem diag_mul (h : P.IsHermitian) (f g : K → ℝ) :
    diagOf h f * diagOf h g = diagOf h (fun i => f i * g i) := by
  let V := h.eigenvectorUnitary.val
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  unfold diagOf
  rw [← D_mul, ← mul_assoc, ← mul_assoc, mul_assoc (V * D f) Vᴴ, hv, mul_one,
    mul_assoc V (D f)]

theorem diag_add (h : P.IsHermitian) (f g : K → ℝ) :
    diagOf h f + diagOf h g = diagOf h (fun i => f i + g i) := by
  rw [diagOf, diagOf, diagOf, ← D_add, Matrix.mul_add, Matrix.add_mul]

theorem diag_trace (h : P.IsHermitian) (f : K → ℝ) :
    (diagOf h f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  have hv : h.eigenvectorUnitary.valᴴ * h.eigenvectorUnitary.val = 1 :=
    h.eigenvectorUnitary.property.1
  rw [diagOf, trace_mul_comm, ← Matrix.mul_assoc, hv, one_mul, D, trace_diagonal,
    Complex.ofReal_sum]

theorem diag_nn (h : P.IsHermitian) (f : K → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ diagOf h f :=
  ((Matrix.PosSemidef.diagonal (d := fun i => (f i : ℂ)) (fun i =>
    by exact ⟨hf i, rfl⟩)).mul_mul_conjTranspose_same _).nonneg

theorem trace_sum_eigs (h : P.IsHermitian) :
    P.trace.re = ∑ i, h.eigenvalues i := by
  conv_lhs => rw [← diag_self h, diag_trace, Complex.ofReal_re]

end
end Uniform
end QuantumCDS
end


-- Quantum/HelstromSpectral.lean

section

namespace QuantumCDS.Helstrom

noncomputable section

open Matrix Choi QuantumCDS.Uniform Loss Finset

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {A : Mat K}

theorem nuclear_hermitian (ha : A.IsHermitian) :
    nuclear A = ∑ i, |ha.eigenvalues i| := by
  let V := ha.eigenvectorUnitary.val
  have hu : V * Vᴴ = 1 := ha.eigenvectorUnitary.property.2
  have hv : Vᴴ * V = 1 := ha.eigenvectorUnitary.property.1
  have he : A * V = V * D ha.eigenvalues := by
    conv_lhs => arg 1; rw [← diag_self ha]
    rw [diagOf,mul_assoc,hv,mul_one]
  have hg : (A*V)ᴴ * (A*V) = D (fun i => |ha.eigenvalues i| ^ 2) := by
    rw [he,conjTranspose_mul,D_star,mul_assoc,← mul_assoc Vᴴ,hv,one_mul,D_mul]
    simp only [sq_abs,← pow_two]
  exact sum_singular_of_gram hu (fun i => abs_nonneg (ha.eigenvalues i)) hg id

theorem positive_mass (ha : A.IsHermitian) (ht : A.trace = 0) :
    (diagOf ha (fun i => max (ha.eigenvalues i) 0)).trace.re = nuclear A / 2 := by
  have he : (∑ i, ha.eigenvalues i) = 0 := by rw [← trace_sum_eigs ha,ht,Complex.zero_re]
  rw [nuclear_hermitian ha,diag_trace,Complex.ofReal_re,eq_div_iff (by norm_num)]
  conv_rhs => rw [← add_zero (∑ i, |ha.eigenvalues i|),← he, ← sum_add_distrib]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (ha.eigenvalues i) 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h]; ring
  · rw [max_eq_left h,abs_of_nonneg h]; ring

theorem upper (ha : A.IsHermitian) (ht : A.trace = 0)
    {F : Mat K} (hf : 0 ≤ F) (hf' : F ≤ 1) : pair A F ≤ nuclear A / 2 := by
  let p := fun i => max (ha.eigenvalues i) 0
  have hp := diag_nn ha p (fun i => le_max_right _ _)
  have he : A ≤ diagOf ha p := by
    have hh := diag_nn ha (fun i => p i - ha.eigenvalues i)
      (fun _ => sub_nonneg.mpr (le_max_left _ _))
    apply le_trans (le_add_of_nonneg_right hh)
    conv_lhs => arg 1; rw [← diag_self ha]
    rw [Uniform.diag_add]
    simp only [add_sub_cancel,le_refl]
  rw [Choi.pair_comm]
  exact (pair_mono hf he).trans ((Choi.pair_comm F _).trans_le ((pair_mono hp hf').trans_eq
    ((pair_one _).trans (positive_mass ha ht))))

theorem attain (ha : A.IsHermitian) (ht : A.trace = 0) :
    ∃ F : Mat K, 0 ≤ F ∧ F ≤ 1 ∧ pair A F = nuclear A / 2 := by
  let f (i : K) : ℝ := if 0 < ha.eigenvalues i then 1 else 0
  have hf (i : K) : f i ∈ Set.Icc (0:ℝ) 1 := by unfold f; split <;> simp
  refine ⟨diagOf ha f, diag_nn ha _ (fun i => (hf i).1), ?_, ?_⟩
  · have hn := diag_nn ha (fun i => 1-f i) (fun i => sub_nonneg.mpr (hf i).2)
    apply le_trans (le_add_of_nonneg_right hn)
    rw [Uniform.diag_add]
    simpa only [add_sub_cancel] using (Uniform.diag_one ha).le
  · have he : A * diagOf ha f = diagOf ha (fun i => max (ha.eigenvalues i) 0) := by
      conv_lhs => arg 1; rw [← diag_self ha]
      rw [diag_mul]
      congr 1
      funext i
      unfold f
      split
      next h => rw [mul_one,max_eq_left h.le]
      next h => rw [mul_zero,max_eq_right (not_lt.mp h)]
    rw [pair,he,positive_mass ha ht]

end
end Helstrom
end QuantumCDS
end


-- Quantum/Helstrom.lean

section

namespace QuantumCDS

open Matrix Choi Finset

open scoped MatrixOrder ComplexOrder

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

namespace Helstrom

theorem decoder_of_effect [DecidableEq U] (F : Matrix U U ℂ) (h : 0 ≤ F) (h' : F ≤ 1) :
    ∃ d : Decoder U, block (choi d) 0 0 = F := by
  let W := includeAt 0 F + includeAt 1 (1-F)
  have hw : 0 ≤ W := add_nonneg (includeAt_nonneg _ h) (includeAt_nonneg _ (sub_nonneg.mpr h'))
  have hm : marginal W = 1 := by
    rw [marginal_add, marginal_includeAt,marginal_includeAt,add_sub_cancel]
  obtain ⟨d,hd⟩ := of_marginal hw hm
  refine ⟨d,?_⟩
  rw [hd]
  ext i j
  simp [W,block,includeAt]

end Helstrom
end QuantumCDS
end


-- Quantum/BitErrors.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def Decoder.outcome (d : Decoder Y) (s : Q) : Effect Unit Y where
  K := d.Env
  amp j _ y := d.op.amp (s,j) y
  contraction v := by
    simp only [Fintype.sum_unique]
    have hp := d.op.preserves (v ())
    rw [Fintype.sum_prod_type] at hp
    rw [← hp]
    exact single_le_sum (f := fun z : Q => ∑ j : d.Env, ‖∑ y,
      d.op.amp (z,j) y * v () y‖ ^ 2) (fun _ _ => by positivity) (mem_univ s)

end
end QuantumCDS
end


-- Quantum/TraceDuality.lean

section

namespace QuantumCDS

open Matrix Choi Finset

open scoped MatrixOrder ComplexOrder

noncomputable section

namespace Effect

variable {Z Y : Type} [Fintype Z] [Fintype Y]

def rows (h : Effect Z Y) : Matrix h.K (Z × Y) ℂ := fun k i => h.amp k i.1 i.2

theorem matrix_eq (h : Effect Z Y) : h.matrix = h.rowsᴴ * h.rows := rfl

theorem nonneg (h : Effect Z Y) : 0 ≤ h.matrix :=
  (posSemidef_conjTranspose_mul_self h.rows).nonneg

private theorem norm_sq {I : Type} [Fintype I] (v : I → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

theorem quadratic (h : Effect Z Y) (v : Z × Y → ℂ) :
    star v ⬝ᵥ h.matrix *ᵥ v = (h.prob (fun z y => v (z,y)) : ℂ) := by
  rw [matrix_eq, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, norm_sq]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, prob, rows]

theorem le_one [DecidableEq Z] [DecidableEq Y] (h : Effect Z Y) : h.matrix ≤ 1 := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨PosSemidef.one.isHermitian.sub
    h.nonneg.posSemidef.isHermitian, ?_⟩
  intro v
  rw [sub_mulVec, dotProduct_sub, one_mulVec, quadratic, norm_sq, sub_nonneg,
    Fintype.sum_prod_type]
  exact ⟨h.contraction (fun z y => v (z,y)), rfl⟩

def ofDecoder (d : Decoder (Z × Y)) : Effect Z Y where
  K := d.Env
  amp j z y := d.op.amp (0,j) (z,y)
  contraction v := by
    have hh := (d.outcome 0).contraction (fun _ i => v i.1 i.2)
    simpa only [Fintype.sum_unique, Fintype.sum_prod_type, Decoder.outcome] using! hh

theorem realize [DecidableEq Z] [DecidableEq Y] {F : Matrix (Z × Y) (Z × Y) ℂ}
    (h : 0 ≤ F) (h' : F ≤ 1) : ∃ t : Effect Z Y, t.matrix = F := by
  obtain ⟨d,hd⟩ := Helstrom.decoder_of_effect F h h'
  exact ⟨ofDecoder d, hd⟩

end Effect

theorem effect_evaluation : EffectEvaluation := by
  intro Z Y _ _ h v
  let u := fun i : Z × Y => v i.1 i.2
  change h.prob v = (vecMulVec u (star u) * h.matrix).trace.re
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec,
    Effect.quadratic, Complex.ofReal_re]

theorem trace_duality : TraceDuality := by
  intro Z Y _ _ _ _ ρ σ hρ hσ he ε
  have hh := hρ.sub hσ
  have ht : (ρ-σ).trace = 0 := by rw [trace_sub,he,sub_self]
  constructor
  · intro hn h
    have hp := Helstrom.upper hh ht h.nonneg h.le_one
    have hu := Helstrom.upper hh ht (sub_nonneg.mpr h.le_one)
      (sub_le_self (1 : Matrix (Z × Y) (Z × Y) ℂ) h.nonneg)
    rw [pair_sub',pair_one,ht,Complex.zero_re] at hu
    change 2 * |pair (ρ-σ) h.matrix| ≤ ε
    have ha : |pair (ρ-σ) h.matrix| ≤ nuclear (ρ-σ)/2 := abs_le.mpr ⟨by linarith, hp⟩
    linarith
  · intro h
    obtain ⟨F,hF,hF',hf⟩ := Helstrom.attain hh ht
    obtain ⟨t,rfl⟩ := Effect.realize hF hF'
    have hc : 2 * |pair (ρ-σ) t.matrix| ≤ ε := h t
    rw [hf] at hc
    linarith [le_abs_self (nuclear (ρ-σ)/2)]

end
end QuantumCDS
end


-- Quantum/DecodedMatrix.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

noncomputable section

variable {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y]

theorem vector_positive (v : Z → Y → ℂ) : (vectorState v).PosSemidef :=
  posSemidef_vecMulVec_self_star (fun i : Z × Y => v i.1 i.2)

theorem vector_trace (v : Z → Y → ℂ) :
    (vectorState v).trace = ((∑ z, ∑ y, ‖v z y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, vectorState, Fintype.sum_prod_type, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

theorem vector_pair (v : Z → Y → ℂ) (h : Effect Z Y) :
    h.prob v = Choi.pair (vectorState v) h.matrix :=
  effect_evaluation Z Y h v

theorem decode_positive (v : Z → X → Y → ℂ) (d : Decoder Y) :
    (decodeState v d).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ => vector_positive _

theorem decode_trace (v : Z → X → Y → ℂ) (d : Decoder Y) :
    (decodeState v d).trace = ((∑ z, ∑ t, ∑ y, ‖v z t y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [decodeState, trace_sum, vector_trace, ← Complex.ofReal_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simpa only [Fintype.sum_prod_type_right] using d.op.preserves (v z t)

theorem decoded_pair (v : Z → X → Y → ℂ) (d : Decoder Y) (h : Effect Z Q) :
    decoded v d h = Choi.pair (decodeState v d) h.matrix := by
  simp only [decoded, vector_pair, decodeState, Choi.pair, Matrix.sum_mul, trace_sum, Complex.re_sum]

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

theorem out_norm (p : Operations n L R X Y U V) (x y : Word n) (v : Pure L R)
    (ξ : Z → Q → ℂ) :
    (∑ z, ∑ t, ∑ u, ‖p.out x y v ξ z t u‖ ^ 2) = ∑ z, ∑ s, ‖ξ z s‖ ^ 2 := by
  refine sum_congr rfl fun z _ => ?_
  let a (i : Q × L) (r : R) := ξ z i.1 * v.amp i.2 r
  have he (t : X × Y) (u : U × V) :
      p.out x y v ξ z t u = Compression.pair (p.a x) (p.b y) a (t.1,u.1) (t.2,u.2) := by
    simp only [Operations.out, Compression.pair, a, Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ i, ∑ j, ‖Compression.pair (p.a x) (p.b y) a i j‖ ^ 2 := by
      simp only [he, Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ r, ‖a i r‖ ^ 2 := Compression.pair_preserves _ _ _
    _ = _ := by
      simp only [a, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
        v.normalized, mul_one]

end
end QuantumCDS
end


-- Quantum/Mixed.lean

section

namespace QuantumCDS

open Finset Matrix Choi

open scoped ComplexOrder

noncomputable section

variable {Z Y L R I : Type} [Fintype Z] [Fintype Y] [Fintype L] [Fintype R] [Fintype I]

theorem mixture_density (w : Source L R) (A : Fin w.count → Matrix I I ℂ)
    (h : ∀ i, density (A i)) : density (∑ i, w.p i • A i) := by
  refine ⟨posSemidef_sum _ fun i _ => (h i).1.smul (w.nonneg i), ?_⟩
  rw [trace_sum]
  simp only [trace_smul, fun i => (h i).2, Complex.real_smul, mul_one, ← Complex.ofReal_sum,
    w.total, Complex.ofReal_one]

theorem mixture_pair (w : Source L R) (A : Fin w.count → Matrix I I ℂ) (F : Matrix I I ℂ) :
    pair (∑ i, w.p i • A i) F = ∑ i, w.p i * pair (A i) F := by
  simp only [pair, Matrix.sum_mul, trace_sum, Complex.re_sum, Matrix.smul_mul, trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul]

variable [DecidableEq Z] [DecidableEq Y]

theorem mixed_close_iff (A B : (Z → Q → ℂ) → Matrix (Z × Y) (Z × Y) ℂ)
    (ha : ∀ ξ, (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1 → density (A ξ))
    (hb : ∀ ξ, (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1 → density (B ξ)) (ε : ℝ) :
    mixedClose A B ε ↔ ∀ ξ, (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1 → ∀ h : Effect Z Y,
      2 * |pair (A ξ) h.matrix - pair (B ξ) h.matrix| ≤ ε := by
  constructor
  · intro hm ξ hξ h
    have hu := hm (Source.pure ⟨ξ, hξ⟩)
    change nuclear ((∑ _ : Fin 1, (1:ℝ) • A ξ) - (∑ _ : Fin 1, (1:ℝ) • B ξ)) ≤ ε at hu
    simp only [Fintype.sum_unique, one_smul] at hu
    have hv := (trace_duality Z Y _ _ (ha ξ hξ).1.isHermitian (hb ξ hξ).1.isHermitian
      ((ha ξ hξ).2.trans (hb ξ hξ).2.symm) ε).mp hu h
    rw [← pair_sub]
    exact hv
  · intro h τ
    have hu := mixture_density τ (fun i => A (τ.state i).amp)
      (fun i => ha _ (τ.state i).normalized)
    have hv := mixture_density τ (fun i => B (τ.state i).amp)
      (fun i => hb _ (τ.state i).normalized)
    apply (trace_duality Z Y _ _ hu.1.isHermitian hv.1.isHermitian
      (hu.2.trans hv.2.symm) ε).mpr
    intro t
    change 2 * |pair (averageState τ A - averageState τ B) t.matrix| ≤ ε
    rw [pair_sub, averageState, averageState, mixture_pair, mixture_pair, ← sum_sub_distrib]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, τ.p i * ε := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (τ.nonneg i), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h _ (τ.state i).normalized t) (τ.nonneg i)
      _ = ε := by rw [← Finset.sum_mul, τ.total, one_mul]

end
end QuantumCDS
end


-- Quantum/MessageMatrix.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

noncomputable section

variable {L R X Y U V Z : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] [Fintype Z] {n : ℕ}

theorem message_density (w : Source L R) (p : Operations n L R X Y U V)
    (x y : Word n) (ξ : Z → Q → ℂ) (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1) :
    density (messageState w p x y ξ) := by
  refine ⟨posSemidef_sum _ fun i _ =>
    (posSemidef_sum _ fun _ _ => vector_positive _).smul (w.nonneg i), ?_⟩
  have ht (v : Pure L R) :
      (∑ t, vectorState (fun z b => p.out x y v ξ z t b)).trace = 1 := by
    simp only [trace_sum, vector_trace, ← Complex.ofReal_sum]
    rw [sum_comm, out_norm, hξ, Complex.ofReal_one]
  rw [messageState, trace_sum]
  simp only [trace_smul, ht, Complex.real_smul, mul_one, ← Complex.ofReal_sum, w.total,
    Complex.ofReal_one]

theorem message_pair (w : Source L R) (p : Operations n L R X Y U V)
    (x y : Word n) (ξ : Z → Q → ℂ) (h : Effect Z (U × V)) :
    Choi.pair (messageState w p x y ξ) h.matrix =
      ∑ i, w.p i * ∑ t, h.prob (fun z b => p.out x y (w.state i) ξ z t b) := by
  simp only [messageState, vector_pair, Choi.pair, Matrix.sum_mul, Matrix.smul_mul,
    trace_sum, trace_smul, Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul]

variable {K : Type} [Fintype K]

theorem simulated_density (m : K → Y → ℂ) (hm : (∑ k, ∑ t, ‖m k t‖ ^ 2) = 1)
    (ξ : Z → Q → ℂ) (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^ 2) = 1) :
    density (simulatedState m ξ) := by
  refine ⟨posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ => vector_positive _, ?_⟩
  simp only [simulatedState, trace_sum, vector_trace, ← Complex.ofReal_sum, norm_mul, mul_pow]
  have hi (i : Q) : (∑ k, ∑ z, ∑ t, ‖ξ z i‖ ^ 2 * ‖m k t‖ ^ 2) = ∑ z, ‖ξ z i‖ ^ 2 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, hm, mul_one]
  simp_rw [hi]
  rw [sum_comm, hξ, Complex.ofReal_one]

theorem simulated_pair (m : K → Y → ℂ) (ξ : Z → Q → ℂ) (h : Effect Z Y) :
    Choi.pair (simulatedState m ξ) h.matrix =
      ∑ i, ∑ k, h.prob (fun z b => ξ z i * m k b) := by
  simp only [simulatedState, vector_pair, Choi.pair, Matrix.sum_mul, trace_sum, Complex.re_sum]

end
end QuantumCDS
end


-- Quantum/MixedDiamond.lean

section

namespace QuantumCDS

open Finset Matrix Choi

open scoped ComplexOrder

noncomputable section

variable {L R X Y U V Z : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] [Fintype Z] {n : ℕ}

variable (w : Source L R) (p : Operations n L R X Y U V) (x y : Word n)

theorem ideal_density (ξ : Z → Q → ℂ) (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1) :
    density (vectorState ξ) :=
  ⟨vector_positive ξ, by rw [vector_trace,hξ,Complex.ofReal_one]⟩

theorem routed_density (d : Decoders n X Y U V) (ξ : Z → Q → ℂ)
    (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1) : density (routedState w p d x y ξ) := by
  apply mixture_density
  intro i
  split
  · exact ⟨decode_positive _ _, by rw [decode_trace, out_norm, hξ, Complex.ofReal_one]⟩
  · refine ⟨decode_positive _ _, ?_⟩
    rw [decode_trace]
    conv_lhs => arg 1; arg 2; ext z; rw [sum_comm]
    rw [out_norm, hξ, Complex.ofReal_one]

theorem routed_pair (d : Decoders n X Y U V) (ξ : Z → Q → ℂ) (h : Effect Z Q) :
    pair (routedState w p d x y ξ) h.matrix = delivered w p d x y ξ h := by
  rw [routedState, mixture_pair, delivered]
  refine sum_congr rfl fun i _ => ?_
  split <;> rw [decoded_pair]

theorem recovered_density (d : Decoder (U × V)) (ξ : Z → Q → ℂ)
    (hξ : (∑ z, ∑ i, ‖ξ z i‖ ^2) = 1) : density (recoveredState w p x y d ξ) := by
  apply mixture_density
  intro i
  exact ⟨decode_positive _ _, by rw [decode_trace, out_norm, hξ, Complex.ofReal_one]⟩

theorem recovered_pair (d : Decoder (U × V)) (ξ : Z → Q → ℂ) (h : Effect Z Q) :
    pair (recoveredState w p x y d ξ) h.matrix =
      ∑ i, w.p i * decoded (p.out x y (w.state i) ξ) d h := by
  rw [recoveredState, mixture_pair]
  simp only [decoded_pair]

theorem routing_iff (d : Decoders n X Y U V) (ε : ℝ) :
    routingError w p d x y ε ↔ rawErrorAtMost w p d x y ε := by
  classical
  constructor
  · intro hm Z _ ξ hξ h
    have hu := (mixed_close_iff _ _ (routed_density w p x y d) ideal_density ε).mp
      (hm Z) ξ hξ h
    rwa [routed_pair, ← vector_pair] at hu
  · intro ht Z _ _
    apply (mixed_close_iff _ _ (routed_density w p x y d) ideal_density ε).mpr
    intro ξ hξ h
    rw [routed_pair, ← vector_pair]
    exact ht Z ξ hξ h

theorem diamond_equivalence : DiamondEquivalence := by
  classical
  intro n L R X Y U V _ _ _ _ _ _ _ _ w p
  refine ⟨fun d x y ε => routing_iff w p x y d ε, ?_⟩
  intro u v
  constructor
  · rintro ⟨h₁,h₀⟩
    constructor
    · intro x y he
      obtain ⟨d,hd⟩ := h₁ x y he
      refine ⟨d, fun Z _ ξ hξ h => ?_⟩
      have hh := (mixed_close_iff _ _ (recovered_density w p x y d) ideal_density u).mp
        (hd Z) ξ hξ h
      rwa [recovered_pair, ← vector_pair] at hh
    · intro x y he
      obtain ⟨K,_,m,hm,hs⟩ := h₀ x y he
      refine ⟨K,inferInstance,m,hm,fun Z _ ξ hξ h => ?_⟩
      have hh := (mixed_close_iff _ _ (message_density w p x y)
        (simulated_density m hm) v).mp (hs Z) ξ hξ h
      rwa [message_pair, simulated_pair] at hh
  · rintro ⟨h₁,h₀⟩
    constructor
    · intro x y he
      obtain ⟨d,hd⟩ := h₁ x y he
      refine ⟨d, fun Z _ _ => ?_⟩
      apply (mixed_close_iff _ _ (recovered_density w p x y d) ideal_density u).mpr
      intro ξ hξ h
      rw [recovered_pair, ← vector_pair]
      exact hd Z ξ hξ h
    · intro x y he
      obtain ⟨K,_,m,hm,hs⟩ := h₀ x y he
      refine ⟨K,inferInstance,m,hm,fun Z _ _ => ?_⟩
      apply (mixed_close_iff _ _ (message_density w p x y) (simulated_density m hm) v).mpr
      intro ξ hξ h
      rw [message_pair, simulated_pair]
      exact hs Z ξ hξ h

end
end QuantumCDS
end


-- Proofs.lean

section

namespace QuantumCDS

theorem disclosure_bound : DisclosureBound := disclosure_of_local local_bound

theorem qubit_bound : QubitBound := qubit_of_disclosure disclosure_bound

end QuantumCDS
end

open SqrtCDS
open QuantumCDS

theorem solution : QubitLowerBound := by
  obtain ⟨c, hc, m, H⟩ := qubit_bound (1/10) (1/10) (by norm_num)
  refine ⟨c, hc, m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w p h
  exact H n hn L R X Y U V w p
    (((diamond_equivalence n L R X Y U V w p).2 _ _).mp h)
