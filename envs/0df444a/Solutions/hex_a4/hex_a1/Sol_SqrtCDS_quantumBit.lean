-- Prove2me | solution 1 for SqrtCDS.quantumBit
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:48:59.909853+00:00
-- url     : https://prove2.me/submissions/7f669d7a-ff74-4dc6-bf0b-bacca42c3dd0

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

def bitGuess (w : Source L R) (e : BitEncoders n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) : ℝ :=
  (∑ s, bitCorrect w e x y d s) / 2

/-- Twice the optimal probability of guessing a fair secret minus one.
The decoder can depend on both inputs but receives only the messages. -/
def bitDistance (w : Source L R) (e : BitEncoders n L R X Y U V)
    (x y : Word n) : ℝ :=
  2 * sSup (Set.range (bitGuess w e x y)) - 1

def BitBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : BitEncoders n L R X Y U V),
      g ≤ classMean true (bitDistance w e) - classMean false (bitDistance w e) →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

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

def V (M : Matrix I I ℂ) : Matrix I I ℂ :=
  (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary

lemma V_star (M : Matrix I I ℂ) : V M * (V M)ᴴ = 1 :=
  Unitary.coe_mul_star_self _

lemma star_V (M : Matrix I I ℂ) : (V M)ᴴ * V M = 1 :=
  Unitary.coe_star_mul_self _

lemma sn (M : Matrix I I ℂ) (i : I) : 0 ≤ singular M i :=
  Real.sqrt_nonneg _

lemma gram (M : Matrix I I ℂ) :
    (M * V M)ᴴ * (M * V M) = D (fun i => singular M i ^ 2) := by
  let h := posSemidef_conjTranspose_mul_self M
  have he := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at he
  rw [conjTranspose_mul, ← mul_assoc, mul_assoc (V M)ᴴ, show V M =
    (h.isHermitian.eigenvectorUnitary : Matrix I I ℂ) from rfl, he]
  unfold D
  congr 1
  funext i
  simp only [singular, Real.sq_sqrt (h.eigenvalues_nonneg i)]
  rfl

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

lemma sum_singular_smul (c : ℂ) (M : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (c • M) i) = ∑ i, f (‖c‖ * singular M i) := by
  apply sum_singular_of_gram (V_star M) (fun i => mul_nonneg (norm_nonneg c) (sn M i))
  have hc : star c * c = (↑(‖c‖ ^ 2) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [smul_mul_assoc, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    hc, gram]
  ext i j
  by_cases h : i = j <;> simp [D, h, mul_pow]

end Loss

open Loss

lemma nuclear_smul (c : ℂ) (M : Matrix I I ℂ) : nuclear (c • M) = ‖c‖ * nuclear M := by
  simpa only [nuclear, Finset.mul_sum, id_eq] using sum_singular_smul c M id

end
end QuantumCDS
end


-- Quantum/LossPolar.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

lemma product {A B : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 := by
  calc
    _ ≤ ‖A‖ * ‖B‖ := l2_opNorm_mul A B
    _ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma entry_re {A : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (i j : I) : (A i j).re ≤ 1 := by
  have hb := (PiLp.norm_apply_le _ i).trans (l2_opNorm_mulVec A (EuclideanSpace.single j 1))
  have hc : ‖A i j‖ ≤ ‖A‖ := by
    simpa [EuclideanSpace.single, mulVec_single_one, col] using hb
  exact (Complex.re_le_norm _).trans (hc.trans ha)

lemma D_norm {s : I → ℝ} (h : ∀ i, |s i| ≤ 1) : ‖D s‖ ≤ 1 := by
  rw [D, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  simpa [Real.norm_eq_abs] using h

lemma norm_of_gram {A : Matrix I I ℂ} (h : ‖Aᴴ * A‖ ≤ 1) : ‖A‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose_mul_self] at h
  nlinarith

lemma V_norm (M : Matrix I I ℂ) : ‖V M‖ ≤ 1 := by
  apply norm_of_gram
  rw [star_V]
  simpa [D] using (D_norm (s := fun _ : I => 1) (by simp))

lemma vanishes (M : Matrix I I ℂ) (s : I → ℝ) (h : ∀ i, singular M i * s i = 0) :
    M * V M * D s = 0 := by
  apply conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul, D_star, ← mul_assoc, mul_assoc (D s), gram, D_mul, D_mul]
  have hz : (fun i => (s i * singular M i ^ 2) * s i) = (fun _ => (0 : ℝ)) := by
    funext i
    rw [sq, mul_assoc, mul_assoc, h, mul_zero, mul_zero]
  rw [hz]
  simp [D]

def U (M : Matrix I I ℂ) : Matrix I I ℂ :=
  M * V M * D (fun i => (singular M i)⁻¹)

lemma star_U_M (M : Matrix I I ℂ) : (U M)ᴴ * (M * V M) = D (singular M) := by
  rw [U, conjTranspose_mul, D_star, mul_assoc, gram, D_mul]
  congr 1
  funext i
  by_cases h : singular M i = 0
  · simp [h]
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

lemma U_norm (M : Matrix I I ℂ) : ‖U M‖ ≤ 1 := by
  apply norm_of_gram
  conv_lhs => arg 1; rhs; unfold U
  rw [← mul_assoc, star_U_M, D_mul]
  apply D_norm
  intro i
  by_cases h : singular M i = 0
  · simp [h]
  · simp [mul_inv_cancel₀ h]

lemma U_mul (M : Matrix I I ℂ) : U M * D (singular M) = M * V M := by
  rw [U, mul_assoc, D_mul]
  apply sub_eq_zero.mp
  conv_lhs => rhs; rw [← mul_one (M * V M)]
  rw [← mul_sub]
  have hD : D (fun i => (singular M i)⁻¹ * singular M i) - 1 =
      D (fun i => (singular M i)⁻¹ * singular M i - 1) := by
    conv_lhs => rhs; rw [← diagonal_one]
    simp only [D, diagonal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hD]
  apply vanishes
  intro i
  by_cases h : singular M i = 0
  · simp [h]
  · simp [inv_mul_cancel₀ h]

def form (M : Matrix I I ℂ) (s : I → ℝ) : Matrix I I ℂ :=
  U M * D s * (V M)ᴴ

lemma reconstruct (M : Matrix I I ℂ) : form M (singular M) = M := by
  rw [form, U_mul, mul_assoc, V_star, mul_one]

lemma trace_D (s : I → ℝ) (A : Matrix I I ℂ) :
    ((D s * A).trace).re = ∑ i, s i * (A i i).re := by
  simp [D, trace, diag, diagonal_mul, Complex.re_sum]

lemma trace_form_le {M W : Matrix I I ℂ} {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hw : ‖W‖ ≤ 1) : ((W * form M s).trace).re ≤ ∑ i, s i := by
  rw [form, ← mul_assoc, ← mul_assoc, trace_mul_comm _ (V M)ᴴ, ← mul_assoc,
    trace_mul_comm _ (D s), trace_D]
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hs i) ?_
  apply entry_re
  apply product
  · rw [l2_opNorm_conjTranspose]
    exact V_norm M
  · exact product hw (U_norm M)

def polar (M : Matrix I I ℂ) : Matrix I I ℂ := V M * (U M)ᴴ

lemma polar_norm (M : Matrix I I ℂ) : ‖polar M‖ ≤ 1 := by
  apply product (V_norm M)
  rw [l2_opNorm_conjTranspose]
  exact U_norm M

lemma polar_trace (M A : Matrix I I ℂ) :
    ((polar M * M * A).trace).re =
      ∑ i, singular M i * (((V M)ᴴ * A * V M) i i).re := by
  have h : (U M)ᴴ * M = D (singular M) * (V M)ᴴ := by
    rw [← star_U_M, mul_assoc, mul_assoc, V_star, mul_one]
  rw [polar, mul_assoc (V M), h, mul_assoc (V M), trace_mul_comm (V M), mul_assoc,
    mul_assoc, trace_D]
  simp only [mul_assoc]

lemma polar_nuclear (M : Matrix I I ℂ) : ((polar M * M).trace).re = nuclear M := by
  simpa [star_V, nuclear] using polar_trace M 1

end Loss

open Loss

lemma re_trace_mul_le_nuclear {W : Matrix I I ℂ} (hw : ‖W‖ ≤ 1) (M : Matrix I I ℂ) :
    ((W * M).trace).re ≤ nuclear M := by
  simpa only [reconstruct, nuclear] using trace_form_le (M := M) (sn M) hw

lemma nuclear_add_le (A B : Matrix I I ℂ) :
    nuclear (A+B) ≤ nuclear A + nuclear B := by
  have hw := polar_norm (A+B)
  rw [← polar_nuclear (A+B), mul_add, trace_add, Complex.add_re]
  exact add_le_add (re_trace_mul_le_nuclear hw A) (re_trace_mul_le_nuclear hw B)

end
end QuantumCDS
end


-- Quantum/Spectrum.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

variable {L R : Type} [Fintype L] [Fintype R]

theorem density_psd (w : Source L R) : w.density.PosSemidef := by
  let v : Fin w.count → L × R → ℂ := fun i z => (w.state i).amp z.1 z.2
  have he : w.density = ∑ i, w.p i • vecMulVec (v i) (star (v i)) := by
    ext x y
    simp only [Source.density, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      Complex.real_smul, mul_assoc, v]
  rw [he]
  exact posSemidef_sum _ fun i _ =>
    (posSemidef_vecMulVec_self_star _).smul (w.nonneg i)

theorem density_trace (w : Source L R) : w.density.trace = 1 := by
  unfold Matrix.trace
  simp only [diag_apply, Source.density]
  rw [sum_comm]
  calc
    _ = ∑ i, (w.p i : ℂ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← mul_sum, ← Complex.ofReal_sum, (w.state i).normalized, Complex.ofReal_one, mul_one]
    _ = 1 := by rw [← Complex.ofReal_sum, w.total, Complex.ofReal_one]

theorem left_psd (w : Source L R) : (left w).PosSemidef := by
  have he : left w = ∑ r : R, w.density.submatrix (fun i => (i,r)) (fun i => (i,r)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  exact posSemidef_sum _ fun _ _ => (density_psd w).submatrix _

theorem right_psd (w : Source L R) : (right w).PosSemidef := by
  have he : right w = ∑ l : L, w.density.submatrix (fun i => (l,i)) (fun i => (l,i)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  exact posSemidef_sum _ fun _ _ => (density_psd w).submatrix _

theorem left_trace (w : Source L R) : (left w).trace = 1 := by
  have h := density_trace w
  unfold Matrix.trace at h
  rw [Fintype.sum_prod_type] at h
  exact h

theorem right_trace (w : Source L R) : (right w).trace = 1 := by
  have h := density_trace w
  unfold Matrix.trace at h
  rw [Fintype.sum_prod_type_right] at h
  exact h

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem spectrum_sum (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ i, hp.isHermitian.eigenvalues i = 1 := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  exact ht

end QuantumCDS
end


-- Quantum/EstimateBounds.lean

section

namespace QuantumCDS.Estimate

open Matrix Finset

open scoped Kronecker

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I]

lemma nuclear_sub_le (M N : Matrix I I ℂ) : nuclear (M-N) ≤ nuclear M + nuclear N := by
  have hn : nuclear (-N) = nuclear N := by simpa using nuclear_smul (-1) N
  simpa only [sub_eq_add_neg, hn] using nuclear_add_le M (-N)

end
end Estimate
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


-- Quantum/Output.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

open Matrix

open scoped ComplexOrder

namespace Output

def gram (z : A → ℂ) : Matrix A A ℂ := vecMulVec z (star z)

end Output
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

theorem choi_nonneg (d : Decoder K) : 0 ≤ choi d :=
  (posSemidef_conjTranspose_mul_self _).nonneg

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

theorem choi_marginal (d : Decoder K) : marginal (choi d) = 1 := by
  rw [choi, ← gram_unstack]
  exact (gram_iff _).mp d.op.preserves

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

theorem outcome_nonneg (d : Decoder U) (s : Q) : 0 ≤ block (choi d) s s :=
  ((choi_nonneg d).posSemidef.submatrix (s, ·)).nonneg

theorem outcome_le [DecidableEq U] (d : Decoder U) : block (choi d) 0 0 ≤ 1 :=
  (le_add_of_nonneg_right (outcome_nonneg d 1)).trans_eq (choi_marginal d)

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

theorem gram_prob (d : Decoder U) (s : Q) (v : U → ℂ) :
    pair (Output.gram v) (block (choi d) s s) =
      ∑ j : d.Env, ‖∑ i, d.op.amp (s,j) i * v i‖ ^ 2 := by
  have he : (Output.gram v * block (choi d) s s).trace =
      ((∑ j : d.Env, ‖∑ i, d.op.amp (s,j) i * v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Output.gram,vecMulVec_apply,
      Pi.star_apply,block,submatrix_apply,choi,rows,of_apply,conjTranspose_apply,
      Finset.mul_sum,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,← Complex.star_def,
      star_sum, star_mul, Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring
  rw [pair,he,Complex.ofReal_re]

private theorem wave_trace (e : BitEncoders n L R X Y U V) (x y : Word n) (s : Q)
    (v : Pure L R) : (∑ t, ∑ u, ‖e.wave v x y s t u‖ ^ 2) = 1 := by
  refine Eq.trans ?_ ((Compression.pair_preserves (e.a x s) (e.b y s) v.amp).trans v.normalized)
  simp only [Fintype.sum_prod_type, BitEncoders.wave, Compression.pair]
  exact sum_congr rfl fun _ _ => sum_comm

variable (w : Source L R) (e : BitEncoders n L R X Y U V) (x y : Word n)

theorem message_expand (s : Q) :
    bitMessage w e x y s = ∑ h, w.p h • ∑ t, Output.gram (e.wave (w.state h) x y s t) := by
  ext i j
  simp only [bitMessage,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Output.gram,
    vecMulVec_apply,Pi.star_apply]

theorem message_density (s : Q) : density (bitMessage w e x y s) := by
  rw [message_expand]
  refine ⟨posSemidef_sum _ fun h _ =>
    (posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _).smul (w.nonneg h), ?_⟩
  have he (v : Pure L R) :
      (∑ t, Output.gram (e.wave v x y s t)).trace = 1 := by
    have hh := congrArg Complex.ofReal (wave_trace e x y s v)
    simp only [Complex.ofReal_sum,Complex.ofReal_one,← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self] at hh
    rw [trace_sum]
    simp only [Output.gram,trace_vecMulVec,dotProduct,Pi.star_apply,Complex.star_def]
    simpa only [mul_comm] using hh
  rw [trace_sum]
  simp only [trace_smul,he,Complex.real_smul,mul_one,← Complex.ofReal_sum,w.total,Complex.ofReal_one]

theorem correct_eq (d : Decoder (U × V)) (s : Q) :
    bitCorrect w e x y d s = pair (bitMessage w e x y s) (block (choi d) s s) := by
  rw [message_expand,pair,Matrix.sum_mul,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul,Complex.real_smul,Complex.re_ofReal_mul,Matrix.sum_mul,
    trace_sum,Complex.re_sum]
  exact congrArg (w.p i * ·) (sum_congr rfl fun t _ => (gram_prob d s _).symm)

variable [DecidableEq U] [DecidableEq V]

theorem guess_eq (d : Decoder (U × V)) :
    bitGuess w e x y d = (1 + pair (bitMessage w e x y 0 - bitMessage w e x y 1)
      (block (choi d) 0 0)) / 2 := by
  have hh : block (choi d) 1 1 = 1 - block (choi d) 0 0 :=
    (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (choi_marginal d)))
  rw [bitGuess,Fin.sum_univ_two,correct_eq,correct_eq,hh,pair_sub',pair_one,
    (message_density w e x y 1).2,Complex.one_re,pair_sub]
  ring

theorem optimum :
    sSup (Set.range (bitGuess w e x y)) =
      (1 + nuclear (bitMessage w e x y 0 - bitMessage w e x y 1) / 2) / 2 := by
  let A := bitMessage w e x y 0 - bitMessage w e x y 1
  have h0 := message_density w e x y 0
  have h1 := message_density w e x y 1
  have ha : A.IsHermitian := h0.1.isHermitian.sub h1.1.isHermitian
  have ht : A.trace = 0 := by unfold A; rw [trace_sub,h0.2,h1.2,sub_self]
  have hmax : ∀ r ∈ Set.range (bitGuess w e x y), r ≤ (1+nuclear A/2)/2 := by
    rintro _ ⟨d,rfl⟩
    rw [guess_eq]
    exact div_le_div_of_nonneg_right
      (add_le_add_right (upper ha ht (outcome_nonneg d 0) (outcome_le d)) _) (by norm_num)
  obtain ⟨F,hF,hF',he⟩ := attain ha ht
  obtain ⟨d,hd⟩ := decoder_of_effect F hF hF'
  refine le_antisymm (csSup_le ⟨_,d,rfl⟩ hmax)
    (le_trans ?_ (le_csSup ⟨_,hmax⟩ (Set.mem_range_self d)))
  rw [guess_eq,hd,he]

end Helstrom

theorem bitDistance_eq (w : Source L R) (e : BitEncoders n L R X Y U V)
    (x y : Word n) [DecidableEq U] [DecidableEq V] :
    bitDistance w e x y = nuclear (bitMessage w e x y 0 - bitMessage w e x y 1) / 2 := by
  rw [bitDistance,Helstrom.optimum]
  ring

end QuantumCDS
end


-- Quantum/BitEntropy.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

noncomputable section

namespace Selector

variable {I : Type} [Fintype I]

def duplicate (ρ : Matrix I I ℂ) : Matrix (I × Q) (I × Q) ℂ :=
  blockDiagonal fun _ : Q => (2 : ℂ)⁻¹ • ρ

variable [DecidableEq I] {ρ : Matrix I I ℂ}

/-- Sum a function over the eigenvalues using a supplied characteristic
polynomial. This avoids choosing an ordering of the repeated eigenvalues. -/
private theorem spectral_sum (h : ρ.IsHermitian) (a : I → ℝ)
    (hc : ρ.charpoly = (diagonal (fun i => (a i : ℂ))).charpoly) (f : ℝ → ℝ) :
    ∑ i, f (h.eigenvalues i) = ∑ i, f (a i) := by
  have hr := h.roots_charpoly_eq_eigenvalues
  rw [hc, charpoly_diagonal, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C] at hr
    have hh := congrArg (fun m : Multiset ℂ => (m.map fun z => f z.re).sum) hr
    simp only [Multiset.bind_singleton, Multiset.map_map] at hh
    exact hh.symm
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem charpoly_duplicate (h : ρ.IsHermitian) :
    (duplicate ρ).charpoly =
    (diagonal (fun i : I × Q => ((h.eigenvalues i.1 / 2 : ℝ) : ℂ))).charpoly := by
  let W : Matrix I I ℂ := h.eigenvectorUnitary
  let d : I → ℂ := fun i => ((h.eigenvalues i / 2 : ℝ) : ℂ)
  have he : (2 : ℂ)⁻¹ • ρ = W * diagonal d * star W := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    have hd : (2 : ℂ)⁻¹ • diagonal (RCLike.ofReal ∘ h.eigenvalues) = diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [d, div_eq_mul_inv, mul_comm]
      · simp [hij]
    rw [hd]
  let B := blockDiagonal fun _ : Q => W
  let D := blockDiagonal fun _ : Q => diagonal d
  have hu : star B * B = 1 := by
    unfold B
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have hw : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simp only [hw]
    exact blockDiagonal_one
  have hm : duplicate ρ = B * D * star B := by
    unfold duplicate B D
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_mul, he]
    rfl
  rw [hm, charpoly_mul_comm, ← mul_assoc, hu, one_mul]
  unfold D
  rw [blockDiagonal_diagonal]

private theorem term (t : ℝ) :
    -(t/2 * Real.logb 2 (t/2)) + -(t/2 * Real.logb 2 (t/2)) =
    -(t * Real.logb 2 t) + t := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Real.logb_div ht (by norm_num), Real.logb_self_eq_one (by norm_num)]
  ring

theorem entropy_duplicate (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    entropy (duplicate ρ) = entropy ρ + 1 := by
  have hh : (duplicate ρ).IsHermitian := by
    have hh' : ((2 : ℂ)⁻¹ • ρ).IsHermitian :=
      hp.isHermitian.smul (by simp [IsSelfAdjoint])
    unfold IsHermitian duplicate
    rw [blockDiagonal_conjTranspose, hh'.eq]
  rw [entropy, dif_pos hh, entropy, dif_pos hp.isHermitian]
  rw [spectral_sum hh (fun i : I × Q => hp.isHermitian.eigenvalues i.1 / 2)
    (charpoly_duplicate hp.isHermitian) (fun t => -(t * Real.logb 2 t)), Fintype.sum_prod_type]
  simp only [Q, Fin.sum_univ_two, term, sum_add_distrib, spectrum_sum hp ht]

end Selector
end
end QuantumCDS
end


-- Quantum/BitSource.lean

section

namespace QuantumCDS.Selector

open Finset

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R]

def coeff : ℂ := ↑(Real.sqrt (1/2))

theorem coeff_norm : ‖coeff‖ ^ 2 = 1/2 := by
  rw [coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

private theorem coeff_sq : coeff * star coeff = 2⁻¹ := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, coeff_norm]
  norm_num

def attach (v : Pure L R) : Pure (L × Q) (R × Q) where
  amp l r := if l.2 = r.2 then coeff * v.amp l.1 r.1 else 0
  normalized := by
    simp only [Fintype.sum_prod_type, apply_ite (fun x : ℂ => ‖x‖), norm_zero, ite_pow,
      zero_pow (by decide : 2 ≠ 0), Fintype.sum_ite_eq, norm_mul, mul_pow, coeff_norm]
    simp only [Q, Fin.sum_univ_two, ← mul_sum, sum_add_distrib, v.normalized]
    ring

def source (w : Source L R) : Source (L × Q) (R × Q) where
  count := w.count
  p := w.p
  nonneg := w.nonneg
  total := w.total
  state i := attach (w.state i)

theorem density_source (w : Source L R) (i j : L) (k l : R) (s t u v : Q) :
    (source w).density ((i,s),(k,t)) ((j,u),(l,v)) =
      if s = t ∧ u = v then (2 : ℂ)⁻¹ * w.density (i,k) (j,l) else 0 := by
  by_cases hs : s = t
  · by_cases hu : u = v
    · simp only [Source.density, source, attach, hs, hu, and_self, ↓reduceIte,
        star_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← coeff_sq]
      ring
    · simp [Source.density, source, attach, hu]
  · simp [Source.density, source, attach, hs]

theorem left_source (w : Source L R) : left (source w) = duplicate (left w) := by
  ext ⟨i,s⟩ ⟨j,u⟩
  simp only [left, duplicate, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, density_source]
  by_cases hs : s = u
  · subst u
    simp [mul_sum]
  · have h (t : Q) : ¬ (s = t ∧ u = t) := fun h => hs (h.1.trans h.2.symm)
    simp [hs, h]

theorem right_source (w : Source L R) : right (source w) = duplicate (right w) := by
  ext ⟨i,s⟩ ⟨j,u⟩
  simp only [right, duplicate, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, density_source]
  by_cases hs : s = u
  · subst u
    simp [mul_sum]
  · have h (t : Q) : ¬ (t = s ∧ t = u) := fun h => hs (h.1.symm.trans h.2)
    simp [hs, h]

theorem shared_source [DecidableEq L] [DecidableEq R] (w : Source L R) :
    shared (source w) = shared w + 1 := by
  rw [shared, shared, left_source, right_source,
    entropy_duplicate (left_psd w) (left_trace w),
    entropy_duplicate (right_psd w) (right_trace w), min_add_add_right]

end
end Selector
end QuantumCDS
end


-- Quantum/BitChannels.lean

section

namespace QuantumCDS

open Finset

noncomputable section

namespace Selector

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def control (a : Q → Iso L X) : Iso (L × Q) (Q × X) where
  amp j i := if j.1 = i.2 then (a j.1).amp j.2 i.1 else 0
  preserves v := by
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun s _ => ?_
    have h := (a s).preserves (fun l => v (l,s))
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul, Fintype.sum_ite_eq]
    exact h

private def regroup (a : Iso L (Q × Y × V)) : Iso L ((Q × Y) × V) where
  amp j := a.amp (j.1.1,j.1.2,j.2)
  preserves v := by
    refine Eq.trans ?_ (a.preserves v)
    exact (Equiv.prodAssoc Q Y V).sum_comp (fun z => ‖∑ i, a.amp z i * v i‖ ^ 2)

def enc (e : BitEncoders n L R X Y U V) :
    Encoders n (L × Q) (R × Q) X (Q × Y) U V where
  a x := control (e.a x)
  b y := regroup (control (e.b y))

theorem wave_enc (e : BitEncoders n L R X Y U V) (x y : Word n) (v : Pure L R)
    (s : Q) (t : X) (r : Q) (z : Y) (u : U × V) :
    (enc e).wave (attach v) x y s (t,r,z) u =
      if s = r then coeff * e.wave v x y s (t,z) u else 0 := by
  simp only [Encoders.wave, encode, enc, control, regroup, attach,
    Fintype.sum_prod_type, ite_mul, zero_mul, Fintype.sum_ite_eq]
  by_cases hs : s = r
  · subst r
    simp only [↓reduceIte, BitEncoders.wave, mul_sum]
    exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by ring
  · simp [hs]

/-- Probability of the computational outcome s on a pure input. -/
def probability (e : BitEncoders n L R X Y U V) (v : Pure L R)
    (x y : Word n) (d : Decoder (U × V)) (s : Q) : ℝ :=
  ∑ t : X × Y, ∑ j : d.Env, ‖∑ u, d.op.amp (s,j) u * e.wave v x y s t u‖ ^ 2

private theorem selector_contract (e : BitEncoders n L R X Y U V) (x y : Word n)
    (v : Pure L R) (d : Decoder (U × V)) (j : d.Env) (t : X) (r : Q) (z : Y) :
    ‖∑ s, ∑ u, d.op.amp (s,j) u * (enc e).wave (attach v) x y s (t,r,z) u‖ ^ 2 =
      1/2 * ‖∑ u, d.op.amp (r,j) u * e.wave v x y r (t,z) u‖ ^ 2 := by
  rw [← coeff_norm, ← mul_pow, ← norm_mul]
  congr 2
  rw [sum_eq_single r]
  · simp only [wave_enc, ↓reduceIte, mul_sum]
    exact sum_congr rfl fun u _ => mul_left_comm _ _ _
  · intro s _ h
    simp [wave_enc, h]
  · simp

theorem score_enc (e : BitEncoders n L R X Y U V) (x y : Word n) (v : Pure L R)
    (d : Decoder (U × V)) :
    score ((enc e).wave (attach v) x y) d = (∑ s, probability e v x y d s) / 4 := by
  unfold score probability
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 1
    arg 2
    ext t
    rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 1
    arg 2
    ext s
    rw [Fintype.sum_prod_type]
  simp only [selector_contract, ← mul_sum]
  rw [sum_comm]
  ring

theorem recover_enc (w : Source L R) (e : BitEncoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) :
    recover (source w) (enc e) x y d = bitGuess w e x y d / 2 := by
  unfold recover source bitGuess bitCorrect
  simp only [score_enc, ← mul_div_assoc, ← sum_div, mul_sum, probability]
  rw [sum_comm]
  ring

theorem distance_eq (w : Source L R) (e : BitEncoders n L R X Y U V) (x y : Word n) :
    bitDistance w e x y = 4 * optimal (source w) (enc e) x y - 1 := by
  let opt := optimal (source w) (enc e) x y
  have hub (d : Decoder (U × V)) : bitGuess w e x y d ≤ 2 * opt := by
    have hh := recover_le_optimal (source w) (enc e) x y d
    rw [recover_enc] at hh
    unfold opt
    linarith
  have hsup : sSup (Set.range (bitGuess w e x y)) = 2 * opt := by
    apply le_antisymm
    · exact csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ (by rintro _ ⟨d,rfl⟩; exact hub d)
    · rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      unfold opt optimal
      refine csSup_le ⟨_, Decoder.discard (U × V), rfl⟩ ?_
      rintro _ ⟨d,rfl⟩
      rw [recover_enc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact le_csSup ⟨2 * opt, by rintro _ ⟨d',rfl⟩; exact hub d'⟩ (Set.mem_range_self d)
  rw [bitDistance, hsup]
  unfold opt
  ring

end Selector
end
end QuantumCDS
end


-- Quantum/Bit.lean

section

namespace QuantumCDS

open Finset

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem Selector.distance_mean (w : Source L R) (e : BitEncoders n L R X Y U V)
    (hn : 1 ≤ n) (b : Bool) :
    classMean b (bitDistance w e) = 4 * classMean b (optimal (source w) (enc e)) - 1 := by
  apply mul_left_cancel₀ (size_pos hn b).ne'
  rw [size_classMean hn, mul_sub, mul_left_comm, size_classMean hn, mul_one]
  unfold size total
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : ip x y = b
  · simpa only [h, ↓reduceIte] using distance_eq w e x y
  · simp [h]

theorem bit_of_disclosure (main : DisclosureBound) : BitBound := by
  intro g hg
  obtain ⟨c,hc,m,H⟩ := main (g/4) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_ge ((2/c)^2)
  refine ⟨c/2, by positivity, max 1 (max m k), ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ w e h
  obtain ⟨hn₁,hnmk⟩ := max_le_iff.mp hn
  obtain ⟨hnm,hnk⟩ := max_le_iff.mp hnmk
  rw [Selector.distance_mean w e hn₁, Selector.distance_mean w e hn₁] at h
  obtain ⟨hs,hm⟩ := H n hnm (L × Q) (R × Q) X (Q × Y) U V
    (Selector.source w) (Selector.enc e) (by linarith)
  rw [Selector.shared_source] at hs
  have hroot : 2/c ≤ Real.sqrt n := by
    have hsq := hk.trans (Nat.cast_le.mpr hnk)
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have htwo := (div_le_iff₀ hc).mp hroot
  constructor <;> linarith

end QuantumCDS
end


-- Proofs.lean

section

namespace QuantumCDS

theorem disclosure_bound : DisclosureBound := disclosure_of_local local_bound

theorem bit_bound : BitBound := bit_of_disclosure disclosure_bound

end QuantumCDS
end

open SqrtCDS
open QuantumCDS

theorem solution : BitLowerBound := by
  obtain ⟨c, hc, m, H⟩ := bit_bound (4/5 - 1/5) (by norm_num)
  refine ⟨c, hc, max 1 m, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w e h
  obtain ⟨hn₁, hnm⟩ := max_le_iff.mp hn
  apply H n hnm L R X Y U V w e
  refine sub_le_sub (classMean_lower hn₁ ?_) (classMean_upper hn₁ ?_)
  · intro x y hxy
    obtain ⟨d, hd⟩ := h.1 x y hxy
    have hh := recover_le_optimal (Selector.source w) (Selector.enc e) x y d
    rw [Selector.recover_enc, bitGuess, Fin.sum_univ_two] at hh
    rw [Selector.distance_eq]
    linarith [hd 0, hd 1]
  · intro x y hxy
    obtain ⟨σ, _, _, hs⟩ := h.2 x y hxy
    rw [bitDistance_eq]
    have ht := Estimate.nuclear_sub_le (bitMessage w e x y 0 - σ) (bitMessage w e x y 1 - σ)
    rw [sub_sub_sub_cancel_right] at ht
    linarith [hs 0, hs 1]
