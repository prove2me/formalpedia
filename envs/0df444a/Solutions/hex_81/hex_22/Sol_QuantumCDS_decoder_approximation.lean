-- Prove2me | solution 1 for QuantumCDS.decoder_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:22:00.421688+00:00
-- url     : https://prove2.me/submissions/f4f10340-1a4e-49d8-8bae-9cdc1b3cd4fe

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

lemma nuclear_nonneg (M : Matrix I I ℂ) : 0 ≤ nuclear M :=
  Finset.sum_nonneg fun i _ => sn M i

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


-- Quantum/LossTensor.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder Kronecker

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace Loss

lemma sums_of_charpoly {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (h : (Aᴴ * A).charpoly = (Bᴴ * B).charpoly) (f : ℝ → ℝ) :
    ∑ i, f (singular A i) = ∑ j, f (singular B j) := by
  have he := congrArg Polynomial.roots h
  rw [(posSemidef_conjTranspose_mul_self A).isHermitian.roots_charpoly_eq_eigenvalues,
    (posSemidef_conjTranspose_mul_self B).isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) he
  simp only [Multiset.map_map, Function.comp_def] at hh
  exact hh

lemma sums_reindex (e : I ≃ J) (A : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (reindex e e A) i) = ∑ j, f (singular A j) := by
  apply sums_of_charpoly
  rw [conjTranspose_reindex]
  exact (congrArg Matrix.charpoly (submatrix_mul_equiv Aᴴ A e.symm e.symm e.symm)).trans
    (charpoly_reindex e (Aᴴ * A))

end Loss

open Loss

lemma nuclear_reindex (e : I ≃ J) (A : Matrix I I ℂ) :
    nuclear (reindex e e A) = nuclear A :=
  sums_reindex e A id

end
end QuantumCDS
end


-- Quantum/Spectrum.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

variable {L R : Type} [Fintype L] [Fintype R]

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem spectrum_sum (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ i, hp.isHermitian.eigenvalues i = 1 := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  exact ht

theorem entropy_eq (hp : ρ.PosSemidef) :
    entropy ρ = ∑ i, hp.isHermitian.eigenvalues i *
      (-Real.logb 2 (hp.isHermitian.eigenvalues i)) := by
  rw [entropy, dif_pos hp.isHermitian]
  simp only [mul_neg]

end QuantumCDS
end


-- Quantum/Deficit.lean

section

namespace QuantumCDS

noncomputable section

open Real Matrix Finset

open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ} {b : ℝ}

lemma boundedSpectrum.eigen (hp : M.PosSemidef) (hs : boundedSpectrum M b) (i : I) :
    (Fintype.card I : ℝ) * hp.isHermitian.eigenvalues i ≤ 2^b := by
  let U : Matrix I I ℂ := hp.isHermitian.eigenvectorUnitary
  have he := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at he
  have he' : Uᴴ * M * U = diagonal (RCLike.ofReal ∘ hp.isHermitian.eigenvalues) := he
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hx := (hs.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hU, he'] at hx
  simpa [sub_nonneg, Complex.le_def] using hx

end
end QuantumCDS
end


-- Quantum/ProjectionNuclear.lean

section

namespace QuantumCDS

open Finset Matrix

open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}

theorem singular_sum_sq (M : Matrix I I ℂ) :
    (∑ i, singular M i ^ 2) = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hp := posSemidef_conjTranspose_mul_self M
  have he (i : I) : singular M i ^ 2 = hp.isHermitian.eigenvalues i :=
    Real.sq_sqrt (hp.eigenvalues_nonneg i)
  apply Complex.ofReal_injective
  simp only [he, Complex.ofReal_sum]
  have ht := hp.isHermitian.trace_eq_sum_eigenvalues
  refine Eq.trans ht.symm ?_
  unfold Matrix.trace
  rw [sum_comm (f := fun i j => ((‖M i j‖ ^ 2 : ℝ) : ℂ))]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

theorem nuclear_sq_le (M : Matrix I I ℂ) :
    nuclear M ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (singular M)
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, singular_sum_sq,
    nuclear] using h

end QuantumCDS
end


-- Quantum/EstimateBounds.lean

section

namespace QuantumCDS.Estimate

open Matrix Finset

open scoped Kronecker

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I]

lemma nuclear_sum_le (s : Finset J) (M : J → Matrix I I ℂ) :
    nuclear (∑ j ∈ s, M j) ≤ ∑ j ∈ s, nuclear (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := nuclear_smul 0 (0 : Matrix I I ℂ)
    simpa using h.le
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (nuclear_add_le _ _).trans (add_le_add le_rfl ih)

end
end Estimate
end QuantumCDS
end


-- Quantum/Diagonal.lean

section

namespace QuantumCDS

open Matrix Finset Real

open scoped ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

structure Frame (P : Matrix I I ℂ) (p : I → ℝ) : Prop where
  gram : ∃ U : Matrix I I ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ P = U * Loss.D p * Uᴴ
  nn : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

variable {P : Matrix I I ℂ} {p : I → ℝ}

lemma density.frame (h : density P) : Frame P h.1.isHermitian.eigenvalues := by
  refine ⟨⟨h.1.isHermitian.eigenvectorUnitary, Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _,?_⟩, h.1.eigenvalues_nonneg,spectrum_sum h.1 h.2⟩
  have he := h.1.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at he
  exact he

lemma Frame.positive (h : Frame P p) : P.PosSemidef := by
  obtain ⟨U,_,_,rfl⟩ := h.gram
  exact (PosSemidef.diagonal (fun i => by exact_mod_cast h.nn i : ∀ i, (0:ℂ) ≤ (p i : ℂ))
    ).mul_mul_conjTranspose_same U

lemma Frame.density (h : Frame P p) : density P := by
  refine ⟨h.positive,?_⟩
  obtain ⟨U,hU,_,he⟩ := h.gram
  rw [he, trace_mul_comm, ← mul_assoc, hU, one_mul, Loss.D, trace_diagonal,
    ← Complex.ofReal_sum,h.sum, Complex.ofReal_one]

lemma Frame.sums (h : Frame P p) (f : ℝ → ℝ) :
    ∑ i, f (h.positive.isHermitian.eigenvalues i) = ∑ i, f (p i) := by
  obtain ⟨U,hU,_,he⟩ := h.gram
  have hr := h.positive.isHermitian.roots_charpoly_eq_eigenvalues
  have hc : P.charpoly = (Loss.D p).charpoly := by
    rw [he,charpoly_mul_comm,← mul_assoc,hU,one_mul]
  rw [hc, Loss.D,charpoly_diagonal,Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ => (m.map fun z => f z.re).sum) hr
    simp only [Multiset.map_map] at hh
    exact hh.symm
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

lemma Frame.entropy (h : Frame P p) :
    entropy P = ∑ i, p i * (-logb 2 (p i)) := by
  rw [entropy_eq h.positive]
  exact h.sums (fun a => a * (-logb 2 a))

lemma Frame.bounded (h : Frame P p) {b : ℝ}
    (hb : ∀ i, (Fintype.card I : ℝ) * p i ≤ 2^b) : boundedSpectrum P b := by
  obtain ⟨U,_,hU,he⟩ := h.gram
  have hd : ((↑((2:ℝ)^b) : ℂ) • (1 : Matrix I I ℂ) -
      (Fintype.card I : ℂ) • Loss.D p).PosSemidef := by
    unfold Loss.D
    rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_one,sub_nonneg]
    exact_mod_cast hb i
  have hx := hd.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one,hU,← he] at hx
  exact hx

variable {J : Type} [Fintype J] [DecidableEq J]

lemma Frame.relabel (h : Frame P p) (e : I ≃ J) :
    Frame (reindex e e P) (p ∘ e.symm) := by
  obtain ⟨U,hu,hv,he⟩ := h.gram
  let R := reindexAlgEquiv ℂ ℂ e
  have hr : R (Loss.D p) = Loss.D (p ∘ e.symm) := by
    ext i j
    by_cases hij : i = j <;> simp [R,Loss.D,reindex_apply,hij]
  refine ⟨⟨R U, ?_, ?_, ?_⟩, fun i => h.nn (e.symm i), (e.symm.sum_comp p).trans h.sum⟩
  · rw [show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..,← map_mul,hu,map_one]
  · rw [show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..,← map_mul,hv,map_one]
  · change R P = _
    rw [he,map_mul,map_mul,hr,show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..]

lemma density.relabel (h : density P) (e : I ≃ J) : density (reindex e e P) :=
  (h.frame.relabel e).density

lemma density.deficit_relabel (h : density P) (e : I ≃ J) :
    deficit (reindex e e P) = deficit P := by
  rw [deficit,deficit,(h.frame.relabel e).entropy, h.frame.entropy,
    Fintype.card_congr e]
  exact congrArg (_ - ·) (e.symm.sum_comp (fun i => h.1.isHermitian.eigenvalues i *
    (-logb 2 (h.1.isHermitian.eigenvalues i))))

lemma boundedSpectrum.relabel {b : ℝ} (h : boundedSpectrum P b) (hd : density P)
    (e : I ≃ J) : boundedSpectrum (reindex e e P) b := by
  apply (hd.frame.relabel e).bounded
  intro i
  rw [← Fintype.card_congr e]
  exact h.eigen hd.1 (e.symm i)

end
end QuantumCDS
end


-- Quantum/Blocks.lean

section

namespace QuantumCDS

noncomputable section

open Real Matrix Finset

open scoped BigOperators

variable {n : ℕ} {A B K : Type} [Fintype K] [DecidableEq K]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty K]

lemma boundedSpectrum.mono {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}
    {b d : ℝ} (hs : boundedSpectrum P b) (hd : density P) (h : b ≤ d) :
    boundedSpectrum P d :=
  hd.frame.bounded fun i => (hs.eigen hd.1 i).trans
    (rpow_le_rpow_of_exponent_le (by norm_num) h)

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

def lift (Z : Matrix K K ℂ) : Op K := includeAt 0 Z + includeAt 1 Z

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

theorem marginal_nonneg {Z : Op K} (h : 0 ≤ Z) : 0 ≤ marginal Z :=
  add_nonneg (h.posSemidef.submatrix (0, ·)).nonneg (h.posSemidef.submatrix (1, ·)).nonneg

theorem lift_apply (Z : Matrix K K ℂ) (i j : Q × K) :
    lift Z i j = if i.1 = j.1 then Z i.2 j.2 else 0 := by
  obtain ⟨s,u⟩ := i
  obtain ⟨t,v⟩ := j
  fin_cases s <;> fin_cases t <;> simp [lift, includeAt]

theorem lift_sub (Z Y : Matrix K K ℂ) : lift (Z-Y) = lift Z - lift Y := by
  ext i j
  simp only [lift_apply, Matrix.sub_apply]
  split <;> simp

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

theorem lift_nonneg {Z : Matrix K K ℂ} (hz : 0 ≤ Z) : 0 ≤ lift Z :=
  add_nonneg (includeAt_nonneg _ hz) (includeAt_nonneg _ hz)

theorem lift_mono {Z Y : Matrix K K ℂ} (h : Z ≤ Y) : lift Z ≤ lift Y := by
  rw [← sub_nonneg, ← lift_sub]
  exact lift_nonneg (sub_nonneg.mpr h)

variable [DecidableEq K]

omit [Fintype K] in
theorem lift_one : lift (1 : Matrix K K ℂ) = 1 := by
  ext i j
  simp only [lift_apply, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> grind

/-- Pinching in the reference basis. The first term below flips the
off-diagonal signs. The last two insert the opposite diagonal blocks. -/
theorem pinch {Z : Op K} (h : 0 ≤ Z) : Z ≤ 2 * lift (marginal Z) := by
  let S : Op K := diagonal fun i => if i.1 = 0 then 1 else -1
  have he : 2 * lift (marginal Z) - Z =
      S * Z * Sᴴ + 2 * (includeAt 0 (block Z 1 1) + includeAt 1 (block Z 0 0)) := by
    ext ⟨s,u⟩ ⟨t,v⟩
    fin_cases s <;> fin_cases t <;>
      simp [two_mul, S, Matrix.diagonal_mul, Matrix.mul_diagonal, marginal, block, lift,
        includeAt] <;> ring
  rw [← sub_nonneg, he, two_mul]
  have h1 := (h.posSemidef.mul_mul_conjTranspose_same S).nonneg
  have h2 := add_nonneg (includeAt_nonneg 0 (h.posSemidef.submatrix (1, ·)).nonneg)
    (includeAt_nonneg 1 (h.posSemidef.submatrix (0, ·)).nonneg)
  exact add_nonneg h1 (add_nonneg h2 h2)

def Feasible (W : Op K) : Prop := 0 ≤ W ∧ marginal W ≤ 1

omit [Fintype K] in
theorem feasible_zero : Feasible (0 : Op K) := by
  have h : marginal (0 : Op K) = 0 := by ext; simp [marginal_apply]
  exact ⟨le_rfl, h.trans_le PosSemidef.one.nonneg⟩

theorem Feasible.le_two {W : Op K} (hw : Feasible W) : W ≤ 2 := by
  have h := lift_mono hw.2
  rw [lift_one] at h
  exact (pinch hw.1).trans (by simpa only [two_mul, one_add_one_eq_two] using add_le_add h h)

def eval (Z W : Op K) : ℝ := (Z * W).trace.re / 2

def opt (Z : Op K) : ℝ := sSup (eval Z '' {W | Feasible W})

omit [DecidableEq K] in
theorem eval_mono {Z W Y : Op K} (hz : 0 ≤ Z) (h : W ≤ Y) : eval Z W ≤ eval Z Y := by
  have hh := trace_nonneg hz (sub_nonneg.mpr h)
  rw [mul_sub, trace_sub, Complex.sub_re] at hh
  unfold eval
  linarith

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiOpt.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K]

theorem Feasible.norm_le {W : Op K} (hw : Feasible W) : ‖W‖ ≤ 2 := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap W (by norm_num) hw.1).mpr
  rw [← (one_add_one_eq_two : (1:ℝ) + 1 = 2), map_add, map_one, one_add_one_eq_two]
  exact hw.le_two

theorem feasible_compact : IsCompact {W : Op K | Feasible W} := by
  have h : Continuous (marginal (K := K)) := by
    apply continuous_matrix
    intro i j
    simp only [marginal_apply]
    fun_prop
  have hc : IsClosed {W : Op K | Feasible W} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le h continuous_const)
  refine (isCompact_closedBall (0 : Op K) 2).of_isClosed_subset hc ?_
  intro W hw
  simpa using Feasible.norm_le hw

omit [DecidableEq K] in
theorem eval_continuous (Z : Op K) : Continuous (eval Z) := by
  unfold eval Matrix.trace
  simp only [diag_apply, Matrix.mul_apply]
  fun_prop

theorem optimal_exists (Z : Op K) :
    ∃ W, Feasible W ∧ eval Z W = opt Z ∧ ∀ Y, Feasible Y → eval Z Y ≤ eval Z W := by
  obtain ⟨W,hw,hmax⟩ := feasible_compact.exists_isMaxOn ⟨0,feasible_zero⟩
    (eval_continuous Z).continuousOn
  have hmax' : ∀ Y, Feasible Y → eval Z Y ≤ eval Z W := fun _ h => hmax h
  refine ⟨W,hw,?_,hmax'⟩
  have hu : ∀ r ∈ eval Z '' {Y | Feasible Y}, r ≤ eval Z W := by
    rintro _ ⟨Y,hY,rfl⟩
    exact hmax' Y hY
  exact le_antisymm (le_csSup ⟨_,hu⟩ ⟨_,hw,rfl⟩) (csSup_le ⟨_,W,hw,rfl⟩ hu)

theorem eval_le_opt (Z : Op K) {W : Op K} (h : Feasible W) : eval Z W ≤ opt Z := by
  obtain ⟨Y,_,he,hm⟩ := optimal_exists Z
  exact (hm _ h).trans_eq he

theorem opt_le {Z : Op K} {b : ℝ} (h : ∀ W, Feasible W → eval Z W ≤ b) : opt Z ≤ b := by
  obtain ⟨W,hw,he,_⟩ := optimal_exists Z
  exact he.symm.trans_le (h _ hw)

theorem opt_smul {r : ℝ} (hr : 0 ≤ r) (Z : Op K) :
    opt ((r:ℂ) • Z) = r * opt Z := by
  have eq (W : Op K) : eval ((r:ℂ) • Z) W = r * eval Z W := by
    rw [eval, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, eval]
    ring
  obtain ⟨W,hw,he,_⟩ := optimal_exists Z
  apply le_antisymm
  · exact opt_le fun Y hY => (eq Y).trans_le (mul_le_mul_of_nonneg_left (eval_le_opt _ hY) hr)
  · rw [← he, ← eq]
    exact eval_le_opt _ hw

theorem eval_le_nuclear (Z : Op K) {W : Op K} (h : Feasible W) : eval Z W ≤ nuclear Z := by
  have hh : ‖((1/2:ℝ):ℂ) • W‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith [h.norm_le]
  have ht := re_trace_mul_le_nuclear hh Z
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, trace_mul_comm] at ht
  unfold eval
  linarith

theorem opt_sub_le (Z Y : Op K) : opt Z - opt Y ≤ nuclear (Z-Y) := by
  obtain ⟨W,hw,hz,_⟩ := optimal_exists Z
  have h := eval_le_nuclear (Z-Y) hw
  rw [eval, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  have h' := eval_le_opt Y hw
  rw [← hz, eval]
  unfold eval at h'
  linarith

theorem opt_lipschitz (Z Y : Op K) : |opt Z - opt Y| ≤ nuclear (Z-Y) := by
  have h := opt_sub_le Y Z
  rw [← neg_sub Z, ← neg_one_smul ℂ, nuclear_smul] at h
  simp only [norm_neg, norm_one, one_mul] at h
  exact abs_sub_le_iff.mpr ⟨opt_sub_le Z Y, h⟩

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

theorem choi_feasible (d : Decoder K) : Feasible (choi d) :=
  ⟨choi_nonneg d, (choi_marginal d).le⟩

theorem of_marginal {W : Op K} (hw : 0 ≤ W) (hm : marginal W = 1) :
    ∃ d : Decoder K, choi d = W := by
  obtain ⟨H, rfl⟩ := factor hw
  have hh := (gram_unstack H).trans hm
  let d : Decoder K := ⟨Q × K, ⟨unstack H, (gram_iff _).mpr hh⟩⟩
  exact ⟨d,rfl⟩

theorem Feasible.complete {W : Op K} (hw : Feasible W) :
    ∃ d : Decoder K, W ≤ choi d := by
  let Y := includeAt 0 (1 - marginal W)
  have hy : 0 ≤ Y := includeAt_nonneg _ (sub_nonneg.mpr hw.2)
  have hm : marginal (W + Y) = 1 := by
    rw [marginal_add, show marginal Y = _ from marginal_includeAt _ _, add_sub_cancel]
  obtain ⟨d,hd⟩ := of_marginal (add_nonneg hw.1 hy) hm
  exact ⟨d, hd.symm ▸ le_add_of_nonneg_right hy⟩

variable {A B : Type} [Fintype A] [Fintype B]

/-- Associate the message indices before computing the blocks. -/
def blocks (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) : Op (A × B) :=
  Matrix.reindex (Equiv.prodAssoc Q A B) (Equiv.prodAssoc Q A B) Z

omit [Fintype A] [Fintype B] in
theorem blocks_nonneg {Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ} (hz : 0 ≤ Z) :
    0 ≤ blocks Z := (hz.posSemidef.submatrix _).nonneg

theorem response_eq_eval (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ)
    (d : Decoder (A × B)) :
    response Z d = eval (blocks Z) (choi d) := by
  unfold response eval
  congr 2
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, choi, rows, of_apply,
    conjTranspose_apply, mul_sum, Fintype.sum_prod_type (α₁ := Q)]
  conv_rhs =>
    arg 2; ext s
    arg 2; ext u
    arg 2; ext t
    rw [sum_comm]
  conv_rhs =>
    arg 2; ext s
    arg 2; ext u
    rw [sum_comm]
  conv_rhs =>
    arg 2; ext s
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  change _ = Z ((s,u.1),u.2) ((t,v.1),v.2) * (star (d.op.amp (t,j) v) * d.op.amp (s,j) u)
  ring

variable [DecidableEq A] [DecidableEq B]

theorem response_le_opt (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ)
    (d : Decoder (A × B)) : response Z d ≤ opt (blocks Z) := by
  rw [response_eq_eval]
  exact eval_le_opt _ (choi_feasible d)

theorem best_eq_opt {Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ} (hz : 0 ≤ Z) :
    best Z = opt (blocks Z) := by
  obtain ⟨W,hw,he,_⟩ := optimal_exists (blocks Z)
  obtain ⟨d,hd⟩ := hw.complete
  have hu : ∀ r ∈ Set.range (response Z), r ≤ opt (blocks Z) := by
    rintro _ ⟨d',rfl⟩
    exact response_le_opt Z d'
  refine le_antisymm (csSup_le ⟨_, d, rfl⟩ hu)
    (le_trans ?_ (le_csSup ⟨_,hu⟩ (Set.mem_range_self d)))
  rw [response_eq_eval, ← he]
  exact eval_mono (blocks_nonneg hz) hd

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiPolynomial.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def word {K : Type} [Fintype K] [DecidableEq K] (Z : Op K) (w : List Letter) :
    Matrix K K ℂ := (w.map (fun p => block Z p.1 p.2)).prod

structure TracePolynomial where
  m : ℕ
  coeff : Fin m → ℝ
  words : Fin m → List Letter
  ne_nil : ∀ i, words i ≠ []

def TracePolynomial.apply {K : Type} [Fintype K] [DecidableEq K]
    (p : TracePolynomial) (Z : Op K) : ℝ :=
  ∑ i, p.coeff i * (word Z (p.words i)).trace.re

def PolynomialApproximation : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ p : TracePolynomial,
    (∀ (K : Type) [Fintype K] [DecidableEq K] (Z U : Op K),
      0 ≤ Z → Z ≤ 2 → Feasible U →
      eval Z U - ξ*(Z.trace.re + (Uᴴ*U).trace.re) ≤ p.apply Z ∧
        p.apply Z ≤ opt Z + ξ*Z.trace.re) ∧
    (∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Fintype K] [DecidableEq K] (Z Y : Op K),
        ‖Z‖ ≤ M → ‖Y‖ ≤ M → |p.apply Z - p.apply Y| ≤ C * nuclear (Z-Y))

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiLift.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

open scoped MatrixOrder ComplexOrder

variable {K : Type}

theorem marginal_sub (X Y : Op K) : marginal (X-Y) = marginal X - marginal Y := by
  ext i j
  simp only [marginal_apply, Matrix.sub_apply, sum_sub_distrib]

theorem marginal_lift (A : Matrix K K ℂ) : marginal (lift A) = A+A := by
  rw [lift, marginal_add, marginal_includeAt, marginal_includeAt]

theorem marginal_star (X : Op K) : marginal Xᴴ = (marginal X)ᴴ := by
  ext i j
  simp only [marginal_apply, conjTranspose_apply, star_sum]

theorem lift_star (A : Matrix K K ℂ) : lift Aᴴ = (lift A)ᴴ := by
  ext i j
  simp only [lift_apply, conjTranspose_apply]
  by_cases h : i.1 = j.1 <;> simp [h,eq_comm]

variable [Fintype K]

theorem trace_marginal (X : Op K) : (marginal X).trace = X.trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, marginal_apply]
  rw [sum_comm]

theorem lift_mul_apply (A : Matrix K K ℂ) (X : Op K) (s t : Q) (i j : K) :
    (lift A * X) (s,i) (t,j) = ∑ k, A i k * X (s,k) (t,j) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, lift_apply]

theorem mul_lift_apply (X : Op K) (A : Matrix K K ℂ) (s t : Q) (i j : K) :
    (X * lift A) (s,i) (t,j) = ∑ k, X (s,i) (t,k) * A k j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, lift_apply]

theorem lift_mul (A B : Matrix K K ℂ) : lift (A*B) = lift A * lift B := by
  ext ⟨s,i⟩ ⟨t,j⟩
  rw [lift_mul_apply, lift_apply, Matrix.mul_apply]
  by_cases h : s = t <;> simp [lift_apply,h]

theorem marginal_lift_mul (A : Matrix K K ℂ) (X : Op K) :
    marginal (lift A * X) = A * marginal X := by
  ext i j
  rw [marginal_apply, Matrix.mul_apply]
  simp only [lift_mul_apply, marginal_apply, Finset.mul_sum]
  rw [sum_comm]

theorem marginal_mul_lift (X : Op K) (A : Matrix K K ℂ) :
    marginal (X * lift A) = marginal X * A := by
  ext i j
  rw [marginal_apply, Matrix.mul_apply]
  simp only [mul_lift_apply, marginal_apply, Finset.sum_mul]
  rw [sum_comm]

theorem trace_lift_mul (A : Matrix K K ℂ) (X : Op K) :
    (lift A * X).trace = (A * marginal X).trace := by
  rw [← trace_marginal, marginal_lift_mul]

variable [DecidableEq K]

def liftHom : Matrix K K ℂ →⋆ₐ[ℝ] Op K where
  toFun := lift
  map_zero' := by ext i j; simp [lift_apply]
  map_one' := lift_one
  map_mul' := lift_mul
  map_add' A B := by
    ext i j
    simp only [lift_apply, Matrix.add_apply]
    split <;> simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change lift (r • (1 : Matrix K K ℂ)) = _
    conv_rhs => rw [← lift_one]
    ext i j
    simp only [lift_apply, Matrix.smul_apply]
    split <;> simp
  map_star' := lift_star

theorem lift_cfc {f : ℝ → ℝ} (hf : Continuous f) {A : Matrix K K ℂ}
    (ha : IsSelfAdjoint A) : lift (cfc f A) = cfc f (lift A) := by
  have hc : Continuous (lift (K := K)) := by
    apply continuous_matrix
    intro i j
    simp only [lift_apply]
    split <;> fun_prop
  exact liftHom.map_cfc f A hf.continuousOn hc ha (ha.map _)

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

def square (X : Matrix K K ℂ) : ℝ := pair X X

theorem pair_comm (X Y : Matrix K K ℂ) : pair X Y = pair Y X :=
  congrArg Complex.re (trace_mul_comm X Y)

theorem pair_add (X Y Z : Matrix K K ℂ) : pair (X+Y) Z = pair X Z + pair Y Z := by
  rw [pair, add_mul, trace_add, Complex.add_re]; rfl

theorem pair_add' (X Y Z : Matrix K K ℂ) : pair X (Y+Z) = pair X Y + pair X Z := by
  rw [pair, mul_add, trace_add, Complex.add_re]; rfl

theorem pair_sub (X Y Z : Matrix K K ℂ) : pair (X-Y) Z = pair X Z - pair Y Z := by
  rw [pair, sub_mul, trace_sub, Complex.sub_re]; rfl

theorem pair_sub' (X Y Z : Matrix K K ℂ) : pair X (Y-Z) = pair X Y - pair X Z := by
  rw [pair, mul_sub, trace_sub, Complex.sub_re]; rfl

theorem pair_smul (r : ℝ) (X Y : Matrix K K ℂ) : pair (r • X) Y = r * pair X Y := by
  simp [pair, Matrix.smul_mul, trace_smul]

theorem pair_smul' (r : ℝ) (X Y : Matrix K K ℂ) : pair X (r • Y) = r * pair X Y := by
  rw [pair_comm, pair_smul, pair_comm]

theorem pair_lift (A : Matrix K K ℂ) (X : Op K) : pair (lift A) X = pair A (marginal X) :=
  congrArg Complex.re (trace_lift_mul A X)

theorem square_lift (A : Matrix K K ℂ) : square (lift A) = 2*square A := by
  rw [square, pair_lift, marginal_lift, pair_add', two_mul, square]

theorem pair_nonneg {X Y : Matrix K K ℂ} (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ pair X Y :=
  trace_nonneg hx hy

theorem pair_mono {X Y Z : Matrix K K ℂ} (hx : 0 ≤ X) (h : Y ≤ Z) :
    pair X Y ≤ pair X Z := by
  have hh := pair_nonneg hx (sub_nonneg.mpr h)
  rwa [pair_sub',sub_nonneg] at hh

theorem square_nonneg {X : Matrix K K ℂ} (h : X.IsHermitian) : 0 ≤ square X := by
  have hh := (posSemidef_conjTranspose_mul_self X).trace_nonneg
  rw [h.eq] at hh
  exact (Complex.le_def.mp hh).1

omit [Fintype K] in
theorem marginal_hermitian {X : Op K} (h : X.IsHermitian) : (marginal X).IsHermitian := by
  rw [Matrix.IsHermitian, ← marginal_star, h.eq]

omit [Fintype K] in
theorem lift_hermitian {A : Matrix K K ℂ} (h : A.IsHermitian) : (lift A).IsHermitian := by
  rw [Matrix.IsHermitian, ← lift_star, h.eq]

theorem square_marginal {X : Op K} (h : X.IsHermitian) :
    square (marginal X) ≤ 2*square X := by
  have hh := square_nonneg ((h.add h).sub (lift_hermitian (marginal_hermitian h)))
  simp only [square, pair_sub, pair_sub', pair_add, pair_add',
    pair_comm X (lift _), pair_lift, marginal_lift] at hh
  unfold square
  linarith

variable [DecidableEq K]

theorem pair_one (X : Matrix K K ℂ) : pair X 1 = X.trace.re := by simp [pair]

theorem pair_two (X : Matrix K K ℂ) : pair X 2 = 2*X.trace.re := by
  rw [pair, mul_two, trace_add, Complex.add_re,two_mul]

theorem pair_trace_bound {X Y : Matrix K K ℂ} (hy : 0 ≤ Y) (hx : X ≤ 2) :
    pair X Y ≤ 2*Y.trace.re := by
  rw [pair_comm, ← pair_two]
  exact pair_mono hy hx

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiExpr.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K]

def gate (s t : Q) : Op K := of fun i j =>
  if i.1 = s ∧ j.1 = t ∧ i.2 = j.2 then 1 else 0

omit [Fintype K] in
theorem gate_block (s t u v : Q) :
    block (gate (K := K) s t) u v = if u = s ∧ v = t then 1 else 0 := by
  ext i j
  by_cases hu : u = s <;> by_cases hv : v = t <;>
    simp [block,gate,hu,hv,Matrix.one_apply]

omit [Fintype K] in
theorem gate_star (s t : Q) : (gate (K := K) s t)ᴴ = gate t s := by
  ext i j
  simp only [gate, of_apply, conjTranspose_apply, apply_ite star, star_one, star_zero]
  split_ifs <;> grind

theorem gate_mul (s t : Q) (Z : Op K) (i j : Q × K) :
    (gate s t * Z : Op K) i j = if i.1 = s then Z (t,i.2) j else 0 := by
  by_cases h : i.1 = s <;>
    simp [Matrix.mul_apply, gate, Fintype.sum_prod_type, h, ite_and]

theorem mul_gate (s t : Q) (Z : Op K) (i j : Q × K) :
    (Z * gate s t : Op K) i j = if j.1 = t then Z i (s,j.2) else 0 := by
  by_cases h : j.1 = t <;>
    simp [Matrix.mul_apply, gate, Fintype.sum_prod_type, h, ite_and]

theorem gate_cut (s t : Q) (Z : Op K) :
    gate s t * Z * gate t s = includeAt s (block Z t t) := by
  ext i j
  rw [mul_gate, gate_mul]
  simp only [includeAt, block, submatrix_apply]
  split_ifs <;> grind

theorem lift_marginal_gates (Z : Op K) :
    lift (marginal Z) = (gate 0 0 * Z * gate 0 0 + gate 0 1 * Z * gate 1 0) +
      (gate 1 0 * Z * gate 0 1 + gate 1 1 * Z * gate 1 1) := by
  simp only [gate_cut,lift,marginal]
  ext i j
  simp only [Matrix.add_apply,includeAt]
  split_ifs <;> simp

theorem gate_norm (s t : Q) : ‖gate (K := K) s t‖ ≤ 1 := by
  apply Loss.norm_of_gram
  have he : (gate (K := K) s t)ᴴ * gate (K := K) s t =
      diagonal (fun i : Q × K => if i.1 = t then (1:ℂ) else 0) := by
    ext ⟨u,i⟩ ⟨v,j⟩
    rw [gate_star, gate_mul, diagonal_apply]
    simp only [gate,of_apply,Prod.mk.injEq]
    split_ifs <;> grind
  rw [he, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split <;> simp

theorem one_norm : ‖(1 : Op K)‖ ≤ 1 := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one PosSemidef.one.nonneg).mpr
  rw [map_one]

inductive Expr
  | input
  | unit
  | gate (s t : Q)
  | add (p q : Expr)
  | mul (p q : Expr)
  | scale (a : ℝ) (p : Expr)

namespace Expr

def run (Z : Op K) : Expr → Op K
  | input => Z
  | unit => 1
  | gate s t => Choi.gate s t
  | add p q => run Z p + run Z q
  | mul p q => run Z p * run Z q
  | scale a p => a • run Z p

def size (M : ℝ) : Expr → ℝ
  | input => M
  | unit => 1
  | gate _ _ => 1
  | add p q => size M p + size M q
  | mul p q => size M p * size M q
  | scale a p => |a| * size M p

theorem size_nonneg {M : ℝ} (h : 0 ≤ M) (p : Expr) : 0 ≤ size M p := by
  induction p <;> simp only [size] <;> positivity

theorem norm_le {M : ℝ} {Z : Op K} (h : ‖Z‖ ≤ M) (p : Expr) : ‖run Z p‖ ≤ size M p := by
  induction p with
  | input => exact h
  | unit => exact one_norm
  | gate s t => exact gate_norm s t
  | add p q hp hq => exact (norm_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq => exact (l2_opNorm_mul _ _).trans (mul_le_mul hp hq (norm_nonneg _)
      ((norm_nonneg _).trans hp))
  | scale a p hp =>
    rw [run, size, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

end Expr
end
end Choi
end QuantumCDS
end


-- Quantum/ChoiClip.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {A Y : Matrix K K ℂ}

def Box (A : Matrix K K ℂ) : Prop := 0 ≤ A ∧ A ≤ 2

def clip (A : Matrix K K ℂ) : Matrix K K ℂ := cfc (fun x : ℝ => min 2 (max x 0)) A

def excess (A : Matrix K K ℂ) : Matrix K K ℂ := cfc (fun x : ℝ => max (x-1) 0) A

def shrink (A : Matrix K K ℂ) : Matrix K K ℂ := cfc (fun x : ℝ => max 0 (min 1 (2-x))) A

private theorem map_two : algebraMap ℝ (Matrix K K ℂ) 2 = 2 := by
  rw [← (one_add_one_eq_two : (1:ℝ)+1=2), map_add, map_one, one_add_one_eq_two]

theorem clip_box (ha : A.IsHermitian) : Box (clip A) := by
  have h := ha.isSelfAdjoint
  refine ⟨cfc_nonneg fun x _ => le_min (by norm_num) (le_max_right _ _), ?_⟩
  have he := (cfc_le_iff (fun x : ℝ => min 2 (max x 0)) (fun _ => 2) A).mpr
    (fun x _ => min_le_left _ _)
  rw [cfc_const (2:ℝ) A h, map_two] at he
  exact he

theorem clip_ineq (ha : A.IsHermitian) (hy : Box Y) :
    pair (A-clip A) (Y-clip A) ≤ 0 := by
  have h := ha.isSelfAdjoint
  let L := cfc (fun x : ℝ => max (-x) 0) A
  let H := cfc (fun x : ℝ => max (x-2) 0) A
  have hl : 0 ≤ L := cfc_nonneg fun _ _ => le_max_right _ _
  have hh : 0 ≤ H := cfc_nonneg fun _ _ => le_max_right _ _
  have he : A - clip A = H-L := by
    have he' : (fun x : ℝ => x - min 2 (max x 0)) =
        fun x => max (x-2) 0 - max (-x) 0 := by
      funext x
      simp only [min_def,max_def]
      split_ifs <;> linarith
    have he'' := congrArg (fun f => cfc f A) he'
    change cfc (fun x : ℝ => id x - _) A = _ at he''
    rw [cfc_sub id (fun x : ℝ => min 2 (max x 0)) A, cfc_id ℝ A h,
      cfc_sub (fun x : ℝ => max (x-2) 0) (fun x => max (-x) 0) A] at he''
    exact he''
  have hlo : pair L (clip A) = 0 := by
    unfold pair L clip
    rw [← cfc_mul (fun x : ℝ => max (-x) 0) (fun x => min 2 (max x 0)) A, show (fun x : ℝ => max (-x) 0 * min 2 (max x 0)) = 0 by
      funext x
      rcases le_total x 0 with hx|hx
      · simp [max_eq_right hx]
      · simp [max_eq_right (neg_nonpos.mpr hx)], cfc_zero ℝ A]
    simp
  have hhi : pair H (clip A) = pair H 2 := by
    have hm : H * clip A = H * 2 := by
      have he' : (fun x : ℝ => max (x-2) 0 * min 2 (max x 0)) =
          fun x => max (x-2) 0 * 2 := by
        funext x
        rcases le_total x 2 with hx|hx
        · simp [max_eq_right (sub_nonpos.mpr hx)]
        · rw [min_eq_left (hx.trans (le_max_left _ _))]
      have he'' := congrArg (fun f => cfc f A) he'
      rw [cfc_mul (fun x : ℝ => max (x-2) 0) (fun x => min 2 (max x 0)) A,
        cfc_mul (fun x : ℝ => max (x-2) 0) (fun _ => 2) A, cfc_const (2:ℝ) A h,
        map_two] at he''
      exact he''
    rw [pair, pair, hm]
  rw [he, pair_sub, pair_sub', pair_sub', hlo, hhi]
  linarith [pair_nonneg hl hy.1, pair_mono hh hy.2]

theorem excess_nonneg (A : Matrix K K ℂ) : 0 ≤ excess A :=
  cfc_nonneg fun _ _ => le_max_right _ _

theorem excess_ge (ha : A.IsHermitian) : A-1 ≤ excess A := by
  have h := ha.isSelfAdjoint
  have he := (cfc_le_iff (fun x : ℝ => id x - 1) (fun x => max (x-1) 0) A).mpr
    (fun x _ => le_max_left _ _)
  rw [cfc_sub id (fun _ : ℝ => 1) A, cfc_id ℝ A h, cfc_const (1:ℝ) A h, map_one] at he
  exact he

theorem pair_excess (ha : A.IsHermitian) : pair (A-1) (excess A) = square (excess A) := by
  have h := ha.isSelfAdjoint
  have he : (fun x : ℝ => (id x - 1) * max (x-1) 0) =
      fun x => max (x-1) 0 * max (x-1) 0 := by
    funext x
    rcases le_total (x-1) 0 with hx|hx
    · simp [max_eq_right hx]
    · simp [max_eq_left hx]
  have he' := congrArg (fun f => cfc f A) he
  rw [cfc_mul (fun x : ℝ => id x - 1) (fun x => max (x-1) 0) A,
    cfc_sub id (fun _ : ℝ => 1) A, cfc_id ℝ A h, cfc_const (1:ℝ) A h, map_one,
    cfc_mul (fun x : ℝ => max (x-1) 0) (fun x => max (x-1) 0) A] at he'
  exact congrArg (fun X => X.trace.re) he'

theorem shrink_hermitian (A : Matrix K K ℂ) : (shrink A).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

theorem shrink_feasible (ha : A.IsHermitian) : shrink A * A * shrink A ≤ 1 := by
  have h := ha.isSelfAdjoint
  have he := (cfc_le_iff
    (fun x : ℝ => max 0 (min 1 (2-x)) * id x * max 0 (min 1 (2-x))) (fun _ => 1) A).mpr
    (by
      intro x _
      simp only [id_eq,min_def,max_def]
      split_ifs <;> try nlinarith
      nlinarith [mul_le_mul_of_nonneg_right (show (2-x)*x ≤ 1 by nlinarith)
        (show 0 ≤ 2-x by linarith)])
  rw [cfc_mul (fun x : ℝ => max 0 (min 1 (2-x)) * id x) (fun x => max 0 (min 1 (2-x))) A,
    cfc_mul (fun x : ℝ => max 0 (min 1 (2-x))) id A, cfc_id ℝ A h, cfc_const (1:ℝ) A h,
    map_one] at he
  exact he

theorem shrink_error (ha : A.IsHermitian) :
    (1-shrink A)*(1-shrink A) ≤ excess A * excess A := by
  have h := ha.isSelfAdjoint
  have he := (cfc_le_iff
    (fun x : ℝ => (1-max 0 (min 1 (2-x))) * (1-max 0 (min 1 (2-x))))
    (fun x => max (x-1) 0 * max (x-1) 0) A).mpr (by
      intro x _
      simp only [min_def,max_def]
      split_ifs <;> nlinarith)
  rw [cfc_mul (fun x : ℝ => 1-max 0 (min 1 (2-x))) (fun x => 1-max 0 (min 1 (2-x))) A,
    cfc_sub (fun _ : ℝ => 1) (fun x => max 0 (min 1 (2-x))) A, cfc_const (1:ℝ) A h, map_one,
    cfc_mul (fun x : ℝ => max (x-1) 0) (fun x => max (x-1) 0) A] at he
  exact he

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiApprox.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

abbrev Family := ∀ (K : Type) [Fintype K] [DecidableEq K], Op K → Op K

def Approx (F : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Expr,
    ∀ (K : Type) [Fintype K] [DecidableEq K] (Z : Op K), Box Z → ‖Expr.run Z p - F K Z‖ ≤ ε

theorem Box.norm_le {K : Type} [Fintype K] [DecidableEq K] {Z : Op K} (hz : Box Z) :
    ‖Z‖ ≤ 2 := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap Z (by norm_num) hz.1).mpr
  rw [← (one_add_one_eq_two : (1:ℝ)+1=2), map_add, map_one, one_add_one_eq_two]
  exact hz.2

namespace Approx

variable {F G : Family}

theorem run (p : Expr) : Approx (fun _ _ _ Z => Expr.run Z p) := by
  intro ε hε
  exact ⟨p,fun _ _ _ _ _ => by simpa using hε.le⟩

theorem input : Approx (fun _ _ _ Z => Z) := run .input

theorem unit : Approx (fun _ _ _ _ => 1) := run .unit

theorem gate (s t : Q) : Approx (fun _ _ _ _ => Choi.gate s t) := run (.gate s t)

theorem bounded (hf : Approx F) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : Type) [Fintype K] [DecidableEq K] (Z : Op K),
      Box Z → ‖F K Z‖ ≤ B := by
  obtain ⟨p,hp⟩ := hf 1 zero_lt_one
  have hh := Expr.size_nonneg (by norm_num : (0:ℝ) ≤ 2) p
  refine ⟨1 + Expr.size 2 p, by positivity, fun K _ _ Z hz => ?_⟩
  have h := hp K Z hz
  rw [norm_sub_rev] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h (Expr.norm_le hz.norm_le p))

theorem add (hf : Approx F) (hg : Approx G) :
    Approx (fun K _ _ Z => F K Z + G K Z) := by
  intro ε hε
  obtain ⟨p,hp⟩ := hf (ε/2) (by positivity)
  obtain ⟨q,hq⟩ := hg (ε/2) (by positivity)
  refine ⟨.add p q, fun K _ _ Z hz => ?_⟩
  rw [Expr.run,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (hp K Z hz) (hq K Z hz)).trans_eq (by ring))

private theorem scale_error {x y ε M : ℝ} (hx : 0 ≤ x) (_hε : 0 < ε) (hm : 0 ≤ M)
    (hx' : x ≤ ε/(M+1)) (hy : y ≤ M) : x * y ≤ ε := by
  have h := (le_div_iff₀ (by positivity : 0 < M+1)).mp hx'
  exact (mul_le_mul_of_nonneg_left (hy.trans (le_add_of_nonneg_right zero_le_one)) hx).trans h

theorem scale (hf : Approx F) (a : ℝ) : Approx (fun K _ _ Z => a • F K Z) := by
  intro ε hε
  obtain ⟨p,hp⟩ := hf (ε/(|a|+1)) (by positivity)
  refine ⟨.scale a p, fun K _ _ Z hz => ?_⟩
  rw [Expr.run, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm]
  exact scale_error (norm_nonneg _) hε (abs_nonneg _) (hp K Z hz) le_rfl

theorem sub (hf : Approx F) (hg : Approx G) : Approx (fun K _ _ Z => F K Z - G K Z) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem mul (hf : Approx F) (hg : Approx G) : Approx (fun K _ _ Z => F K Z * G K Z) := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := hg.bounded
  obtain ⟨p,hp⟩ := hf (ε/2/(B+1)) (by positivity)
  have hc := Expr.size_nonneg (by norm_num : (0:ℝ) ≤ 2) p
  obtain ⟨q,hq⟩ := hg (ε/2/(Expr.size 2 p+1)) (by positivity)
  refine ⟨.mul p q, fun K _ _ Z hz => ?_⟩
  have he : Expr.run Z (.mul p q) - F K Z * G K Z =
      Expr.run Z p * (Expr.run Z q - G K Z) + (Expr.run Z p - F K Z) * G K Z := by
    rw [Expr.run,mul_sub,sub_mul,sub_add_sub_cancel]
  rw [he]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (show ε/2 + ε/2 ≤ ε by linarith))
  · refine (l2_opNorm_mul _ _).trans ?_
    rw [mul_comm]
    exact scale_error (norm_nonneg _) (by positivity) hc (hq K Z hz) (Expr.norm_le hz.norm_le _)
  · exact (l2_opNorm_mul _ _).trans
      (scale_error (norm_nonneg _) (by positivity) hB.le (hp K Z hz) (hb K Z hz))

theorem lift_marginal (hf : Approx F) : Approx (fun K _ _ Z => lift (marginal (F K Z))) := by
  simp_rw [lift_marginal_gates]
  exact (((gate 0 0).mul hf |>.mul (gate 0 0)).add ((gate 0 1).mul hf |>.mul (gate 1 0))).add
    (((gate 1 0).mul hf |>.mul (gate 0 1)).add ((gate 1 1).mul hf |>.mul (gate 1 1)))

theorem aeval (hf : Approx F) (p : Polynomial ℝ) :
    Approx (fun K _ _ Z => Polynomial.aeval (F K Z) p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp_rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact unit.scale a
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | monomial n a h =>
    simp_rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    simp_rw [map_mul] at h
    exact h.mul hf

theorem functional (hf : Approx F)
    (hH : ∀ (K : Type) [Fintype K] [DecidableEq K] (Z : Op K), Box Z → (F K Z).IsHermitian)
    (f : ℝ → ℝ) (h : Continuous f) : Approx (fun K _ _ Z => cfc f (F K Z)) := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := hf.bounded
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-B) B f h.continuousOn
    (ε/2) (by positivity)
  obtain ⟨p,hp⟩ := hf.aeval q (ε/2) (by positivity)
  refine ⟨p, fun K _ _ Z hz => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Polynomial.aeval (F K Z) q) _).trans
    ((add_le_add (hp K Z hz) ?_).trans_eq (show ε/2+ε/2 = ε by ring))
  rcases isEmpty_or_nonempty K with hk | hk
  · rw [Subsingleton.elim (Polynomial.aeval (F K Z) q) (cfc f (F K Z)), sub_self,norm_zero]
    positivity
  have hh := (hH K Z hz).isSelfAdjoint
  rw [← cfc_polynomial q (F K Z) hh,
    ← cfc_sub q.eval f (F K Z) (by fun_prop) h.continuousOn]
  apply norm_cfc_le (by positivity)
  intro x hx
  have h1 := (spectrum.norm_le_norm_of_mem hx).trans (hb K Z hz)
  rw [Real.norm_eq_abs] at h1 ⊢
  exact (hq x (abs_le.mp h1)).le

end Approx
end
end Choi
end QuantumCDS
end


-- Quantum/ChoiLipschitz.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K]

theorem pair_nuclear (W Z : Matrix K K ℂ) : pair W Z ≤ ‖W‖ * nuclear Z := by
  by_cases hw : W = 0
  · simp [hw,pair]
  have h : 0 < ‖W‖ := norm_pos_iff.mpr hw
  have hw' : ‖‖W‖⁻¹ • W‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']
  have hh : pair (‖W‖⁻¹ • W) Z ≤ nuclear Z := re_trace_mul_le_nuclear hw' Z
  rwa [pair_smul, inv_mul_le_iff₀ h] at hh

theorem abs_pair_nuclear (W Z : Matrix K K ℂ) : |pair W Z| ≤ ‖W‖ * nuclear Z := by
  refine abs_le.mpr ⟨neg_le.mp ?_, pair_nuclear _ _⟩
  simpa [pair] using pair_nuclear (-W) Z

theorem nuclear_mul_le (W Z : Matrix K K ℂ) : nuclear (W * Z) ≤ ‖W‖ * nuclear Z := by
  rw [← Loss.polar_nuclear, ← mul_assoc]
  refine (pair_nuclear _ _).trans (mul_le_mul_of_nonneg_right ?_ (nuclear_nonneg _))
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (Loss.polar_norm _))

theorem nuclear_mul_le' (W Z : Matrix K K ℂ) : nuclear (W * Z) ≤ ‖Z‖ * nuclear W := by
  rw [← Loss.polar_nuclear, ← mul_assoc, trace_mul_cycle]
  refine (pair_nuclear _ _).trans (mul_le_mul_of_nonneg_right ?_ (nuclear_nonneg _))
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (Loss.polar_norm _))

theorem nuclear_smul_real (a : ℝ) (Z : Matrix K K ℂ) : nuclear (a • Z) = |a| * nuclear Z := by
  have he : a • Z = (a:ℂ) • Z := by ext; simp [Complex.real_smul]
  rw [he, nuclear_smul, Complex.norm_real,Real.norm_eq_abs]

theorem nuclear_zero : nuclear (0 : Matrix K K ℂ) = 0 := by
  simpa using nuclear_smul (0:ℂ) (1 : Matrix K K ℂ)

namespace Expr

def lip (M : ℝ) : Expr → ℝ
  | input => 1
  | unit | gate _ _ => 0
  | add p q => lip M p + lip M q
  | mul p q => size M p * lip M q + size M q * lip M p
  | scale a p => |a| * lip M p

theorem lip_nonneg {M : ℝ} (h : 0 ≤ M) (p : Expr) : 0 ≤ lip M p := by
  induction p with
  | mul p q hp hq =>
    have := size_nonneg h p
    have := size_nonneg h q
    rw [lip]
    positivity
  | _ => simp only [lip]; positivity

theorem nuclear_run {M : ℝ} {Z Y : Op K} (hz : ‖Z‖ ≤ M) (hy : ‖Y‖ ≤ M) (p : Expr) :
    nuclear (run Z p - run Y p) ≤ lip M p * nuclear (Z-Y) := by
  have h := (norm_nonneg _).trans hz
  induction p with
  | input => simp [run,lip]
  | unit | gate _ _ => simp [run,lip,nuclear_zero]
  | add p q hp hq =>
    rw [run, run, add_sub_add_comm, lip, add_mul]
    exact (nuclear_add_le _ _).trans (add_le_add hp hq)
  | scale a p hp =>
    rw [run,run, ← smul_sub, nuclear_smul_real,lip,mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  | mul p q hp hq =>
    have he : run Z (mul p q) - run Y (mul p q) =
        run Z p * (run Z q - run Y q) + (run Z p - run Y p) * run Y q := by
      rw [run,run,mul_sub,sub_mul,sub_add_sub_cancel]
    rw [he,lip,add_mul,mul_assoc,mul_assoc]
    exact (nuclear_add_le _ _).trans (add_le_add
      ((nuclear_mul_le _ _).trans (mul_le_mul (norm_le hz _) hq (nuclear_nonneg _) (size_nonneg h _)))
      ((nuclear_mul_le' _ _).trans (mul_le_mul (norm_le hy _) hp (nuclear_nonneg _) (size_nonneg h _))))

theorem trace_bound {M : ℝ} {Z Y : Op K} (hz : ‖Z‖ ≤ M) (hy : ‖Y‖ ≤ M) (p : Expr) :
    |(run Z p).trace.re - (run Y p).trace.re| ≤ lip M p * nuclear (Z-Y) := by
  rw [← Complex.sub_re, ← trace_sub, ← pair_one, pair_comm]
  exact (abs_pair_nuclear _ _).trans
    ((mul_le_of_le_one_left (nuclear_nonneg _) one_norm).trans (nuclear_run hz hy p))

end Expr
end
end Choi
end QuantumCDS
end


-- Quantum/ChoiGradient.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K]

variable {A B V : Matrix K K ℂ}

theorem excess_hermitian (A : Matrix K K ℂ) : (excess A).IsHermitian :=
  (excess_nonneg A).posSemidef.isHermitian

theorem excess_le {V : Matrix K K ℂ} (ha : A.IsHermitian) (hv : 0 ≤ V) :
    pair (A-1) V ≤ pair (excess A) V := by
  rw [pair_comm, pair_comm (excess A)]
  exact pair_mono hv (excess_ge ha)

theorem excess_support (ha : A.IsHermitian) (hb : B.IsHermitian) :
    square (excess A) + 2 * pair (excess A) (B-A) ≤ square (excess B) := by
  have h := square_nonneg ((excess_hermitian A).sub (excess_hermitian B))
  have he := pair_excess ha
  have hle := excess_le hb (excess_nonneg A)
  simp only [square,pair_sub,pair_sub',pair_comm] at *
  linarith

theorem excess_growth (ha : A.IsHermitian) (hb : B.IsHermitian) :
    square (excess B) ≤ square (excess A) + 2 * pair (excess A) (B-A) + square (B-A) := by
  have h := square_nonneg (((excess_hermitian B).sub (excess_hermitian A)).sub (hb.sub ha))
  have he := pair_excess hb
  have hle := excess_le ha (excess_nonneg B)
  simp only [square,pair_sub,pair_sub',pair_comm] at *
  linarith

theorem excess_vanishes (ha : A.IsHermitian) (h : A ≤ 1) : square (excess A) = 0 := by
  refine le_antisymm ?_ (square_nonneg (excess_hermitian A))
  rw [← pair_excess ha, pair_sub, pair_comm A, pair_comm (1 : Matrix K K ℂ)]
  exact sub_nonpos.mpr (pair_mono (excess_nonneg A) h)

def objective (c : ℝ) (Z W : Op K) : ℝ :=
  eval Z W - c * square (excess (marginal W))

def grad (c : ℝ) (Z W : Op K) : Op K :=
  (1/2:ℝ) • Z - (2*c) • lift (excess (marginal W))

variable {c : ℝ} {Z W Y : Op K}

theorem grad_hermitian (c : ℝ) (hz : Z.IsHermitian) (W : Op K) :
    (grad c Z W).IsHermitian :=
  (hz.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (1/2:ℝ))).sub
    ((lift_hermitian (excess_hermitian _)).smul (by simp [IsSelfAdjoint]))

theorem objective_feasible (c : ℝ) (Z : Op K) (hw : Feasible W) :
    objective c Z W = eval Z W := by
  have he := excess_vanishes (marginal_hermitian hw.1.posSemidef.isHermitian) hw.2
  rw [objective, he, mul_zero, sub_zero]

theorem pair_grad (c : ℝ) (Z W Y : Op K) :
    pair (grad c Z W) (Y-W) = eval Z Y - eval Z W -
      2*c * pair (excess (marginal W)) (marginal Y-marginal W) := by
  rw [grad, pair_sub, pair_smul, pair_smul, pair_lift, marginal_sub, pair_sub' Z]
  change 1/2 * (pair Z Y - pair Z W) - _ = pair Z Y / 2 - pair Z W / 2 - _
  ring

theorem objective_upper (hc : 0 ≤ c) (Z : Op K) (hw : W.IsHermitian) (hy : Y.IsHermitian) :
    objective c Z Y ≤ objective c Z W + pair (grad c Z W) (Y-W) := by
  have h := mul_le_mul_of_nonneg_left
    (excess_support (marginal_hermitian hw) (marginal_hermitian hy)) hc
  rw [pair_grad, objective, objective]
  linarith

theorem objective_lower (hc : 0 ≤ c) (Z : Op K) (hw : W.IsHermitian) (hy : Y.IsHermitian) :
    objective c Z W + pair (grad c Z W) (Y-W) - 2*c*square (Y-W) ≤ objective c Z Y := by
  have h := mul_le_mul_of_nonneg_left
    (excess_growth (marginal_hermitian hw) (marginal_hermitian hy)) hc
  have h' := mul_le_mul_of_nonneg_left (square_marginal (hy.sub hw)) hc
  rw [marginal_sub] at h'
  rw [pair_grad, objective, objective]
  linarith

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiStep.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K]

variable {c : ℝ} {Z W U : Op K}

def step (c : ℝ) (Z W : Op K) : Op K := clip (W + (4*c)⁻¹ • grad c Z W)

theorem step_input (c : ℝ) (hz : Z.IsHermitian) (hw : Box W) :
    (W + (4*c)⁻¹ • grad c Z W).IsHermitian :=
  hw.1.posSemidef.isHermitian.add ((grad_hermitian c hz W).smul (by simp [IsSelfAdjoint]))

theorem step_box (c : ℝ) (hz : Z.IsHermitian) (hw : Box W) : Box (step c Z W) :=
  clip_box (step_input c hz hw)

private theorem projected (hc : 0 < c) (hz : Z.IsHermitian) (hw : Box W) (hu : Box U) :
    pair (grad c Z W) (U-step c Z W) ≤ 4*c * pair (step c Z W-W) (U-step c Z W) := by
  let Y := step c Z W
  have hh : pair (W + (4*c)⁻¹ • grad c Z W - Y) (U-Y) ≤ 0 :=
    clip_ineq (step_input c hz hw) hu
  rw [pair_sub, pair_add, pair_smul] at hh
  have h : (4*c)⁻¹ * pair (grad c Z W) (U-Y) ≤ pair (Y-W) (U-Y) := by
    rw [pair_sub]
    linarith
  exact (inv_mul_le_iff₀ (by positivity : 0 < 4*c)).mp h

theorem progress (hc : 0 < c) (hz : Z.IsHermitian) (hw : Box W) (hu : Box U) :
    objective c Z U - objective c Z (step c Z W) ≤
      2*c * (square (U-W) - square (U-step c Z W)) := by
  let Y := step c Z W
  have h1 := objective_upper hc.le Z hw.1.posSemidef.isHermitian hu.1.posSemidef.isHermitian
  have h2 := objective_lower hc.le Z hw.1.posSemidef.isHermitian
    (step_box c hz hw).1.posSemidef.isHermitian
  have h3 := projected hc hz hw hu
  have he : square (U-W) - square (U-Y) = 2*pair (Y-W) (U-Y) + square (Y-W) := by
    simp only [square,pair_sub',pair_comm]
    ring
  unfold Y at he
  rw [he]
  rw [pair_sub'] at h1 h2 h3
  linarith

theorem progress_mono (hc : 0 < c) (hz : Z.IsHermitian) (hw : Box W) :
    objective c Z W ≤ objective c Z (step c Z W) := by
  have h := progress hc hz hw hw
  have hsq := square_nonneg
    (hw.1.posSemidef.isHermitian.sub (step_box c hz hw).1.posSemidef.isHermitian)
  have he : square (W-W) = 0 := by simp [square, pair]
  rw [he] at h
  linarith [mul_nonneg hc.le hsq]

def iterate (c : ℝ) (Z : Op K) : ℕ → Op K
  | 0 => 0
  | m+1 => step c Z (iterate c Z m)

theorem iterate_box (c : ℝ) (hz : Z.IsHermitian) (m : ℕ) : Box (iterate c Z m) := by
  induction m with
  | zero => exact ⟨le_rfl, feasible_zero.le_two⟩
  | succ m ih => exact step_box c hz ih

theorem iterate_bound (hc : 0 < c) (hz : Z.IsHermitian) (hu : Box U) (m : ℕ) :
    m * (objective c Z U - objective c Z (iterate c Z m)) +
        2*c*square (U-iterate c Z m) ≤ 2*c*square U := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    have hw := iterate_box c hz m
    have h := progress hc hz hw hu
    have hm := mul_le_mul_of_nonneg_left (progress_mono hc hz hw) (Nat.cast_nonneg (α := ℝ) m)
    rw [iterate, Nat.cast_succ]
    linarith

theorem compare (hc : 0 < c) (hz : Z.IsHermitian) (hu : Feasible U)
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 2*c ≤ (m:ℝ)*t) :
    eval Z U - t*(Uᴴ*U).trace.re ≤ objective c Z (iterate c Z m) := by
  have h := iterate_bound hc hz ⟨hu.1,hu.le_two⟩ m
  rw [objective_feasible c Z hu] at h
  have hp := square_nonneg (hu.1.posSemidef.isHermitian.sub
    (iterate_box c hz m).1.posSemidef.isHermitian)
  rw [hu.1.posSemidef.isHermitian.eq]
  change eval Z U - t*square U ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  linarith [mul_nonneg hc.le hp, mul_le_mul_of_nonneg_right ht
    (square_nonneg hu.1.posSemidef.isHermitian)]

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiRepair.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {Z W : Op K}

def repair (W : Op K) : Op K :=
  let J := lift (shrink (marginal W))
  J * W * J

omit [DecidableEq K] in
private theorem sandwich {X : Op K} (hx : X.IsHermitian) (hw : 0 ≤ W) : 0 ≤ X * W * X := by
  have hh := hw.posSemidef.mul_mul_conjTranspose_same X
  rw [hx.eq] at hh
  exact hh.nonneg

theorem repair_feasible (hw : 0 ≤ W) : Feasible (repair W) := by
  refine ⟨sandwich (lift_hermitian (shrink_hermitian _)) hw, ?_⟩
  unfold repair
  rw [marginal_mul_lift, marginal_lift_mul]
  exact shrink_feasible (marginal_hermitian hw.posSemidef.isHermitian)

private theorem shrink_square {A : Matrix K K ℂ} (ha : A.IsHermitian) :
    square (1 - lift (shrink A)) ≤ 2*square (excess A) := by
  have he : 1 - lift (shrink A) = lift (1-shrink A) := by rw [lift_sub, lift_one]
  rw [he,square_lift]
  have h := pair_mono (PosSemidef.one (n := K) (R := ℂ)).nonneg (shrink_error ha)
  simp only [pair, one_mul] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private theorem sandwich_cost {X : Op K} (hz : Box Z) (hw : Box W) (hx : X.IsHermitian) :
    pair Z (X * W * X) ≤ 4*square X := by
  have h1 := pair_trace_bound (sandwich hx hw.1) hz.2
  have hxx : 0 ≤ X * X := by
    have h := posSemidef_conjTranspose_mul_self X
    rw [hx.eq] at h
    exact h.nonneg
  have h2 := pair_trace_bound hxx hw.2
  rw [trace_mul_cycle, trace_mul_comm (X*X)] at h1
  unfold square pair at *
  linarith

private theorem sandwich_loss {J : Op K} (hj : J.IsHermitian) (hz : Box Z) (hw : Box W)
    {r : ℝ} (hr : 0 < r) :
    r*(eval Z W - eval Z (J*W*J)) ≤ r^2*Z.trace.re + 2*square (1-J) := by
  let X := 1-J
  have hx : X.IsHermitian := PosSemidef.one.isHermitian.sub hj
  have hh := pair_nonneg hz.1 (sandwich
    ((PosSemidef.one.isHermitian.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint r)).sub hx) hw.1)
  have he : J*W*J = W - X*W - W*X + X*W*X := by
    unfold X
    noncomm_ring
  rw [he]
  have h0 := mul_nonneg hr.le (pair_nonneg hz.1 (sandwich hx hw.1))
  have h1 := mul_le_mul_of_nonneg_left (pair_trace_bound hz.1 hw.2) (sq_nonneg r)
  rw [pair_comm W] at h1
  have h2 := sandwich_cost hz hw hx
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    pair_sub',pair_smul'] at hh
  change r*(pair Z W/2 - pair Z _/2) ≤ _ + 2*square X
  rw [pair_add', pair_sub',pair_sub']
  linarith

theorem repair_cost {r : ℝ} (hr : 0 < r) (hz : Box Z) (hw : Box W) :
    objective (4/r) Z W - r*Z.trace.re ≤ eval Z (repair W) := by
  have h1 := sandwich_loss (lift_hermitian (shrink_hermitian (marginal W))) hz hw hr
  have h2 := shrink_square (marginal_hermitian hw.1.posSemidef.isHermitian)
  apply le_of_mul_le_mul_left _ hr
  rw [objective, mul_sub, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
  unfold repair
  linarith

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiAlgorithm.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Approx

theorem lifted {F : Family} (hf : Approx F)
    (hh : ∀ (K : Type) [Fintype K] [DecidableEq K] (Z : Op K), Box Z → (F K Z).IsHermitian)
    (f : ℝ → ℝ) (hc : Continuous f) :
    Approx (fun K _ _ Z => lift (cfc f (marginal (F K Z)))) := by
  intro ε hε
  obtain ⟨p,hp⟩ := hf.lift_marginal.functional
    (fun K _ _ Z hz => lift_hermitian (marginal_hermitian (hh K Z hz))) f hc ε hε
  refine ⟨p,fun K _ _ Z hz => ?_⟩
  change ‖Expr.run Z p - lift (cfc f (marginal (F K Z)))‖ ≤ ε
  rw [lift_cfc hc (marginal_hermitian (hh K Z hz)).isSelfAdjoint]
  exact hp K Z hz

theorem steps (c : ℝ) (m : ℕ) : Approx (fun _ _ _ Z => iterate c Z m) := by
  induction m with
  | zero => simpa only [zero_smul,iterate] using unit.scale 0
  | succ m ih =>
    have h := ih.lifted (fun _ _ _ _ hz =>
      (iterate_box c hz.1.posSemidef.isHermitian m).1.posSemidef.isHermitian)
      (fun x => max (x-1) 0) (by fun_prop)
    have hg := (input.scale (1/2)).sub (h.scale (2*c))
    exact (ih.add (hg.scale (4*c)⁻¹)).functional (fun _ _ _ _ hz =>
      step_input c hz.1.posSemidef.isHermitian (iterate_box c hz.1.posSemidef.isHermitian m))
      (fun x => min 2 (max x 0)) (by fun_prop)

theorem repaired (c : ℝ) (m : ℕ) : Approx (fun _ _ _ Z => repair (iterate c Z m)) := by
  have h := (steps c m).lifted (fun _ _ _ _ hz =>
    (iterate_box c hz.1.posSemidef.isHermitian m).1.posSemidef.isHermitian)
    (fun x => max 0 (min 1 (2-x))) (by fun_prop)
  exact (h.mul (steps c m)).mul h

end Approx

variable {K : Type} [Fintype K] [DecidableEq K]

theorem nuclear_of_nonneg {A : Matrix K K ℂ} (ha : 0 ≤ A) : nuclear A = A.trace.re := by
  let U := (ha.posSemidef.isHermitian.eigenvectorUnitary : Matrix K K ℂ)
  let d := ha.posSemidef.isHermitian.eigenvalues
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hu' : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have he : A = U * Loss.D d * Uᴴ := by
    have h := ha.posSemidef.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hgram : (A*U)ᴴ * (A*U) = Loss.D (fun i => d i^2) := by
    have huA : A*U = U * Loss.D d := by rw [he,mul_assoc,hu',mul_one]
    rw [huA,conjTranspose_mul,Loss.D_star,mul_assoc,← mul_assoc Uᴴ,hu',one_mul,Loss.D_mul]
    simp only [pow_two]
  have h := Loss.sum_singular_of_gram hu ha.posSemidef.eigenvalues_nonneg hgram id
  rw [nuclear, ha.posSemidef.isHermitian.trace_eq_sum_eigenvalues,
    Complex.re_sum]
  exact h.trans (Finset.sum_congr rfl fun _ _ => rfl)

theorem eval_error {Z W Y : Op K} {ξ : ℝ} (hz : 0 ≤ Z) (h : ‖W-Y‖ ≤ ξ) :
    |eval Z W - eval Z Y| ≤ ξ * Z.trace.re / 2 := by
  have hh := abs_pair_nuclear (W-Y) Z
  rw [nuclear_of_nonneg hz, pair_comm, pair_sub'] at hh
  change |pair Z W/2 - pair Z Y/2| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_right h (Complex.le_def.mp hz.posSemidef.trace_nonneg).1))
    (by norm_num)

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiWords.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Terms

def run (p : Terms) (Z : Op K) : Matrix K K ℂ := ∑ i, p.a i • word Z (p.w i)

def single (a : ℝ) (w : List Letter) : Terms := ⟨Unit, fun _ => a, fun _ => w⟩

def add (p q : Terms) : Terms :=
  ⟨p.I ⊕ q.I, Sum.elim p.a q.a, Sum.elim p.w q.w⟩

def scale (a : ℝ) (p : Terms) : Terms := ⟨p.I, fun i => a*p.a i, p.w⟩

def mul (p q : Terms) : Terms :=
  ⟨p.I × q.I, fun i => p.a i.1 * q.a i.2, fun i => p.w i.1 ++ q.w i.2⟩

theorem single_run (a : ℝ) (w : List Letter) (Z : Op K) :
    (single a w).run Z = a • word Z w := by
  change (∑ _ : Unit, a • word Z w) = _
  rw [Fintype.sum_unique]

theorem add_run (p q : Terms) (Z : Op K) : (p.add q).run Z = p.run Z + q.run Z := by
  change (∑ i : p.I ⊕ q.I, Sum.elim p.a q.a i • word Z (Sum.elim p.w q.w i)) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem scale_run (a : ℝ) (p : Terms) (Z : Op K) : (p.scale a).run Z = a • p.run Z := by
  change (∑ i : p.I, (a*p.a i) • word Z (p.w i)) = _
  rw [run, smul_sum]
  exact sum_congr rfl fun i _ => mul_smul _ _ _

theorem mul_run (p q : Terms) (Z : Op K) : (p.mul q).run Z = p.run Z * q.run Z := by
  change (∑ i : p.I × q.I, (p.a i.1 * q.a i.2) • word Z (p.w i.1 ++ q.w i.2)) = _
  rw [Fintype.sum_prod_type,run,run,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_smul]
  simp only [word,List.map_append,List.prod_append]

end Terms

def Expr.expand : Expr → Q → Q → Terms
  | .input, s, t => Terms.single 1 [(s,t)]
  | .unit, s, t => Terms.single (if s = t then 1 else 0) []
  | .gate u v, s, t => Terms.single (if s = u ∧ t = v then 1 else 0) []
  | .scale a p, s, t => (p.expand s t).scale a
  | .add p q, s, t => (p.expand s t).add (q.expand s t)
  | .mul p q, s, t =>
    ((p.expand s 0).mul (q.expand 0 t)).add ((p.expand s 1).mul (q.expand 1 t))

omit [DecidableEq K] in
theorem block_mul (X Y : Op K) (s t : Q) : block (X*Y) s t =
    block X s 0 * block Y 0 t + block X s 1 * block Y 1 t := by
  ext i j
  simp only [block, submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

theorem Expr.expand_run (p : Expr) (Z : Op K) (s t : Q) :
    (p.expand s t).run Z = block (run Z p) s t := by
  induction p generalizing s t with
  | input => simp [expand,run,Terms.single_run,word]
  | unit =>
    ext i j
    simp only [expand,run,Terms.single_run,word,List.map_nil,List.prod_nil,
      block,submatrix_apply,Matrix.smul_apply,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  | gate u v =>
    simp only [expand,run,Terms.single_run,word,List.map_nil,List.prod_nil,gate_block]
    split <;> simp
  | scale a p hp => rw [expand,run,Terms.scale_run,hp]; rfl
  | add p q hp hq => rw [expand,run,Terms.add_run,hp,hq]; rfl
  | mul p q hp hq => simp only [expand,run,Terms.add_run,Terms.mul_run,hp,hq,block_mul]

omit [DecidableEq K] in
theorem trace_blocks (X Y : Op K) :
    (X*Y).trace = ∑ p : Letter, (block X p.1 p.2 * block Y p.2 p.1).trace := by
  rw [← trace_marginal, marginal,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [block_mul, trace_add,Fin.sum_univ_two]

def Expr.terms (p : Expr) (i : Letter) := p.expand i.2 i.1

def Expr.scorePoly (p : Expr) : TracePolynomial :=
  let I := Σ i : Letter, (p.terms i).I
  let e := (Fintype.equivFin I).symm
  { m := Fintype.card I
    coeff := fun j => (p.terms (e j).1).a (e j).2 / 2
    words := fun j => (e j).1 :: (p.terms (e j).1).w (e j).2
    ne_nil := fun _ => List.cons_ne_nil _ _ }

theorem Expr.scorePoly_apply (p : Expr) (Z : Op K) : p.scorePoly.apply Z = eval Z (run Z p) := by
  let I := Σ i : Letter, (p.terms i).I
  let e := (Fintype.equivFin I).symm
  let f (z : I) := (p.terms z.1).a z.2 / 2 * (word Z (z.1 :: (p.terms z.1).w z.2)).trace.re
  change (∑ j, f (e j)) = _
  rw [e.sum_comp f,Fintype.sum_sigma,eval,trace_blocks,Complex.re_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← expand_run,Terms.run,Matrix.mul_sum,trace_sum,Complex.re_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [f,terms,word,List.map_cons,List.prod_cons,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiProof.lean

section

namespace QuantumCDS.Choi

open Matrix

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem polynomial_approximation : PolynomialApproximation := by
  intro ξ hξ
  let r := ξ/2
  let c := 4/r
  let m := ⌈2*c/ξ⌉₊
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < c := by unfold c; positivity
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have ht : 2*c ≤ (m:ℝ)*ξ := (div_le_iff₀ hξ).mp (Nat.le_ceil _)
  obtain ⟨p,hp⟩ := Approx.repaired c m ξ hξ
  refine ⟨p.scorePoly,?_,?_⟩
  · intro K _ _ Z U hz hz' hu
    have hZ : Box Z := ⟨hz,hz'⟩
    have hW := iterate_box c hz.posSemidef.isHermitian m
    have h1 := compare hc hz.posSemidef.isHermitian hu hm ht
    have h2 : objective c Z (iterate c Z m) - ξ/2*Z.trace.re ≤
        eval Z (repair (iterate c Z m)) := repair_cost hr hZ hW
    have h3 := eval_le_opt Z (repair_feasible hW.1)
    have h4 : |eval Z (Expr.run Z p) - eval Z (repair (iterate c Z m))| ≤
        ξ*Z.trace.re/2 := eval_error hz (hp K Z hZ)
    obtain ⟨hlo,hhi⟩ := abs_le.mp h4
    have hn : 0 ≤ Z.trace.re := (Complex.le_def.mp hz.posSemidef.trace_nonneg).1
    rw [Expr.scorePoly_apply]
    constructor <;> linarith [mul_nonneg hξ.le hn]
  · intro M hM
    let q := Expr.mul .input p
    have hq := Expr.lip_nonneg hM.le q
    refine ⟨1 + Expr.lip M q, by positivity, ?_⟩
    intro K _ _ Z Y hz hy
    rw [Expr.scorePoly_apply,Expr.scorePoly_apply,eval,eval,← sub_div,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    change |(Expr.run Z q).trace.re - (Expr.run Y q).trace.re| / 2 ≤ _
    have hl := Expr.trace_bound hz hy q
    linarith [nuclear_nonneg (Z-Y), mul_nonneg hq (nuclear_nonneg (Z-Y))]

end Choi
end QuantumCDS
end


-- Quantum/Representation.lean

section

namespace QuantumCDS

noncomputable section

open Real Finset

namespace QubitPair

variable {A B : Type} {n : ℕ}

def apply (p : QubitPair) (s : Bool)
    (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) :
    Matrix ((p.J × A) × B) ((p.J × A) × B) ℂ :=
  fun i j => ∑ q, ∑ t, p.coeff s i.1.1 j.1.1 q t * Z ((q,i.1.2),i.2) ((t,j.1.2),j.2)

def table (p : QubitPair) (s : Bool) (M : Table n (Q × A) B) : Table n (p.J × A) B :=
  fun x y => p.apply s (M x y)

theorem apply_sub (p : QubitPair) (s : Bool)
    (Z Y : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) :
    p.apply s (Z - Y) = p.apply s Z - p.apply s Y := by
  ext i j
  simp only [apply, Matrix.sub_apply, mul_sub, sum_sub_distrib]

theorem rank (p : QubitPair) (s : Bool) {M : Table n (Q × A) B} {r : ℕ} (hm : HasRank M r) :
    HasRank (p.table s M) r := by
  obtain ⟨u,v,h⟩ := hm
  refine ⟨fun x i j a => ∑ q, ∑ t, p.coeff s i.1 j.1 q t * u x (q,i.2) (t,j.2) a, v, ?_⟩
  intro x y i j k l
  simp only [table, apply, h, mul_sum, sum_mul, mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The trace norm estimate also applies to non-Hermitian inputs. -/
structure Valid (p : QubitPair) (L : ℝ) : Prop where
  preserves : ∀ (s : Bool) {A B : Type} [Fintype A] [Fintype B]
    (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ), density Z → density (p.apply s Z)
  spectrum : ∀ (s : Bool) {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) (b : ℝ), density Z →
      boundedSpectrum Z b → boundedSpectrum (p.apply s Z) (b+1)
  amplification : ∀ (s : Bool) {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ),
      nuclear (p.apply s Z) ≤ L * nuclear Z

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem prepared {p : QubitPair} {c b L : ℝ} (hp : p.Valid L) (hL : 1 ≤ L)
    (hc : 1 ≤ c) (hb : 1 ≤ b) (s : Bool) {M : Table n (Q × A) B} (hm : Prepared M c b) :
    Prepared (p.table s M) (c+1+c*logb 2 L) b := by
  have hL' : 0 < L := by linarith
  have hC : 0 ≤ c*logb 2 L :=
    mul_nonneg (by linarith) (logb_nonneg (by norm_num) hL)
  constructor
  · intro x y
    obtain ⟨hd,hs⟩ := hm.1 x y
    have hd' := hp.preserves s _ hd
    exact ⟨hd', (hp.spectrum s _ _ hd hs).mono hd' (by nlinarith)⟩
  intro ξ hξ hξ'
  have hsmall : ξ/L < 1/2 := (div_lt_iff₀ hL').mpr (by linarith)
  obtain ⟨R,r,hR,hr,he⟩ := hm.2 (ξ/L) (by positivity) hsmall
  refine ⟨p.table s R, r, p.rank s hR, ?_, ?_⟩
  · have hlog := logb_nonneg (by norm_num : (1:ℝ) < 2)
      ((le_div_iff₀ hξ).mpr (by linarith) : 1 ≤ 1/ξ)
    rw [show 1/(ξ/L) = L*(1/ξ) by field_simp, logb_mul (by positivity) (by positivity)] at hr
    linarith [mul_nonneg hC hlog, mul_le_mul_of_nonneg_left hb hC]
  · intro x y
    unfold table
    rw [← apply_sub]
    exact (hp.amplification s _).trans ((mul_le_mul_of_nonneg_left (he x y) hL'.le).trans_eq
      (by field_simp))

def difference (p : QubitPair) (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ) : ℝ :=
  deficit (p.apply true Z) - deficit (p.apply false Z)

end QubitPair

/-- Uniform representation on every finite ancillary space, written in the
same order of qubit and message indices used by the decoder. -/
def Representation : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ (m : ℕ) (a : Fin m → ℝ) (p : Fin m → QubitPair) (L : ℝ),
      1 ≤ L ∧ (∀ i, (p i).Valid L) ∧
      ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ), density Z →
        |best Z - ∑ i, a i * (p i).difference Z| ≤ η

theorem decoder_of_representation (hr : Representation) : DecoderApproximation := by
  intro η c hη _ hc
  obtain ⟨m,a,p,L,hL,hp,ha⟩ := hr η hη
  let w : Fin m ⊕ Fin m → ℝ := Sum.elim a (fun i => -a i)
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  have hcL : 0 ≤ c*logb 2 L := mul_nonneg (by linarith) (logb_nonneg (by norm_num) hL)
  refine ⟨c+1+c*logb 2 L, 1 + ∑ i, |w i|, by linarith, by positivity, ?_⟩
  intro n b hb A B _ _ _ _ M hm
  let f : Fin m ⊕ Fin m → Word n → Word n → ℝ := Sum.elim
    (fun i x y => deficit ((p i).apply true (M x y)))
    (fun i x y => deficit ((p i).apply false (M x y)))
  refine ⟨m+m, fun j => w (e.symm j), fun j => f (e.symm j), ?_, ?_, ?_⟩
  · rw [e.symm.sum_comp (fun j => |w j|)]
    exact le_add_of_nonneg_left zero_le_one
  · intro j
    change Entropic n (f (e.symm j)) _ b
    cases e.symm j with
    | inl i =>
      exact ⟨(p i).J × A, B, inferInstance, inferInstance, inferInstance, inferInstance,
        (p i).table true M, QubitPair.prepared (hp i) hL hc hb.1 true hm, rfl⟩
    | inr i =>
      exact ⟨(p i).J × A, B, inferInstance, inferInstance, inferInstance, inferInstance,
        (p i).table false M, QubitPair.prepared (hp i) hL hc hb.1 false hm, rfl⟩
  · intro x y
    rw [e.symm.sum_comp (fun j => w j * f j x y), Fintype.sum_sum_type]
    simpa only [w, f, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib,
      QubitPair.difference, mul_add, mul_neg, sum_add_distrib, sum_sub_distrib, sub_eq_add_neg] using
      ha A B (M x y) (hm.1 x y).1

end
end QuantumCDS
end


-- Quantum/Uniform.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]

abbrev Input.K (x : Input) := x.A × x.B

def Input.state (x : Input) : Op x.K := blocks x.Z

theorem Input.nonneg (x : Input) : 0 ≤ x.state := blocks_nonneg x.hd.1.nonneg

theorem Input.unit (x : Input) : x.state.trace = 1 := by
  exact (Fintype.sum_equiv (Equiv.prodAssoc Q x.A x.B).symm _ (fun i => x.Z i i) (fun _ => rfl)).trans x.hd.2

abbrev Family := Input → ℝ → ℝ

def avg (f : ℝ → ℝ) (T : ℝ) := ∫ u in (T+1)⁻¹..(T+1), f u

def Exact (f : Input → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℝ) (p : I → QubitPair) (L : ℝ),
    1 ≤ L ∧ (∀ i, (p i).Valid L) ∧ ∀ x : Input, f x = ∑ i, a i * (p i).difference x.Z

def Approx (F : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : Input → ℝ, Exact f ∧
    ∀ x, ∀ᶠ T in atTop, |F x T - f x| ≤ ε

theorem valid_mono {p : QubitPair} {L R : ℝ} (h : p.Valid L) (hl : L ≤ R) : p.Valid R :=
  ⟨h.preserves, h.spectrum, fun s {_ _} _ _ _ _ Z =>
    (h.amplification s Z).trans (mul_le_mul_of_nonneg_right hl (nuclear_nonneg _))⟩

theorem Exact.add {f g : Input → ℝ} (hf : Exact f) (hg : Exact g) :
    Exact (fun x => f x + g x) := by
  obtain ⟨I,_,a,p,L,hL,hp,he⟩ := hf
  obtain ⟨J,_,b,q,R,hR,hq,hk⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim p q,max L R,hL.trans (le_max_left _ _),
    ?_,?_⟩
  · rintro (i|j)
    · exact valid_mono (hp i) (le_max_left _ _)
    · exact valid_mono (hq j) (le_max_right _ _)
  · intro x
    simp only [he, hk, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem Exact.mul {f : Input → ℝ} (hf : Exact f) (c : ℝ) : Exact (fun x => c * f x) := by
  obtain ⟨I,_,a,p,L,hL,hp,he⟩ := hf
  refine ⟨I,inferInstance,fun i => c * a i,p,L,hL,hp,?_⟩
  intro x
  simp only [he, mul_sum, mul_assoc]

theorem Exact.approx {f : Input → ℝ} (hf : Exact f) : Approx (fun x _ => f x) :=
  fun _ h => ⟨_,hf,fun _ => Eventually.of_forall fun _ => by simpa using h.le⟩

theorem approx_pair (p : QubitPair) {L : ℝ} (hL : 1 ≤ L) (hp : p.Valid L) :
    Approx (fun x _ => p.difference x.Z) := by
  apply Exact.approx
  exact ⟨Unit,inferInstance,fun _ => 1,fun _ => p,L,hL,fun _ => hp,fun _ => by simp⟩

theorem approx_zero : Approx (fun _ _ => 0) := by
  apply Exact.approx
  exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,1,le_rfl,fun i => i.elim,fun _ => by simp⟩

theorem Approx.add {F G : Family} (hf : Approx F) (hg : Approx G) :
    Approx (fun x t => F x t + G x t) := by
  intro ε hε
  obtain ⟨f,hef,hf'⟩ := hf _ (half_pos hε)
  obtain ⟨g,heg,hg'⟩ := hg _ (half_pos hε)
  refine ⟨_,hef.add heg,fun x => ?_⟩
  filter_upwards [hf' x,hg' x] with t h1 h2
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith)

theorem Approx.mul {F : Family} (hf : Approx F) (c : ℝ) :
    Approx (fun x t => c * F x t) := by
  intro ε hε
  obtain ⟨f,hef,hf'⟩ := hf (ε/(|c|+1)) (by positivity)
  refine ⟨_,hef.mul c,fun x => ?_⟩
  filter_upwards [hf' x] with t h
  rw [← mul_sub, abs_mul]
  have hh := (le_div_iff₀ (by positivity : 0 < |c|+1)).mp h
  nlinarith only [hh, abs_nonneg (F x t - f x)]

omit [Fintype I] in
theorem approx_sum {F : I → Family} (s : Finset I) (h : ∀ i, Approx (F i)) :
    Approx (fun x t => ∑ i ∈ s, F i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

theorem approx_limit {F : Family} (h : ∀ ε : ℝ, 0 < ε →
    ∃ G : Family, Approx G ∧ ∀ x, ∀ᶠ t in atTop, |F x t - G x t| ≤ ε) : Approx F := by
  intro ε hε
  obtain ⟨G,hG,hg⟩ := h _ (half_pos hε)
  obtain ⟨f,hf,he⟩ := hG _ (half_pos hε)
  refine ⟨_,hf,fun x => ?_⟩
  filter_upwards [hg x,he x] with t h1 h2
  exact (abs_sub_le (F x t) (G x t) (f x)).trans (by linarith)

theorem approx_of_eventuallyEq {F G : Family} (h : ∀ x, F x =ᶠ[atTop] G x)
    (hg : Approx G) : Approx F := by
  refine approx_limit fun ε hε => ⟨_,hg,fun x => ?_⟩
  filter_upwards [h x] with t ht
  simpa [ht] using hε.le

theorem finish (h : Approx (fun x _ => opt x.state)) : Representation := by
  intro η hη
  obtain ⟨f,⟨I,_,a,p,L,hL,hp,he⟩,hf⟩ := h η hη
  let e := (Fintype.equivFin I).symm
  refine ⟨_,a ∘ e,p ∘ e,L,hL,fun i => hp _,?_⟩
  intro A B _ _ _ _ Z hz
  let x : Input := ⟨A,B,Z,hz⟩
  obtain ⟨t,ht⟩ := (hf x).exists
  rw [best_eq_opt hz.1.nonneg]
  rw [he x, ← Equiv.sum_comp e] at ht
  exact ht

end
end Uniform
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

abbrev Symbol := Option Letter

def piece (Z : Op K) : Symbol → Mat K
  | none => marginal Z
  | some (s,t) => block Z s t

def flip : Symbol → Symbol := Option.map Prod.swap

omit [Fintype K] in
theorem piece_star {Z : Op K} (hz : Z.IsHermitian) (a : Symbol) :
    piece Z (flip a) = (piece Z a)ᴴ := by
  rcases a with _|⟨s,t⟩
  · rw [piece, ← marginal_star, hz.eq]
    rfl
  · ext i j
    exact (congrFun (congrFun hz.eq (t,i)) (s,j)).symm

def rfun (u x : ℝ) : ℝ := (Real.sqrt (max x 0 + u))⁻¹

theorem rfun_cont {u : ℝ} (hu : 0 < u) : Continuous (rfun u) :=
  (Continuous.sqrt (by fun_prop : Continuous (fun x : ℝ => max x 0 + u))).inv₀ fun x =>
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right _ _) hu)).ne'

theorem rfun_contOn (x : ℝ) : ContinuousOn (fun u => rfun u x) (Ioi 0) :=
  (Continuous.sqrt (by fun_prop : Continuous (fun u : ℝ => max x 0 + u))).continuousOn.inv₀
    fun _ hu => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right _ _) hu)).ne'

variable [DecidableEq K]

def rad (P : Mat K) (u : ℝ) := cfc (rfun u) P

def wrap (P D : Mat K) (u : ℝ) := rad P u * D * rad P u

def chunk (Z : Op K) (u : ℝ) (a : Symbol) := wrap (marginal Z) (piece Z a) u

def product (Z : Op K) (u : ℝ) (w : List Symbol) : Mat K := (w.map (chunk Z u)).prod

def moment (w : List Symbol) : Family :=
  fun x => avg fun u => (product x.state u w).trace.re

def MomentApproximation : Prop := ∀ w : List Symbol, 3 ≤ w.length → Approx (moment w)

theorem rad_eq {P : Mat K} (h : P.IsHermitian) (u : ℝ) :
    rad P u = h.eigenvectorUnitary.val *
      diagonal (fun i => (rfun u (h.eigenvalues i) : ℂ)) * h.eigenvectorUnitary.valᴴ := by
  rw [rad, h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

theorem rad_cont {P : Mat K} (h : P.IsHermitian) : ContinuousOn (rad P) (Ioi 0) := by
  have hd : ContinuousOn (fun u => diagonal (fun i => (rfun u (h.eigenvalues i) : ℂ))) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp (rfun_contOn _))
  rw [show rad P = _ from funext (rad_eq h)]
  exact (continuousOn_const.mul hd).mul continuousOn_const

theorem wrap_cont {P : Mat K} (h : P.IsHermitian) (D : Mat K) :
    ContinuousOn (wrap P D) (Ioi 0) := ((rad_cont h).mul continuousOn_const).mul (rad_cont h)

theorem product_cont {Z : Op K} (h : 0 ≤ Z) (w : List Symbol) :
    ContinuousOn (fun u => product Z u w) (Ioi 0) := by
  induction w with
  | nil => simpa [product] using (continuousOn_const (s := Ioi (0:ℝ)) (c := (1 : Mat K)))
  | cons a w ih =>
    simp only [product, List.map_cons, List.prod_cons]
    exact (wrap_cont (marginal_nonneg h).posSemidef.isHermitian (piece Z a)).mul ih

end
end Uniform
end QuantumCDS
end


-- Quantum/FilterDefs.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable [DecidableEq K]

def filterOp (q : Polynomial ℝ) (P : Mat K) (u : ℝ) :=
  cfc (fun x => let z := x/(x+u); z * q.eval z * rfun u x) P

def scaled (q : Polynomial ℝ) (r : ℝ) (Z : Op K) (u : ℝ) :=
  r • (lift (filterOp q (marginal Z) u) * Z * lift (filterOp q (marginal Z) u))

end
end Uniform
end QuantumCDS
end


-- Quantum/Average.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

open Real

abbrev Good (f : ℝ → ℝ) := ContinuousOn f (Set.Ioi 0)

variable {T : ℝ} {f g : ℝ → ℝ}

theorem cutoff_order (hT : 0 ≤ T) : (T+1)⁻¹ ≤ T+1 := by
  have h : 1 ≤ T + 1 := by linarith
  exact (inv_le_one_of_one_le₀ h).trans h

theorem cutoff_positive (hT : 0 ≤ T) : Set.uIcc (T+1)⁻¹ (T+1) ⊆ Set.Ioi (0:ℝ) := by
  rw [Set.uIcc_of_le (cutoff_order hT)]
  exact fun _ h => lt_of_lt_of_le (by positivity) h.1

theorem cutoff_integrable (hT : 0 ≤ T) (hf : Good f) :
    IntervalIntegrable f volume (T+1)⁻¹ (T+1) :=
  (hf.mono (cutoff_positive hT)).intervalIntegrable

theorem avg_eq (hT : 0 ≤ T) (h : ∀ u, 0 < u → f u = g u) : avg f T = avg g T :=
  intervalIntegral.integral_congr (fun u hu => h u (cutoff_positive hT hu))

theorem avg_le (hT : 0 ≤ T) (hf : Good f) (hg : Good g)
    (h : ∀ u, 0 < u → f u ≤ g u) : avg f T ≤ avg g T :=
  intervalIntegral.integral_mono_on (cutoff_order hT) (cutoff_integrable hT hf)
    (cutoff_integrable hT hg) (fun u hu => h u (lt_of_lt_of_le (by positivity) hu.1))

theorem avg_add (hT : 0 ≤ T) (hf : Good f) (hg : Good g) :
    avg (fun u => f u + g u) T = avg f T + avg g T :=
  intervalIntegral.integral_add (cutoff_integrable hT hf) (cutoff_integrable hT hg)

theorem avg_sub (hT : 0 ≤ T) (hf : Good f) (hg : Good g) :
    avg (fun u => f u - g u) T = avg f T - avg g T :=
  intervalIntegral.integral_sub (cutoff_integrable hT hf) (cutoff_integrable hT hg)

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    avg (fun u => a * f u) T = a * avg f T := intervalIntegral.integral_const_mul _ _

omit [Fintype I] in
theorem avg_sum {f : I → ℝ → ℝ} (s : Finset I) (hT : 0 ≤ T) (hf : ∀ i, Good (f i)) :
    avg (fun u => ∑ i ∈ s, f i u) T = ∑ i ∈ s, avg (f i) T :=
  intervalIntegral.integral_finsetSum (fun i _ => cutoff_integrable hT (hf i))

theorem avg_bound (hT : 0 ≤ T) (hf : Good f) (hg : Good g)
    (h : ∀ u, 0 < u → |f u| ≤ g u) : |avg f T| ≤ avg g T := by
  have hn := avg_le (f := fun u => -1 * f u) hT (continuousOn_const.mul hf) hg
    (fun u hu => by simpa using (neg_le_abs _).trans (h u hu))
  rw [avg_mul, neg_one_mul] at hn
  exact abs_le.mpr ⟨neg_le.mp hn,avg_le hT hf hg (fun u hu => (le_abs_self _).trans (h u hu))⟩

theorem cutoff_up : Tendsto (fun T : ℝ => T+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id

theorem cutoff_down : Tendsto (fun T : ℝ => (T+1)⁻¹) atTop (𝓝 0) := cutoff_up.inv_tendsto_atTop

variable {a : ℝ}

theorem shift_log_good (ha : 0 ≤ a) : Good (fun u => log (a + u)) :=
  (continuousOn_const.add continuousOn_id).log fun _ h => (add_pos_of_nonneg_of_pos ha h).ne'

private theorem log_correction (ha : 0 ≤ a) :
    Tendsto (fun u => (a + u) * log (a + u) - (a + u) * log u) atTop (𝓝 a) := by
  have ht : Tendsto (fun u : ℝ => a + a*(a/u)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := a)).div_atTop (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hh := log_le_sub_one_of_pos (show 0 < u / (a+u) by positivity)
    rw [log_div hu.ne' (by positivity)] at hh
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ a+u by positivity)
    rw [mul_sub (a+u) (u/(a+u)), mul_div_cancel₀ _ (by positivity : a+u ≠ 0)] at he
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hh := log_le_sub_one_of_pos (show 0 < (a+u)/u by positivity)
    rw [log_div (by positivity) hu.ne', add_div, div_self hu.ne', add_sub_cancel_right] at hh
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ a+u by positivity)
    rw [add_mul a u (a/u), mul_div_cancel₀ _ hu.ne'] at he
    linarith

theorem avg_log_limit (ha : 0 ≤ a) :
    Tendsto (fun T => avg (fun u => log (a+u)) T -
      ((T+1)*log (T+1) - (T+1)) - a * (1+log (T+1))) atTop (𝓝 (-(a*log a))) := by
  have h := (log_correction ha).comp cutoff_up
  have hd : Tendsto (fun T : ℝ => a+(T+1)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add cutoff_down
  have hh := (h.sub (continuous_mul_log.continuousAt.tendsto.comp hd)).sub
    ((tendsto_const_nhds (x := a)).sub cutoff_down)
  simp only [Function.comp_def, sub_zero, show a - a*log a - a = -(a * log a) by ring] at hh
  refine hh.congr' (Eventually.of_forall fun T => ?_)
  simp only [avg]
  rw [intervalIntegral.integral_comp_add_left, integral_log]
  ring

theorem mass_good (ha : 0 ≤ a) : Good (fun u => (a / (a + u)) ^ 2) :=
  (continuousOn_const.div (continuousOn_const.add continuousOn_id)
    (fun _ h => (add_pos_of_nonneg_of_pos ha h).ne')).pow _

theorem avg_mass_limit (ha : 0 ≤ a) :
    Tendsto (avg (fun u => (a / (a + u)) ^ 2)) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with rfl|ha
  · convert (show Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds) using 1
    funext T
    simp [avg]
  have hup : Tendsto (fun T : ℝ => a+(T+1)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ cutoff_up
  have hdn : Tendsto (fun T : ℝ => a+(T+1)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add cutoff_down
  have h := ((tendsto_const_nhds (x := a^2)).div hdn ha.ne').sub
    ((tendsto_const_nhds (x := a^2)).div_atTop hup)
  rw [sub_zero, sq, mul_div_cancel_left₀ _ ha.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [avg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => -(a^2 / (a+u))) _ (cutoff_integrable hT (mass_good ha.le))]
  · simp only [Pi.div_apply]; ring
  intro u hu
  have hu' : 0 < u := cutoff_positive hT hu
  have hd := (hasDerivAt_const u (a^2)).div ((hasDerivAt_id' u).const_add a) (by positivity)
  convert hd.neg using 1 <;> try rfl
  field_simp
  ring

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

theorem diag_star (h : P.IsHermitian) (f : K → ℝ) : (diagOf h f)ᴴ = diagOf h f := by
  rw [diagOf, conjTranspose_mul, conjTranspose_mul, D_star, conjTranspose_conjTranspose, mul_assoc]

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

theorem diag_smul (h : P.IsHermitian) (r : ℝ) (f : K → ℝ) :
    r • diagOf h f = diagOf h (fun i => r * f i) := by
  have he : D (fun i => r * f i) = r • D f := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, Complex.real_smul]
  rw [diagOf, diagOf, he, Matrix.mul_smul, Matrix.smul_mul]

theorem diag_pow (h : P.IsHermitian) (f : K → ℝ) (n : ℕ) :
    diagOf h f ^ n = diagOf h (fun i => f i ^ n) := by
  induction n with
  | zero => simp [diag_one]
  | succ n ih => simp only [pow_succ, ih, diag_mul]

theorem diag_trace (h : P.IsHermitian) (f : K → ℝ) :
    (diagOf h f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  have hv : h.eigenvectorUnitary.valᴴ * h.eigenvectorUnitary.val = 1 :=
    h.eigenvectorUnitary.property.1
  rw [diagOf, trace_mul_comm, ← Matrix.mul_assoc, hv, one_mul, D, trace_diagonal,
    Complex.ofReal_sum]

theorem diag_det (h : P.IsHermitian) (f : K → ℝ) :
    (diagOf h f).det = ((∏ i, f i : ℝ) : ℂ) := by
  have hv : h.eigenvectorUnitary.val * h.eigenvectorUnitary.valᴴ = 1 :=
    h.eigenvectorUnitary.property.2
  rw [diagOf, det_mul, det_mul, mul_right_comm, ← det_mul, hv, det_one, one_mul, D, det_diagonal,
    Complex.ofReal_prod]

theorem diag_nn (h : P.IsHermitian) (f : K → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ diagOf h f :=
  ((Matrix.PosSemidef.diagonal (d := fun i => (f i : ℂ)) (fun i =>
    by exact ⟨hf i, rfl⟩)).mul_mul_conjTranspose_same _).nonneg

theorem trace_power (h : P.IsHermitian) (n : ℕ) :
    (P ^ n).trace.re = ∑ i, h.eigenvalues i ^ n := by
  conv_lhs => rw [← diag_self h, diag_pow, diag_trace, Complex.ofReal_re]

theorem trace_sum_eigs (h : P.IsHermitian) :
    P.trace.re = ∑ i, h.eigenvalues i := by
  conv_lhs => rw [← diag_self h, diag_trace, Complex.ofReal_re]

theorem rad_star (h : P.IsHermitian) (u : ℝ) : (rad P u)ᴴ = rad P u := by
  rw [rad_eq h]
  exact diag_star h (fun i => rfun u (h.eigenvalues i))

theorem diag_rad (h : P.IsHermitian) (u : ℝ) :
    rad P u = diagOf h (fun i => rfun u (h.eigenvalues i)) := rad_eq h _

theorem diag_shift (h : P.IsHermitian) (u : ℝ) :
    P + u • (1 : Mat K) = diagOf h (fun i => h.eigenvalues i + u) := by
  conv_lhs => rw [← diag_self h, ← diag_one h, diag_smul, diag_add]
  simp only [mul_one]

theorem rad_shift (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    rad P u * (P + u • (1 : Mat K)) * rad P u = 1 := by
  let e := h.posSemidef.isHermitian
  rw [diag_rad e, diag_shift e, diag_mul, diag_mul, ← diag_one e]
  congr 1
  funext i
  have hi : 0 ≤ e.eigenvalues i := h.posSemidef.eigenvalues_nonneg i
  rw [rfun, max_eq_left hi, mul_right_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_cancel₀ (by positivity)]

theorem diag_wrap (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    wrap P P u = diagOf h.posSemidef.isHermitian
      (fun i => h.posSemidef.isHermitian.eigenvalues i / (h.posSemidef.isHermitian.eigenvalues i + u)) := by
  let e := h.posSemidef.isHermitian
  rw [wrap, diag_rad e]
  conv_lhs => arg 1; arg 2; rw [← diag_self e]
  rw [diag_mul, diag_mul]
  congr 1
  funext i
  have hi : 0 ≤ e.eigenvalues i := h.posSemidef.eigenvalues_nonneg i
  rw [rfun, max_eq_left hi, mul_right_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity),
    mul_comm, div_eq_mul_inv]

def squareMass (P : Mat K) (u : ℝ) := ((wrap P P u)^2).trace.re

theorem squareMass_formula (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    squareMass P u = ∑ i, (h.posSemidef.isHermitian.eigenvalues i /
      (h.posSemidef.isHermitian.eigenvalues i + u))^2 := by
  rw [squareMass, diag_wrap h hu, diag_pow, diag_trace, Complex.ofReal_re]

theorem avg_squareMass (h : 0 ≤ P) :
    Tendsto (avg (squareMass P)) atTop (𝓝 P.trace.re) := by
  rw [trace_sum_eigs h.posSemidef.isHermitian]
  refine (tendsto_finsetSum univ (fun i _ =>
    avg_mass_limit (h.posSemidef.eigenvalues_nonneg i))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  exact (avg_sum univ hT (fun i => mass_good (h.posSemidef.eigenvalues_nonneg i))).symm.trans
    (avg_eq hT fun _ hu => (squareMass_formula h hu).symm)

end
end Uniform
end QuantumCDS
end


-- Quantum/ScaleDefs.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def kernel (q : Polynomial ℝ) (a u : ℝ) := (a/(a+u)) * q.eval (a/(a+u)) * rfun u a

def damp (q : Polynomial ℝ) (a u : ℝ) := (a/(a+u)) * kernel q a u

theorem ratio_good {a : ℝ} (ha : 0 ≤ a) : Good (fun u => a/(a+u)) :=
  continuousOn_const.div (continuousOn_const.add continuousOn_id)
    fun _ h => (add_pos_of_nonneg_of_pos ha h).ne'

theorem kernel_good {a : ℝ} (ha : 0 ≤ a) (q : Polynomial ℝ) : Good (kernel q a) :=
  ((ratio_good ha).mul (q.continuous.comp_continuousOn (ratio_good ha))).mul (rfun_contOn a)

theorem damp_good {a : ℝ} (ha : 0 ≤ a) (q : Polynomial ℝ) : Good (damp q a) :=
  (ratio_good ha).mul (kernel_good ha q)

variable {K : Type} [Fintype K] [DecidableEq K] {P : Mat K} {Z : Op K}

theorem diag_filter (hz : 0 ≤ P) (q : Polynomial ℝ) (u : ℝ) :
    filterOp q P u = diagOf hz.posSemidef.isHermitian
      (fun i => kernel q (hz.posSemidef.isHermitian.eigenvalues i) u) := by
  rw [filterOp, hz.posSemidef.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

theorem filter_cont (hz : 0 ≤ P) (q : Polynomial ℝ) :
    ContinuousOn (filterOp q P) (Ioi 0) := by
  let h := hz.posSemidef.isHermitian
  have hd : ContinuousOn (fun u => Loss.D (fun i => kernel q (h.eigenvalues i) u)) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp
      (kernel_good (hz.posSemidef.eigenvalues_nonneg i) q))
  rw [show filterOp q P = _ from funext (diag_filter hz q)]
  exact (continuousOn_const.mul hd).mul continuousOn_const

omit [Fintype K] [DecidableEq K] in
theorem lift_continuous : Continuous (lift (K := K)) := by
  apply continuous_matrix
  intro i j
  simp only [lift_apply]
  split <;> fun_prop

theorem scaled_cont (hz : 0 ≤ Z) (q : Polynomial ℝ) (r : ℝ) :
    ContinuousOn (scaled q r Z) (Set.Ioi 0) := by
  have h := lift_continuous.comp_continuousOn (filter_cont (marginal_nonneg hz) q)
  exact (continuousOn_const (c := r)).smul ((h.mul (continuousOn_const (c := Z))).mul h)

end
end Uniform
end QuantumCDS
end


-- Quantum/ScaleSchur.lean

section

namespace QuantumCDS.Uniform.Scale

noncomputable section

open Matrix Choi Filter Finset Loss

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mat I}

def weight (w : I → I → ℝ) (B : Mat I) : Mat I := fun i j => w j i * B i j

omit [DecidableEq I] in
theorem weight_score (A B : Mat I) (w : I → I → ℝ) :
    pair A (weight w B) = ∑ i, ∑ j, (A i j * B j i).re * w i j := by
  simp only [pair, weight, Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_comm]

private theorem weighted_square (d : I → ℝ) (R : Mat I) :
    (Rᴴ * D d * R).trace.re = ∑ i, ∑ j, d j * ‖R j i‖ ^ 2 := by
  unfold Matrix.trace
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [D, Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def, mul_right_comm,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re,mul_comm]

private theorem reference_square (d : I → ℝ) (B : Mat I) :
    pair (Bᴴ * B) (D d) = ∑ i, ∑ j, d i * ‖B j i‖ ^ 2 := by
  unfold pair Matrix.trace
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, D, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private theorem square_bound {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 2)
    (hb : ‖B‖ ≤ 2) {w : I → I → ℝ} {a : ℝ} (hw : ∀ i j, d j * w i j ^ 2 ≤ d i * a^2) :
    ((weight w B)ᴴ * D d * weight w B).trace.re ≤ 8*a^2 := by
  have hp : 0 ≤ D d := (PosSemidef.diagonal (d := fun i => (d i:ℂ)) fun i =>
    by exact ⟨hd i,rfl⟩).nonneg
  have hD : nuclear (D d) = 2 := by
    rw [nuclear_of_nonneg hp,D,trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re,hs]
  have hnorm : ‖Bᴴ*B‖ ≤ 4 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg B]
  have hpair := pair_nuclear (Bᴴ*B) (D d)
  rw [hD] at hpair
  calc
    _ ≤ pair (Bᴴ*B) (D d) * a^2 := by
      rw [weighted_square,reference_square,Finset.sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [weight,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      linarith [mul_le_mul_of_nonneg_right (hw i j) (sq_nonneg ‖B j i‖)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem young (ha : 0 ≤ A) (ht : A.trace.re = 1) (R : Mat I) (a : ℝ) :
    2*a*pair A R ≤ (Rᴴ * A * R).trace.re + a^2 := by
  have h := (ha.posSemidef.conjTranspose_mul_mul_same (R - a • (1 : Mat I))).trace_nonneg
  have h0 : 0 ≤ ((R - a • (1 : Mat I))ᴴ * A * (R - a • (1 : Mat I))).trace.re :=
    (Complex.le_def.mp h).1
  have he : (Rᴴ * A).trace.re = (A * R).trace.re := by
    have hh := trace_conjTranspose (A * R)
    rw [conjTranspose_mul,ha.posSemidef.isHermitian.eq] at hh
    rw [hh]
    rfl
  simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_sub,trace_smul,Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,ht,he] at h0
  unfold pair
  linarith

theorem score_bound {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 2)
    (ha : 0 ≤ A) (ht : A.trace.re = 1) (hA : A ≤ 2 * D d) (hb : ‖B‖ ≤ 2)
    {w : I → I → ℝ} {a : ℝ} (h : 0 < a) (hw : ∀ i j, d j * w i j ^ 2 ≤ d i * a^2) :
    pair A (weight w B) ≤ 9*a := by
  let R := weight w B
  have h0 := ((sub_nonneg.mpr hA).posSemidef.conjTranspose_mul_mul_same R).trace_nonneg
  rw [two_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, trace_sub,
    trace_add] at h0
  have h1 := (Complex.le_def.mp h0).1
  rw [Complex.zero_re,Complex.sub_re,Complex.add_re] at h1
  have h2 : (Rᴴ * D d * R).trace.re ≤ 8*a^2 := square_bound hd hs hb hw
  change pair A R ≤ _
  apply le_of_mul_le_mul_left _ h
  linarith [young ha ht R a, sq_nonneg a]

theorem symmetric_score_bound {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 2)
    (ha : 0 ≤ A) (ht : A.trace.re = 1) (hA : A ≤ 2 * D d) (hB : B.IsHermitian) (hb : ‖B‖ ≤ 2)
    {w : I → I → ℝ} {a : ℝ} (h : 0 < a) (hsym : ∀ i j, w i j = w j i)
    (hw : ∀ i j, d j ≤ d i → d j * w i j ^ 2 ≤ d i * a^2) :
    pair A (weight w B) ≤ 18*a := by
  let f (i j : I) := if d j ≤ d i then w i j else 0
  let g (i j : I) := if d j < d i then w i j else 0
  have hf (i j : I) : d j * f i j ^ 2 ≤ d i * a^2 := by
    unfold f
    split
    · exact hw _ _ (by assumption)
    · simpa using mul_nonneg (hd i) (sq_nonneg a)
  have hg (i j : I) : d j * g i j ^ 2 ≤ d i * a^2 := by
    unfold g
    split
    · exact hw _ _ (le_of_lt (by assumption))
    · simpa using mul_nonneg (hd i) (sq_nonneg a)
  have he : weight w B = weight f B + (weight g B)ᴴ := by
    ext i j
    rw [Matrix.add_apply,conjTranspose_apply, weight, weight, weight, star_mul, ← conjTranspose_apply,
      hB.eq, Complex.star_def, Complex.conj_ofReal, mul_comm (B i j)]
    by_cases hji : d i ≤ d j
    · simp [f,g,hji,not_lt.mpr hji]
    · simp [f,g,hji,lt_of_not_ge hji,hsym i j]
  have he' : pair A (weight g B)ᴴ = pair A (weight g B) := by
    have hh := trace_conjTranspose (weight g B * A)
    rw [conjTranspose_mul,ha.posSemidef.isHermitian.eq,trace_mul_comm (weight g B)] at hh
    rw [pair,pair,hh]
    rfl
  rw [he,pair_add',he']
  linarith [score_bound hd hs ha ht hA hb h hf, score_bound hd hs ha ht hA hb h hg]

end
end Scale
end Uniform
end QuantumCDS
end


-- Quantum/ScaleAverage.lean

section

namespace QuantumCDS.Uniform.Scale

noncomputable section

open Matrix Choi Filter Finset Loss

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

structure Profile (q : Polynomial ℝ) (α L : ℝ) : Prop where
  pos : 0 < α
  mass : 0 < L
  nn : ∀ a, 0 ≤ a → ∀ u, 0 < u → 0 ≤ kernel q a u
  upper : ∀ a, 0 ≤ a → ∀ᶠ T in atTop, avg (fun u => (kernel q a u)^2) T ≤ L
  lower : ∀ a b, 0 < a → α^2*a ≤ b → b ≤ a →
    ∀ᶠ T in atTop, (1-α)*L ≤ avg (fun u => damp q a u * damp q b u) T

variable {q : Polynomial ℝ} {a b α L : ℝ}

def err (q : Polynomial ℝ) (L T a b : ℝ) :=
  L - avg (fun u => damp q a u * damp q b u) T

theorem err_symm (T : ℝ) : err q L T a b = err q L T b a := by
  unfold err
  simp only [mul_comm (damp q a _)]

private theorem damp_range (h : Profile q α L) (ha : 0 ≤ a) {u : ℝ} (hu : 0 < u) :
    0 ≤ damp q a u ∧ damp q a u ≤ kernel q a u := by
  have hn := h.nn _ ha _ hu
  exact ⟨mul_nonneg (by positivity) hn, mul_le_of_le_one_left hn
    ((div_le_iff₀ (by positivity : 0 < a+u)).mpr (by linarith))⟩

theorem err_range (h : Profile q α L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ T in atTop, 0 ≤ err q L T a b ∧ err q L T a b ≤ L := by
  filter_upwards [eventually_ge_atTop (0:ℝ),h.upper a ha,h.upper b hb] with T ht h1 h2
  have hca : Good (fun u => (kernel q a u)^2) := (kernel_good ha q).pow 2
  have hcb : Good (fun u => (kernel q b u)^2) := (kernel_good hb q).pow 2
  have hcc : Good (fun u => 2 * (damp q a u * damp q b u)) :=
    continuousOn_const.mul ((damp_good ha q).mul (damp_good hb q))
  have hu := avg_le ht hcc (hca.add hcb) fun u hu => by
    obtain ⟨ha',ha''⟩ := damp_range h ha hu
    obtain ⟨hb',hb''⟩ := damp_range h hb hu
    rw [Pi.add_apply]
    nlinarith [mul_le_mul ha'' hb'' hb' (ha'.trans ha''), sq_nonneg (kernel q a u - kernel q b u)]
  change avg (fun u => 2 * (damp q a u * damp q b u)) T ≤
    avg (fun u => (kernel q a u)^2 + (kernel q b u)^2) T at hu
  rw [avg_mul, avg_add ht hca hcb] at hu
  refine ⟨sub_nonneg.mpr (by linarith), sub_le_self _ ?_⟩
  exact intervalIntegral.integral_nonneg (cutoff_order ht) fun u hu => by
    have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    exact mul_nonneg (damp_range h ha hu').1 (damp_range h hb hu').1

theorem err_weight (h : Profile q α L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ᶠ T in atTop, b * err q L T a b ^ 2 ≤ a * (α*L)^2 := by
  by_cases hab : α^2*a ≤ b ∧ 0 < a
  · filter_upwards [err_range h ha hb,h.lower a b hab.2 hab.1 hba] with T he hl
    have h' : err q L T a b ≤ α*L := by unfold err; linarith
    exact mul_le_mul hba (pow_le_pow_left₀ he.1 h' 2) (sq_nonneg _) ha
  have hba' : b ≤ α^2*a := by
    by_contra! h'
    exact hab ⟨h'.le,lt_of_le_of_ne ha (by intro h0; rw [← h0,mul_zero] at h'; linarith)⟩
  filter_upwards [err_range h ha hb] with T he
  exact (mul_le_mul hba' (pow_le_pow_left₀ he.1 he.2 2) (sq_nonneg _) (by positivity)).trans_eq
    (by ring)

variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℝ} {A B : Mat I}

def profileD (q : Polynomial ℝ) (d : I → ℝ) (u : ℝ) : Mat I := D (fun i => damp q (d i) u)

private theorem pair_profile (q : Polynomial ℝ) (d : I → ℝ) (A B : Mat I) (u : ℝ) :
    pair A (profileD q d u * B * profileD q d u) =
    ∑ i, ∑ j, (A i j * B j i).re * (damp q (d i) u * damp q (d j) u) := by
  rw [← weight_score]
  congr 1
  ext i j
  rw [profileD, D, Matrix.mul_diagonal, Matrix.diagonal_mul,weight,Complex.ofReal_mul]
  ring

private theorem score_error (q : Polynomial ℝ) (L : ℝ) (A B : Mat I) (hd : ∀ i, 0 ≤ d i)
    {T : ℝ} (hT : 0 ≤ T) :
    L * pair A B - avg (fun u => pair A (profileD q d u * B * profileD q d u)) T =
      pair A (weight (fun i j => err q L T (d i) (d j)) B) := by
  have he : pair A B = ∑ i, ∑ j, (A i j * B j i).re := by
    simp only [pair, Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  let g (i j : I) (u : ℝ) := (A i j * B j i).re * (damp q (d i) u * damp q (d j) u)
  have hc (i j : I) : Good (g i j) :=
    continuousOn_const.mul ((damp_good (hd i) q).mul (damp_good (hd j) q))
  have hg (i : I) : Good (fun u => ∑ j, g i j u) := continuousOn_finsetSum _ fun j _ => hc i j
  simp_rw [pair_profile]
  rw [he,weight_score,avg_sum univ hT hg, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum univ hT (hc i), Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold g err
  rw [avg_mul]
  ring

theorem lower_average (h : Profile q α L) (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 2)
    (ha : 0 ≤ A) (ht : A.trace.re = 1) (hA : A ≤ 2 * D d) (hB : B.IsHermitian) (hb : ‖B‖ ≤ 2) :
    ∀ᶠ T in atTop, L*pair A B - 18*(α*L) ≤
      avg (fun u => pair A (profileD q d u * B * profileD q d u)) T := by
  have hev : ∀ᶠ T in atTop, ∀ i j, d j ≤ d i →
      d j * err q L T (d i) (d j) ^ 2 ≤ d i * (α*L)^2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : d j ≤ d i
    · exact (err_weight h (hd i) (hd j) hij).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  filter_upwards [hev,eventually_ge_atTop (0:ℝ)] with T hh hT
  rw [sub_le_comm, score_error q L A B hd hT]
  exact symmetric_score_bound hd hs ha ht hA hB hb (mul_pos h.pos h.mass)
    (fun _ _ => err_symm T) hh

end
end Scale
end Uniform
end QuantumCDS
end


-- Quantum/ChoiDirect.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

open scoped MatrixOrder ComplexOrder

variable {K I : Type} [Fintype K] [Fintype I]

def cut (P : Matrix K K ℂ) (Z : Op K) : Op K := lift P * Z * lift P

theorem cut_nonneg {P : Matrix K K ℂ} {Z : Op K} (hh : P.IsHermitian) (hz : 0 ≤ Z) :
    0 ≤ cut P Z := by
  have h := hz.posSemidef.mul_mul_conjTranspose_same (lift P)
  rw [← lift_star, hh.eq] at h
  exact h.nonneg

theorem eval_cut (P : Matrix K K ℂ) (Z W : Op K) :
    eval (cut P Z) W = eval Z (cut P W) := by
  unfold eval cut
  rw [mul_assoc (lift P * Z), mul_assoc, trace_mul_comm (lift P)]
  simp only [mul_assoc]

end
end Choi
end QuantumCDS
end


-- Quantum/LogDet.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable [DecidableEq K] {P B' : Mat K}

def logDet (M : Mat K) : ℝ := Real.log ‖M.det‖

def shifted (P : Mat K) (u : ℝ) : ℝ := logDet (P + u • (1 : Mat K))

theorem logDet_diag (h : P.IsHermitian) (f : K → ℝ) (hf : ∀ i, 0 < f i) :
    logDet (diagOf h f) = ∑ i, Real.log (f i) := by
  rw [logDet, diag_det, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (prod_pos (fun i _ => hf i)), Real.log_prod (fun i _ => (hf i).ne')]

theorem shifted_formula (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    shifted P u = ∑ i, Real.log (h.posSemidef.isHermitian.eigenvalues i + u) := by
  rw [shifted, diag_shift h.posSemidef.isHermitian, logDet_diag]
  exact fun i => add_pos_of_nonneg_of_pos (h.posSemidef.eigenvalues_nonneg i) hu

theorem shifted_good (h : 0 ≤ P) : Good (shifted P) := by
  exact (continuousOn_finsetSum univ fun i _ =>
    shift_log_good (h.posSemidef.eigenvalues_nonneg i)).congr (fun _ hu => shifted_formula h hu)

theorem shifted_limit (h : 0 ≤ P) : Tendsto (fun T => avg (shifted P) T -
    Fintype.card K * ((T+1)*Real.log (T+1) - (T+1)) - P.trace.re * (1+Real.log (T+1)))
    atTop (𝓝 (Real.log 2 * entropy P)) := by
  have he : Real.log 2 * entropy P =
      ∑ i, -(h.posSemidef.isHermitian.eigenvalues i *
        Real.log (h.posSemidef.isHermitian.eigenvalues i)) := by
    rw [entropy, dif_pos h.posSemidef.isHermitian, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [Real.logb]
    field_simp
  rw [he,trace_sum_eigs h.posSemidef.isHermitian]
  refine (tendsto_finsetSum univ (fun i _ =>
    avg_log_limit (h.posSemidef.eigenvalues_nonneg i))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hl := avg_eq hT (fun _ hu => shifted_formula h hu)
  rw [avg_sum univ hT (fun i => shift_log_good (h.posSemidef.eigenvalues_nonneg i))] at hl
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, hl]
  ring

theorem entropy_limit (h : 0 ≤ P) (hb : 0 ≤ B') (ht : P.trace = B'.trace) :
    Tendsto (avg (fun u => shifted P u - shifted B' u)) atTop
      (𝓝 (Real.log 2 * (deficit B' - deficit P))) := by
  rw [deficit, deficit, show Real.logb 2 (Fintype.card K) - entropy B' -
    (Real.logb 2 (Fintype.card K) - entropy P) = entropy P - entropy B' by ring, mul_sub]
  refine ((shifted_limit h).sub (shifted_limit hb)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [avg_sub hT (shifted_good h) (shifted_good hb), ht]
  ring

theorem det_ne_of_shift (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) : (P + u • (1 : Mat K)).det ≠ 0 := by
  rw [diag_shift h.posSemidef.isHermitian, diag_det]
  exact_mod_cast (prod_pos (s := univ) (fun i _ =>
    add_pos_of_nonneg_of_pos (h.posSemidef.eigenvalues_nonneg i) hu)).ne'

theorem logDet_ratio (h : 0 ≤ P) (hb : 0 ≤ B') {u : ℝ} (hu : 0 < u)
    (R : Mat K) (hr : R * (P + u • (1 : Mat K)) * R = 1) :
    shifted P u - shifted B' u = -logDet (R * (B' + u • (1 : Mat K)) * R) := by
  have he : R.det * (P + u • (1 : Mat K)).det * R.det = 1 := by
    rw [← det_mul, ← det_mul, hr, det_one]
  have hr' : R.det ≠ 0 := by
    intro hz
    simp [hz] at he
  have hP := det_ne_of_shift h hu
  have hB := det_ne_of_shift hb hu
  have he' := congrArg (fun z : ℂ => Real.log ‖z‖) he
  simp only [shifted, logDet, det_mul, norm_mul, norm_one, Real.log_one, Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hP)) (norm_ne_zero_iff.mpr hr'),
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hB))
      (norm_ne_zero_iff.mpr hr'), Real.log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hP),
    Real.log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hB)] at he' ⊢
  linarith

end
end Uniform
end QuantumCDS
end


-- Quantum/LogSeries.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

def coeff (t : ℝ) (i : ℕ) := t^(i+1) / ((i:ℝ)+1)

variable {a t : ℝ}

theorem scalar_expansion (n : ℕ) (ha : |a| ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/2) :
    |(∑ k ∈ range (n+1), coeff t k * a^(k+1)) + Real.log (1 - t*a)| ≤
      2 * t^(n+2) * a^2 := by
  have hh : |t*a| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le ha).trans ht'
  have he (k : ℕ) : coeff t k * a^(k+1) = (t*a)^(k+1) / ((k:ℝ)+1) := by
    rw [coeff, mul_pow, div_mul_eq_mul_div]
  simp only [he]
  refine (Real.abs_log_sub_add_sum_range_le (show |t*a| < 1 by linarith) (n+1)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-|t*a|)]
  rw [show n+1+1 = n+2 from rfl, abs_mul, abs_of_pos ht, mul_pow]
  have hb : |a|^(n+2) ≤ a^2 := by
    rw [pow_add, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
  have he' : (1:ℝ)/2 ≤ 1 - t*|a| := by rw [abs_mul, abs_of_pos ht] at hh; linarith
  calc
    _ ≤ t^(n+2) * a^2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * t^(n+2) * a^2 * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)

variable [DecidableEq K] {N : Mat K}

theorem eigen_abs (hn : N.IsHermitian) (h1 : -1 ≤ N) (h2 : N ≤ 1) (i : K) :
    |hn.eigenvalues i| ≤ 1 := by
  let V := hn.eigenvectorUnitary.val
  have hv : Vᴴ * V = 1 := hn.eigenvectorUnitary.property.1
  have he : Vᴴ * N * V = Loss.D hn.eigenvalues := by
    have hh := hn.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at hh
    exact hh
  have hu := (Complex.le_def.mp (((sub_nonneg.mpr h2).posSemidef.conjTranspose_mul_mul_same V).diag_nonneg (i := i))).1
  have hl := (Complex.le_def.mp (((sub_nonneg.mpr h1).posSemidef.conjTranspose_mul_mul_same V).diag_nonneg (i := i))).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, mul_one, hv, he,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq, Loss.D, diagonal_apply_eq,
    Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.zero_re, Complex.ofReal_re] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem trace_expansion (n : ℕ) (hn : N.IsHermitian) (h1 : -1 ≤ N) (h2 : N ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    |(∑ k ∈ range (n+1), coeff t k * (N^(k+1)).trace.re) + logDet (1 - t • N)| ≤
      2 * t^(n+2) * (N^2).trace.re := by
  have hx : 1 - t • N = diagOf hn (fun i => 1 - t * hn.eigenvalues i) := by
    conv_lhs => rw [sub_eq_add_neg, ← neg_smul, ← diag_self hn, ← diag_one hn, diag_smul, diag_add]
    simp [sub_eq_add_neg]
  have he (i : K) : 0 < 1 - t * hn.eigenvalues i := by
    have hh := mul_le_of_le_one_right ht.le ((le_abs_self _).trans (eigen_abs hn h1 h2 i))
    linarith
  simp only [hx, logDet_diag hn _ he, trace_power hn, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => scalar_expansion n (eigen_abs hn h1 h2 i) ht ht')

end
end Uniform
end QuantumCDS
end


-- Quantum/Relative.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

def Relative (P M : Mat K) : Prop := 0 ≤ P + M ∧ 0 ≤ P - M

variable {P M : Mat K}

omit [Fintype K] in
theorem Relative.le {P M : Mat K} (h : Relative P M) : M ≤ P := sub_nonneg.mp h.2

omit [Fintype K] in
theorem Relative.ge {P M : Mat K} (h : Relative P M) : -P ≤ M := neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact h.1)

omit [Fintype K] in
theorem Relative.herm (h : Relative P M) (hp : 0 ≤ P) : M.IsHermitian := by
  simpa only [add_sub_cancel_left] using h.1.posSemidef.isHermitian.sub hp.posSemidef.isHermitian

omit [Fintype K] in
theorem Relative.shrink (h : Relative P M) (hp : 0 ≤ P) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ P - t • M := by
  have he : P - t • M = (1-t) • P + t • (P - M) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  exact add_nonneg (hp.posSemidef.smul (sub_nonneg.mpr ht')).nonneg (h.2.posSemidef.smul ht).nonneg

variable [DecidableEq K]

theorem Relative.trace_bound (h : Relative P M) :
    (M^2).trace.re ≤ (P^2).trace.re := by
  have he := Choi.trace_nonneg h.1 h.2
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, trace_add, trace_sub, trace_sub,
    trace_mul_comm M P, Complex.add_re, Complex.sub_re, Complex.sub_re] at he
  rw [sq,sq]
  linarith

theorem Relative.wrap (h : Relative P M) (hp : 0 ≤ P) (u : ℝ) :
    Relative (Uniform.wrap P P u) (Uniform.wrap P M u) := by
  unfold Relative Uniform.wrap
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hx := (h.1.posSemidef.mul_mul_conjTranspose_same (rad P u)).nonneg
  have hy := (h.2.posSemidef.mul_mul_conjTranspose_same (rad P u)).nonneg
  rw [rad_star hp.posSemidef.isHermitian] at hx hy
  exact ⟨hx,hy⟩

theorem wrap_range (hp : 0 ≤ P) {u : ℝ} (hu : 0 < u) : wrap P P u ∈ Set.Icc (0:Mat K) 1 := by
  have hx := (hp.posSemidef.mul_mul_conjTranspose_same (rad P u)).nonneg
  have hy := (((zero_le_one : (0:Mat K) ≤ 1).posSemidef.smul hu.le).mul_mul_conjTranspose_same (rad P u)).nonneg
  rw [rad_star hp.posSemidef.isHermitian] at hx hy
  refine ⟨hx,?_⟩
  rw [← rad_shift hp hu, Matrix.mul_add, Matrix.add_mul]
  exact le_add_of_nonneg_right hy

omit [DecidableEq K] in
theorem trace_good {F : ℝ → Mat K} (h : ContinuousOn F (Set.Ioi 0)) :
    Good (fun u => (F u).trace.re) :=
  Complex.continuous_re.comp_continuousOn (continuous_id.matrix_trace.comp_continuousOn h)

theorem squareMass_good (hp : 0 ≤ P) : Good (squareMass P) :=
  trace_good ((wrap_cont hp.posSemidef.isHermitian P).pow 2)

def trMoment (P M : Mat K) (n : ℕ) (u : ℝ) := ((wrap P M u)^n).trace.re

theorem trMoment_good (hp : 0 ≤ P) (M : Mat K) (n : ℕ) : Good (trMoment P M n) :=
  trace_good ((wrap_cont hp.posSemidef.isHermitian M).pow n)

theorem local_expansion (hp : 0 ≤ P) (h : Relative P M) {t u : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/2) (hu : 0 < u) (n : ℕ) :
    |(∑ k ∈ range (n+1), coeff t k * trMoment P M (k+1) u) -
      (shifted P u - shifted (P - t • M) u)| ≤
        2 * t^(n+2) * squareMass P u := by
  have hs := rad_shift hp hu
  have hn := h.wrap hp u
  have hw := wrap_range hp hu
  have hb := h.shrink hp ht.le (by linarith : t ≤ 1)
  have he : rad P u * (P - t • M + u • (1 : Mat K)) * rad P u = 1 - t • wrap P M u := by
    rw [sub_add_eq_add_sub, Matrix.mul_sub, Matrix.sub_mul, hs, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [logDet_ratio hp hb hu _ hs, he, sub_neg_eq_add]
  exact (trace_expansion n (hn.herm hw.1) ((neg_le_neg hw.2).trans hn.ge)
    (hn.le.trans hw.2) ht ht').trans
    (mul_le_mul_of_nonneg_left hn.trace_bound (by positivity))

theorem global_expansion (hp : 0 ≤ P) (h : Relative P M)
    {t T : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hT : 0 ≤ T) (n : ℕ) :
    |(∑ k ∈ range (n+1), coeff t k * avg (trMoment P M (k+1)) T) -
      avg (fun u => shifted P u - shifted (P - t • M) u) T| ≤
        2 * t^(n+2) * avg (squareMass P) T := by
  have h1 (k : ℕ) : Good (fun u => coeff t k * trMoment P M (k+1) u) :=
    continuousOn_const.mul (trMoment_good hp M _)
  have h2 := continuousOn_finsetSum (range (n+1)) (fun k _ => h1 k)
  have h3 : Good (fun u => shifted P u - shifted (P - t • M) u) := (shifted_good hp).sub (shifted_good (h.shrink hp ht.le (by linarith : t ≤ 1)))
  have hh := avg_bound hT (h2.sub h3)
    (continuousOn_const.mul (squareMass_good hp)) (fun _ hu => local_expansion hp h ht ht' hu n)
  change |avg (fun u => (∑ k ∈ range (n+1), coeff t k * trMoment P M (k+1) u) -
    (shifted P u - shifted (P - t • M) u)) T| ≤ avg (fun u => 2 * t^(n+2) * squareMass P u) T at hh
  rw [avg_sub hT h2 h3, avg_sum _ hT h1] at hh
  simpa only [avg_mul] using hh

end
end Uniform
end QuantumCDS
end


-- Quantum/ScaleLower.lean

section

namespace QuantumCDS.Uniform.Scale

noncomputable section

open Matrix Choi Filter Finset Loss

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {Z W : Op K} {P : Mat K}

def witness (Z W : Op K) (u : ℝ) : Op K := cut (wrap (marginal Z) (marginal Z) u) W

def basis (h : P.IsHermitian) : Op K := lift h.eigenvectorUnitary.val

def eig (h : P.IsHermitian) (i : Q × K) := h.eigenvalues i.2

theorem basis_unit (h : P.IsHermitian) : (basis h)ᴴ * basis h = 1 := by
  rw [basis, ← lift_star, ← lift_mul, show h.eigenvectorUnitary.valᴴ *
    h.eigenvectorUnitary.val = 1 from h.eigenvectorUnitary.property.1, lift_one]

theorem unit_basis (h : P.IsHermitian) : basis h * (basis h)ᴴ = 1 := by
  rw [basis, ← lift_star, ← lift_mul, show h.eigenvectorUnitary.val *
    h.eigenvectorUnitary.valᴴ = 1 from h.eigenvectorUnitary.property.2, lift_one]

theorem lift_diag (h : P.IsHermitian) (f : K → ℝ) :
    lift (diagOf h f) = basis h * D (fun i => f i.2) * (basis h)ᴴ := by
  have he : lift (D f) = D (fun i : Q × K => f i.2) := by
    ext i j
    rw [lift_apply, D, D, diagonal_apply, diagonal_apply]
    simp only [Prod.ext_iff]
    split_ifs <;> grind
  rw [diagOf, lift_mul, lift_mul, he, lift_star,basis]

theorem lift_eig (h : P.IsHermitian) :
    lift P = basis h * D (eig h) * (basis h)ᴴ := by
  exact (congrArg lift (diag_self h).symm).trans (lift_diag h _)

theorem rotate_bound (hz : 0 ≤ Z) (h : (marginal Z).IsHermitian) :
    (basis h)ᴴ * Z * basis h ≤ 2 * D (eig h) := by
  have h0 := ((sub_nonneg.mpr (pinch hz)).posSemidef.conjTranspose_mul_mul_same (basis h)).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul,two_mul,Matrix.mul_add, Matrix.add_mul,
    lift_eig h] at h0
  have he : (basis h)ᴴ * (basis h * D (eig h) * (basis h)ᴴ) * basis h = D (eig h) := by
    rw [← mul_assoc, ← mul_assoc, basis_unit h, one_mul, mul_assoc, basis_unit h,mul_one]
  rw [he, ← two_mul, sub_nonneg] at h0
  exact h0

theorem rotate_box (hw : Box W) (h : P.IsHermitian) : Box ((basis h)ᴴ * W * basis h) := by
  have h0 := ((sub_nonneg.mpr hw.2).posSemidef.conjTranspose_mul_mul_same (basis h)).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul,mul_two, Matrix.add_mul,basis_unit h,one_add_one_eq_two,
    sub_nonneg] at h0
  exact ⟨(hw.1.posSemidef.conjTranspose_mul_mul_same _).nonneg,h0⟩

theorem trace_rotate (Z : Op K) (h : P.IsHermitian) :
    ((basis h)ᴴ * Z * basis h).trace = Z.trace := by
  rw [trace_mul_cycle,unit_basis,one_mul]

theorem pair_rotate (Z W : Op K) (h : P.IsHermitian) :
    pair ((basis h)ᴴ * Z * basis h) ((basis h)ᴴ * W * basis h) = pair Z W := by
  rw [pair, ← mul_assoc, ← mul_assoc, mul_assoc _ (basis h) (basis h)ᴴ,
    unit_basis,mul_one,mul_assoc (basis h)ᴴ, trace_rotate]
  rfl

theorem eval_scaled (hz : 0 ≤ Z) (W : Op K) (q : Polynomial ℝ) (r : ℝ)
    {u : ℝ} (hu : 0 < u) :
    let h := (marginal_nonneg hz).posSemidef.isHermitian
    eval (scaled q r Z u) (witness Z W u) =
      (r/2) * pair ((basis h)ᴴ * Z * basis h)
        (profileD q (eig h) u * ((basis h)ᴴ * W * basis h) * profileD q (eig h) u) := by
  let P := marginal Z
  let hp := marginal_nonneg hz
  let h := hp.posSemidef.isHermitian
  let M := wrap P P u
  let F := filterOp q P u
  let G := diagOf h (fun i => damp q (h.eigenvalues i) u)
  have he : M * F = G := by
    unfold M F P
    rw [diag_wrap hp hu, diag_filter hp, diag_mul]
    rfl
  have he' : F * M = G := by
    unfold M F P
    rw [diag_wrap hp hu, diag_filter hp, diag_mul]
    congr 1
    funext i
    rw [mul_comm]
    rfl
  have hcut : cut F (cut M W) = cut G W := by
    unfold cut
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (lift M) (lift F), ← lift_mul, ← lift_mul,he,he']
  have hscore : eval (scaled q r Z u) (witness Z W u) = r * eval Z (cut G W) := by
    change eval (r • cut F Z) (cut M W) = _
    rw [show eval (r • cut F Z) (cut M W) = r * eval (cut F Z) (cut M W) by
      change pair (r • cut F Z) (cut M W)/2 = r*(pair (cut F Z) (cut M W)/2)
      rw [pair_smul]; ring, eval_cut, hcut]
  let V := basis h
  let E := profileD q (eig h) u
  have hg : lift G = V * E * Vᴴ := lift_diag h _
  have hev : pair Z (cut G W) = pair (Vᴴ * Z * V) (E * (Vᴴ * W * V) * E) := by
    rw [pair,cut,hg,pair]
    simp only [← mul_assoc]
    rw [trace_mul_comm _ Vᴴ]
    simp only [mul_assoc]
  change eval (scaled q r Z u) (witness Z W u) = r/2 * pair (Vᴴ * Z * V) (E * (Vᴴ * W * V) * E)
  rw [hscore, ← hev]
  change r*(pair Z (cut G W)/2) = _
  ring

theorem lower (hz : 0 ≤ Z) (ht : Z.trace = 1) (hw : Feasible W)
    {q : Polynomial ℝ} {α L r : ℝ} (hq : Profile q α L) (hr : 0 < r) :
    ∀ᶠ T in atTop, r*L*eval Z W - 9*α*(r*L) ≤
      avg (fun u => eval (scaled q r Z u) (witness Z W u)) T := by
  let hp := marginal_nonneg hz
  let h := hp.posSemidef.isHermitian
  let V := basis h
  let A := Vᴴ * Z * V
  let B := Vᴴ * W * V
  have hd (i : Q × K) : 0 ≤ eig h i := hp.posSemidef.eigenvalues_nonneg _
  have hs : (∑ i, eig h i) = 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    change (∑ i, h.eigenvalues i) + (∑ i, h.eigenvalues i) = _
    rw [← trace_sum_eigs h, trace_marginal, ht]
    norm_num
  have ha : 0 ≤ A := (hz.posSemidef.conjTranspose_mul_mul_same _).nonneg
  have ht' : A.trace.re = 1 := by unfold A V; rw [trace_rotate,ht,Complex.one_re]
  have hb : Box B := rotate_box ⟨hw.1,hw.le_two⟩ h
  have hlow := lower_average hq hd hs ha ht' (rotate_bound hz h)
    hb.1.posSemidef.isHermitian hb.norm_le
  filter_upwards [hlow,eventually_ge_atTop (0:ℝ)] with T hh hT
  rw [avg_eq hT (fun u hu => eval_scaled hz W q r hu), avg_mul]
  have he : pair A B = 2 * eval Z W := by
    unfold A B V
    rw [pair_rotate,pair,eval]
    ring
  rw [he] at hh
  linarith [mul_le_mul_of_nonneg_left hh hr.le]

end
end Scale
end Uniform
end QuantumCDS
end


-- Quantum/ScaleWitness.lean

section

namespace QuantumCDS.Uniform.Scale

noncomputable section

open Matrix Choi Filter Finset Loss

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {Z W : Op K} {P : Mat K}

theorem wrap_sq_le (hp : 0 ≤ P) {u : ℝ} (hu : 0 < u) : (wrap P P u)^2 ≤ 1 := by
  let h := hp.posSemidef.isHermitian
  let d (i : K) := (h.eigenvalues i / (h.eigenvalues i+u))^2
  have he (i : K) : d i ≤ 1 := by
    have hi : 0 ≤ h.eigenvalues i := hp.posSemidef.eigenvalues_nonneg _
    apply pow_le_one₀ (by positivity)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hn := diag_nn h (fun i => 1-d i) (fun i => sub_nonneg.mpr (he i))
  rw [diag_wrap hp hu,diag_pow]
  change diagOf h d ≤ 1
  apply le_trans (le_add_of_nonneg_right hn)
  rw [diag_add]
  simpa only [add_sub_cancel] using (diag_one h).le

theorem witness_estimate (hz : 0 ≤ Z) (hw : Feasible W) {u : ℝ} (hu : 0 < u) :
    Feasible (witness Z W u) ∧ ((witness Z W u)ᴴ * witness Z W u).trace.re ≤
      2 * squareMass (marginal Z) u := by
  let R := wrap (marginal Z) (marginal Z) u
  let U := witness Z W u
  have hR : R.IsHermitian := (wrap_range (marginal_nonneg hz) hu).1.posSemidef.isHermitian
  have hm : marginal U ≤ R^2 := by
    have h := (sub_nonneg.mpr hw.2).posSemidef.mul_mul_conjTranspose_same R
    rw [hR.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
    change marginal (lift R * W * lift R) ≤ _
    rw [marginal_mul_lift,marginal_lift_mul,pow_two]
    exact h
  have hf : Feasible U := ⟨cut_nonneg hR hw.1, hm.trans (wrap_sq_le (marginal_nonneg hz) hu)⟩
  have ht := (Complex.le_def.mp (sub_nonneg.mpr hm).posSemidef.trace_nonneg).1
  rw [Complex.zero_re, trace_sub, trace_marginal, Complex.sub_re,sub_nonneg] at ht
  refine ⟨hf, ?_⟩
  rw [hf.1.posSemidef.isHermitian.eq]
  exact (pair_trace_bound hf.1 hf.le_two).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem witness_cont (hz : 0 ≤ Z) (W : Op K) : ContinuousOn (witness Z W) (Set.Ioi 0) := by
  have h := lift_continuous.comp_continuousOn
    (wrap_cont (marginal_nonneg hz).posSemidef.isHermitian (marginal Z))
  exact (h.mul (continuousOn_const (c := W))).mul h

theorem eval_scaled_good (hz : 0 ≤ Z) (W : Op K) (q : Polynomial ℝ) (r : ℝ) :
    Good (fun u => eval (scaled q r Z u) (witness Z W u)) :=
  (trace_good ((scaled_cont hz q r).mul (witness_cont hz W))).div_const _

omit [Fintype K] [DecidableEq K] in
theorem block_cont (s t : Q) : Continuous (fun X : Op K => block X s t) := by
  apply continuous_matrix
  intro i j
  simp only [block,submatrix_apply]
  fun_prop

theorem word_cont (w : List Letter) : Continuous (fun X : Op K => word X w) := by
  induction w with
  | nil => simpa [word] using (continuous_const (X := Op K) (y := (1 : Mat K)))
  | cons a w ih =>
    simp only [word,List.map_cons,List.prod_cons]
    exact (block_cont _ _).mul ih

theorem poly_good (hz : 0 ≤ Z) (q : Polynomial ℝ) (r : ℝ) (p : TracePolynomial) :
    Good (fun u => p.apply (scaled q r Z u)) :=
  continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul (trace_good ((word_cont (p.words i)).comp_continuousOn
      (scaled_cont hz q r)))

end
end Scale
end Uniform
end QuantumCDS
end


-- Quantum/ScaleCone.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

lemma avg_in_cone {ι : Type} [Fintype ι] {C : Set (ι → ℝ)}
    (hc : Convex ℝ C) (hs : ∀ a : ℝ, 0 ≤ a → ∀ p ∈ C, a • p ∈ C)
    (f : ℝ → ι → ℝ) (hf : ∀ i, Good (fun u => f u i))
    (hm : ∀ u, 0 < u → f u ∈ C) {T : ℝ} (hT : 0 < T) :
    (fun i => avg (fun u => f u i) T) ∈ closure C := by
  let S := Set.Ioc (T+1)⁻¹ (T+1)
  have he : (T+1)⁻¹ < T+1 := lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith)) (by linarith)
  have hs₀ : volume S ≠ 0 := by
    rw [show S = Set.Ioc (T+1)⁻¹ (T+1) from rfl,Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr he)).ne'
  have hs₁ : volume S ≠ ⊤ := by unfold S; rw [Real.volume_Ioc]; finiteness
  have ha : ∀ᵐ u ∂volume.restrict S, f u ∈ C :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun u hu => hm u (lt_trans (by positivity) hu.1))
  have hi (i) : IntegrableOn (fun u => f u i) S volume :=
    (cutoff_integrable hT.le (hf i)).1
  have hI : IntegrableOn f S volume := integrable_pi_iff.mpr hi
  have h := hc.set_average_mem_closure hs₀ hs₁ ha hI
  rw [setAverage_eq] at h
  have hp : 0 < volume.real S := ENNReal.toReal_pos hs₀ hs₁
  have hm' : MapsTo (fun p => volume.real S • p) C C := fun _ h => hs _ hp.le _ h
  have h' := hm'.closure (by fun_prop) h
  dsimp only at h'
  rw [smul_inv_smul₀ hp.ne'] at h'
  convert h' using 1
  funext i
  rw [avg,intervalIntegral.integral_of_le he.le,eval_integral (μ := volume.restrict S)
    (f := f) hi]

variable {K : Type} [Fintype K] [DecidableEq K] {Z : Op K}

lemma opt_continuous : Continuous (opt (K := K)) := by
  rw [continuous_iff_continuousAt]
  intro X
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let E (Y : Op K) := (Fintype.card (Q × K) : ℝ) * ∑ i, ∑ j, ‖(Y-X) i j‖ ^ 2
  have h : Continuous E := by unfold E; simp only [Matrix.sub_apply]; fun_prop
  have ht : E X < ε^2 := by simp [E,sq_pos_of_pos hε]
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds ht)] with Y hY
  rw [Real.dist_eq]
  have hle : nuclear (Y-X)^2 < ε^2 := (nuclear_sq_le (Y-X)).trans_lt hY
  exact (opt_lipschitz Y X).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hle)

theorem scaled_opt_good (hz : 0 ≤ Z) (q : Polynomial ℝ) (r : ℝ) :
    Good fun u => opt (scaled q r Z u) :=
  opt_continuous.comp_continuousOn (scaled_cont hz q r)

end
end Uniform
end QuantumCDS
end


-- Quantum/ScaleUpper.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {Z : Op K} {P : Mat K}

namespace Upper

def cone (Z : Op K) (h : P.IsHermitian) (r : ℝ) : Set (Option K → ℝ) :=
  {p | ∃ W : Op K, 0 ≤ W ∧ marginal W ≤ diagOf h (fun i => p (some i)) ∧ p none = r * eval Z W}

omit [Fintype K] [DecidableEq K] in
lemma marg_smul (a : ℝ) (W : Op K) : marginal (a • W) = a • marginal W := by
  ext i j
  simp [marginal_apply,smul_add]

omit [DecidableEq K] in
lemma pay_smul (a : ℝ) (Z W : Op K) : eval Z (a • W) = a * eval Z W := by
  rw [eval,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,eval]
  ring

variable {h : P.IsHermitian} {r : ℝ} {p q : Option K → ℝ}

lemma cone_scale (a : ℝ) (ha : 0 ≤ a) (p : Option K → ℝ) (hp : p ∈ cone Z h r) :
    a • p ∈ cone Z h r := by
  obtain ⟨W,hw,hm,he⟩ := hp
  refine ⟨a • W,smul_nonneg ha hw,?_,?_⟩
  · rw [marg_smul]
    exact (smul_le_smul_of_nonneg_left hm ha).trans_eq (diag_smul _ _ _)
  · rw [Pi.smul_apply,smul_eq_mul,he,pay_smul]
    ring

lemma cone_add (hp : p ∈ cone Z h r) (hq : q ∈ cone Z h r) :
    p + q ∈ cone Z h r := by
  obtain ⟨W,hw,hm,he⟩ := hp
  obtain ⟨V,hv,hn,hf⟩ := hq
  refine ⟨W+V,add_nonneg hw hv,?_,?_⟩
  · rw [marginal_add]
    exact (add_le_add hm hn).trans_eq (diag_add _ _ _)
  · rw [Pi.add_apply,he,hf,eval,eval,eval,mul_add,trace_add,Complex.add_re]
    ring

lemma convex (Z : Op K) (h : P.IsHermitian) (r : ℝ) : Convex ℝ (cone Z h r) :=
  fun p hp q hq a b ha hb _ => cone_add (cone_scale a ha p hp) (cone_scale b hb q hq)

lemma bound {L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hp : p ∈ cone Z h r) (hb : ∀ i, p (some i) ≤ L) : p none ≤ r*L*opt Z := by
  obtain ⟨W,hw,hm,he⟩ := hp
  have hd : diagOf h (fun i => p (some i)) ≤ L • (1 : Mat K) := by
    have H := diag_nn h (fun i => L - p (some i)) (fun i => sub_nonneg.mpr (hb i))
    have hg : diagOf h (fun i => L - p (some i)) + diagOf h (fun i => p (some i)) =
        L • (1 : Mat K) := by
      conv_rhs => rw [← diag_one h, diag_smul]
      rw [diag_add]
      simp
    rw [← hg]
    exact le_add_of_nonneg_left H
  have hw' : Feasible (L⁻¹ • W) := by
    refine ⟨smul_nonneg (by positivity) hw,?_⟩
    rw [marg_smul]
    exact (smul_le_smul_of_nonneg_left (hm.trans hd) (inv_nonneg.mpr hL.le)).trans_eq
      (inv_smul_smul₀ hL.ne' _)
  have he' := eval_le_opt Z hw'
  rw [pay_smul,inv_mul_eq_div,div_le_iff₀ hL] at he'
  rw [he,mul_assoc,mul_comm L]
  exact mul_le_mul_of_nonneg_left he' hr.le

lemma bound_closure {L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hp : p ∈ closure (cone Z h r)) (hb : ∀ i, p (some i) ≤ L) : p none ≤ r*L*opt Z := by
  have H (a : ℝ) (ha : L < a) : p none ≤ r*a*opt Z := by
    have hf := mem_closure_iff_frequently.mp hp
    have hq : ∀ᶠ q in 𝓝 p, ∀ i, q (some i) ≤ a := by
      rw [eventually_all]
      intro i
      exact ((continuous_apply (some i)).continuousAt.eventually
        (gt_mem_nhds ((hb i).trans_lt ha))).mono fun _ e => e.le
    exact le_of_tendsto_of_frequently (continuous_apply none |>.tendsto p)
      ((hf.and_eventually hq).mono fun _ hx => bound hr (hL.trans ha) hx.1 hx.2)
  exact ge_of_tendsto (f := fun a => r*a*opt Z)
    (show ContinuousWithinAt _ (Ioi L) L from (by fun_prop : Continuous (fun a => r*a*opt Z)).continuousWithinAt)
    (eventually_mem_nhdsWithin.mono H)

def entries (Z : Op K) (h : P.IsHermitian) (q : Polynomial ℝ) (r u : ℝ) :
    Option K → ℝ
  | none => opt (scaled q r Z u)
  | some i => (kernel q (h.eigenvalues i) u)^2

lemma entries_mem (hz : 0 ≤ Z) (q : Polynomial ℝ) (hr : 0 < r) (u : ℝ) :
    entries Z (marginal_nonneg hz).posSemidef.isHermitian q r u ∈
      cone Z (marginal_nonneg hz).posSemidef.isHermitian r := by
  let h := (marginal_nonneg hz).posSemidef.isHermitian
  let A := filterOp q (marginal Z) u
  have ha : A.IsHermitian := by
    unfold A
    rw [diag_filter (marginal_nonneg hz)]
    exact diag_star _ _
  obtain ⟨W,hw,he,_⟩ := optimal_exists (cut A Z)
  refine ⟨cut A W,cut_nonneg ha hw.1,?_,?_⟩
  · have H := (sub_nonneg.mpr hw.2).posSemidef.mul_mul_conjTranspose_same A
    rw [ha.eq,mul_sub,mul_one,sub_mul] at H
    rw [cut,marginal_mul_lift,marginal_lift_mul]
    refine (sub_nonneg.mp H.nonneg).trans_eq ?_
    unfold A
    rw [diag_filter (marginal_nonneg hz),diag_mul]
    simp only [entries,pow_two]
  · change opt ((r:ℂ) • cut A Z) = r * eval Z (cut A W)
    rw [opt_smul hr.le,← eval_cut,he]

end Upper

theorem scale_upper (hz : 0 ≤ Z) (q : Polynomial ℝ) {r L : ℝ}
    (hr : 0 < r) (hL : 0 < L)
    (hk : ∀ a, 0 ≤ a → ∀ᶠ T in atTop, avg (fun u => (kernel q a u)^2) T ≤ L) :
    ∀ᶠ T in atTop, avg (fun u => opt (scaled q r Z u)) T ≤ r*L*opt Z := by
  let h := (marginal_nonneg hz).posSemidef
  let f := Upper.entries Z h.isHermitian q r
  have hf (i : Option K) : Good fun u => f u i := by
    cases i with
    | none => exact scaled_opt_good hz q r
    | some i => exact (kernel_good (h.eigenvalues_nonneg i) q).pow _
  have hx : ∀ᶠ T in atTop, ∀ i : K, avg (fun u => f u (some i)) T ≤ L :=
    eventually_all.mpr fun i => hk _ (h.eigenvalues_nonneg i)
  filter_upwards [eventually_gt_atTop (0:ℝ), hx] with T ht hb
  have hh := avg_in_cone (Upper.convex Z h.isHermitian r) Upper.cone_scale f hf
    (fun u _ => Upper.entries_mem hz q hr u) ht
  exact Upper.bound_closure hr hL hh hb

end
end Uniform
end QuantumCDS
end


-- Quantum/ScaleSandwich.lean

section

namespace QuantumCDS.Uniform.Scale

noncomputable section

open Matrix Choi Filter Finset Loss

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {Z : Op K}

def Accurate (p : TracePolynomial) (ξ : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Y U : Op I),
    0 ≤ Y → Y ≤ 2 → Feasible U →
      eval Y U - ξ*(Y.trace.re + (Uᴴ*U).trace.re) ≤ p.apply Y ∧ p.apply Y ≤ opt Y + ξ*Y.trace.re

theorem mass_limit (hz : 0 ≤ Z) (ht : Z.trace = 1) :
    ∀ᶠ T in atTop, avg (squareMass (marginal Z)) T ≤ 2 := by
  have h := avg_squareMass (marginal_nonneg hz)
  rw [trace_marginal,ht,Complex.one_re] at h
  exact (h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))).mono fun _ ht => ht.le

variable {q : Polynomial ℝ} {p : TracePolynomial} {α L r ξ C : ℝ}

theorem sandwich (hz : 0 ≤ Z) (ht : Z.trace = 1)
    (hq : Profile q α L) (hr : 0 < r) (hc : 0 < C) (hξ : 0 < ξ) (hp : Accurate p ξ)
    (hbox : ∀ u : ℝ, 0 < u → Box (scaled q r Z u) ∧
      (scaled q r Z u).trace.re ≤ C * squareMass (marginal Z) u) :
    ∀ᶠ T in atTop, |r*L*opt Z - avg (fun u => p.apply (scaled q r Z u)) T| ≤
      9*α*(r*L) + ξ*(C+2)*2 := by
  obtain ⟨W,hw,he,_⟩ := optimal_exists Z
  let m := squareMass (marginal Z)
  let f (u : ℝ) := p.apply (scaled q r Z u)
  let g (u : ℝ) := eval (scaled q r Z u) (witness Z W u)
  let s (u : ℝ) := opt (scaled q r Z u)
  have hf : Good f := poly_good hz q r p
  have hg : Good g := eval_scaled_good hz W q r
  have hs : Good s := scaled_opt_good hz q r
  have hm : Good m := squareMass_good (marginal_nonneg hz)
  have hcost : Good (fun u => ξ*(C+2)*m u) := continuousOn_const.mul hm
  have h1 (u : ℝ) (hu : 0 < u) : g u - ξ*(C+2)*m u ≤ f u ∧ f u ≤ s u + ξ*(C+2)*m u := by
    obtain ⟨hU,hcostU⟩ := witness_estimate hz hw hu
    obtain ⟨⟨hY,hY'⟩,htr⟩ := hbox u hu
    obtain ⟨hlo,hhi⟩ := hp K _ _ hY hY' hU
    have hm' : 0 ≤ squareMass (marginal Z) u := by
      rw [squareMass_formula (marginal_nonneg hz) hu]
      positivity
    constructor
    · refine le_trans (sub_le_sub_left ?_ _) hlo
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((add_le_add htr hcostU).trans_eq (by unfold m; ring)) hξ.le
    · refine hhi.trans (add_le_add_right ?_ _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by norm_num)) hm')) hξ.le
  filter_upwards [eventually_ge_atTop (0:ℝ),mass_limit hz ht,
    lower hz ht hw hq hr,scale_upper hz q hr hq.mass hq.upper] with T ht' hm2 hlo hhi
  have hlow : avg (fun u => g u - ξ*(C+2)*m u) T ≤ avg f T :=
    avg_le ht' (hg.sub hcost) hf fun u hu => (h1 u hu).1
  have hhigh : avg f T ≤ avg (fun u => s u + ξ*(C+2)*m u) T :=
    avg_le ht' hf (hs.add hcost) fun u hu => (h1 u hu).2
  rw [avg_sub ht' hg hcost, avg_mul] at hlow
  rw [avg_add ht' hs hcost, avg_mul] at hhigh
  rw [he] at hlo
  change r*L*opt Z - 9*α*(r*L) ≤ avg g T at hlo
  change avg s T ≤ r*L*opt Z at hhi
  have he2 : ξ*(C+2)*avg m T ≤ ξ*(C+2)*2 := mul_le_mul_of_nonneg_left hm2 (by positivity)
  have hpos := hq.pos
  have hl := hq.mass
  change |r*L*opt Z - avg f T| ≤ _
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ 9*α*(r*L) by positivity]

theorem normalized {ε : ℝ} (hz : 0 ≤ Z) (ht : Z.trace = 1)
    (hq : Profile q α L) (hr : 0 < r) (hc : 0 < C) (hξ : 0 < ξ) (hp : Accurate p ξ)
    (hbox : ∀ u : ℝ, 0 < u → Box (scaled q r Z u) ∧
      (scaled q r Z u).trace.re ≤ C * squareMass (marginal Z) u)
    (hα : 9*α ≤ ε/2) (hcost : ξ*(C+2)*2 ≤ r*L*(ε/2)) :
    ∀ᶠ T in atTop, |opt Z - (r*L)⁻¹ * avg (fun u => p.apply (scaled q r Z u)) T| ≤ ε := by
  have hrl := mul_pos hr hq.mass
  filter_upwards [sandwich hz ht hq hr hc hξ hp hbox] with T hT
  apply le_of_mul_le_mul_left _ hrl
  rw [← abs_of_pos hrl, ← abs_mul, abs_of_pos hrl, mul_sub, ← mul_assoc, mul_inv_cancel₀ hrl.ne',
    one_mul]
  linarith [mul_le_mul_of_nonneg_right hα hrl.le]

end
end Scale
end Uniform
end QuantumCDS
end


-- Quantum/ScaleBox.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private lemma kernel_control (q : Polynomial ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a u : ℝ, 0 ≤ a → 0 < u →
      r * (kernel q a u * a * kernel q a u) ≤ (a/(a+u))^2 ∧ (a/(a+u))^2 ≤ 1 := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
    (show ContinuousOn (fun x => (q.eval x)^2) _ from (q.continuous.pow 2).continuousOn)
  let c := (q.eval v)^2 + 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c⁻¹,by positivity,?_⟩
  intro a u ha hu
  let x := a/(a+u)
  have he : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold x; positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hq : (q.eval x)^2 ≤ c := le_trans (hm he) (by unfold c; dsimp; linarith)
  have hl : x * (q.eval x)^2 ≤ c := (mul_le_of_le_one_left (sq_nonneg _) he.2).trans hq
  have hid : kernel q a u * a * kernel q a u = x^2 * (x * (q.eval x)^2) := by
    have hh : rfun u a ^ 2 = (a+u)⁻¹ := by
      rw [rfun,max_eq_left ha,inv_pow,Real.sq_sqrt (by positivity)]
    rw [kernel,show a/(a+u) = x from rfl]
    calc
      _ = x^2 * (a * (rfun u a)^2 * (q.eval x)^2) := by ring
      _ = _ := by rw [hh,← div_eq_mul_inv]
  rw [hid,inv_mul_eq_div,div_le_iff₀ hc]
  exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),pow_le_one₀ he.1 he.2⟩

private lemma marginal_scaled {K : Type} [Fintype K] [DecidableEq K] {Z : Op K}
    (hz : 0 ≤ Z) (q : Polynomial ℝ) (r u : ℝ) :
    let h := (marginal_nonneg hz).posSemidef.isHermitian
    marginal (scaled q r Z u) = diagOf h (fun i =>
      r * (kernel q (h.eigenvalues i) u * h.eigenvalues i * kernel q (h.eigenvalues i) u)) := by
  let h := (marginal_nonneg hz).posSemidef.isHermitian
  rw [scaled, Upper.marg_smul,marginal_mul_lift,marginal_lift_mul,diag_filter (marginal_nonneg hz)]
  dsimp only
  conv_lhs => arg 2; lhs; rhs; rw [← diag_self h]
  rw [diag_mul,diag_mul,diag_smul]

theorem normalization (q : Polynomial ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ {K : Type} [Fintype K] [DecidableEq K]
      {Z : Op K}, 0 ≤ Z → ∀ u : ℝ, 0 < u → Choi.Box (scaled q r Z u) ∧
        (scaled q r Z u).trace.re ≤ C * squareMass (marginal Z) u := by
  obtain ⟨r,hr,h⟩ := kernel_control q
  refine ⟨r,hr,1,zero_lt_one,?_⟩
  intro K _ _ Z hz u hu
  let hp := (marginal_nonneg hz).posSemidef
  let p := hp.isHermitian.eigenvalues
  let f (i : K) := r * (kernel q (p i) u * p i * kernel q (p i) u)
  have hh (i : K) : f i ≤ (p i/(p i+u))^2 ∧ (p i/(p i+u))^2 ≤ 1 :=
    h (p i) u (hp.eigenvalues_nonneg i) hu
  have he : Feasible (scaled q r Z u) := by
    constructor
    · have hA : (filterOp q (marginal Z) u).IsHermitian := by
        rw [diag_filter (marginal_nonneg hz)]
        exact diag_star _ _
      exact smul_nonneg hr.le (cut_nonneg hA hz)
    · rw [marginal_scaled hz]
      have hd := diag_nn hp.isHermitian (fun i => 1 - f i)
        (fun i => sub_nonneg.mpr ((hh i).1.trans (hh i).2))
      have heq : diagOf hp.isHermitian (fun i => 1 - f i) + diagOf hp.isHermitian f = 1 := by
        rw [diag_add]; simp [diag_one]
      exact (le_add_of_nonneg_left hd).trans_eq heq
  refine ⟨⟨he.1,he.le_two⟩,?_⟩
  rw [one_mul,← trace_marginal, marginal_scaled hz,diag_trace,Complex.ofReal_re,
    squareMass_formula (marginal_nonneg hz) hu]
  exact sum_le_sum fun i _ => (hh i).1

end
end Uniform
end QuantumCDS
end


-- Quantum/ScaleProfile.lean

section

namespace QuantumCDS.Uniform.Profile

noncomputable section

open Real Set

structure Window (q : Polynomial ℝ) (τ δ : ℝ) : Prop where
  tpos : 0 < τ
  tsmall : τ ≤ 1
  dpos : 0 < δ
  dsmall : δ ≤ 1
  bounds : ∀ x ∈ Icc (0:ℝ) 1,
    1-τ ≤ q.eval x * √(max δ (1-x)) ∧ q.eval x * √(max δ (1-x)) ≤ 1

variable {q : Polynomial ℝ} {τ δ a b u : ℝ}

lemma choose (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ q, Window q τ δ := by
  let f (x : ℝ) := (1-τ/2) / √(max δ (1-x))
  have hs (x : ℝ) : 0 < √(max δ (1-x)) :=
    sqrt_pos.mpr (hd.trans_le (le_max_left ..))
  have hf : Continuous f := continuous_const.div (by fun_prop) fun x => (hs x).ne'
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn (τ/2)
    (by positivity)
  refine ⟨q,ht,ht',hd,hd',?_⟩
  intro x hx
  have he : √(max δ (1-x)) ≤ 1 := sqrt_le_one.mpr (max_le hd' (by linarith [hx.1]))
  have ha := mul_le_mul (hq x hx).le he (hs x).le (by positivity)
  rw [← abs_of_pos (hs x)] at ha
  dsimp only [f] at ha
  rw [← abs_mul, sub_mul, mul_one, div_mul_cancel₀ _ (hs x).ne'] at ha
  exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩

namespace Window

variable (h : Window q τ δ)

include h

lemma at_ratio (ha : 0 ≤ a) (hu : 0 < u) :
    1 - τ ≤ q.eval (a/(a+u)) * √(max δ (u/(a+u))) ∧
    q.eval (a/(a+u)) * √(max δ (u/(a+u))) ≤ 1 := by
  have hr : a/(a+u) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hb := h.bounds _ hr
  rwa [show 1-a/(a+u) = u/(a+u) by field_simp; ring] at hb

lemma q_nonneg (ha : 0 ≤ a) (hu : 0 < u) : 0 ≤ q.eval (a/(a+u)) := by
  have hb := (sub_nonneg.mpr h.tsmall).trans (h.at_ratio ha hu).1
  exact nonneg_of_mul_nonneg_left hb (sqrt_pos.mpr (h.dpos.trans_le (le_max_left ..)))

lemma kernel_nn (ha : 0 ≤ a) (hu : 0 < u) : 0 ≤ kernel q a u := by
  have := h.q_nonneg ha hu
  rw [kernel, rfun, max_eq_left ha]
  positivity

lemma damp_nn (ha : 0 ≤ a) (hu : 0 < u) : 0 ≤ damp q a u :=
  mul_nonneg (by positivity) (h.kernel_nn ha hu)

lemma kernel_upper (ha : 0 < a) (hu : 0 < u) :
    (kernel q a u)^2 ≤ 1/(δ*a) ∧ (kernel q a u)^2 ≤ 1/u ∧ (kernel q a u)^2 ≤ a/u^2 := by
  let d := max δ (u/(a+u))
  have hd : 0 < d := h.dpos.trans_le (le_max_left ..)
  have he : (q.eval (a/(a+u)))^2 * d ≤ 1 := by
    rw [← sq_sqrt hd.le, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg (h.q_nonneg ha.le hu) (sqrt_nonneg _))
      (h.at_ratio ha.le hu).2
  have hk : (kernel q a u)^2 * (d*(a+u)) ≤ (a/(a+u))^2 := by
    rw [kernel, rfun, max_eq_left ha.le, mul_pow, mul_pow, inv_pow, sq_sqrt (by positivity)]
    calc
      _ = (a/(a+u))^2 * ((q.eval (a/(a+u)))^2 * d) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) he
  have hr : a/(a+u) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hv := hk.trans (pow_le_of_le_one (by positivity) hr (by decide : 2 ≠ 0))
  have hu' : u ≤ d*(a+u) := (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  have hd' : δ*a ≤ d*(a+u) := mul_le_mul (le_max_left ..) (by linarith) ha.le hd.le
  have hw := (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)).trans hv
  refine ⟨(le_div_iff₀ (mul_pos h.dpos ha)).mpr
    ((mul_le_mul_of_nonneg_left hd' (sq_nonneg _)).trans (hv.trans hr)),
    (le_div_iff₀ hu).mpr (hw.trans hr), ?_⟩
  rw [sq u, ← div_div, le_div_iff₀ hu]
  exact hw.trans (div_le_div_of_nonneg_left ha.le hu (by linarith))

lemma damp_lower (ha : 0 < a) (hu : 0 < u) (hlo : 2*δ*a ≤ u) (hhi : u ≤ τ*a) :
    (1-τ)^3 ≤ damp q a u * √u := by
  have ht := h.tpos
  have hd := h.dpos
  have ha' := hhi.trans (mul_le_of_le_one_left ha.le h.tsmall)
  have he : δ ≤ u/(a+u) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_left ha' hd.le])
  have hb := (h.at_ratio ha.le hu).1
  rw [max_eq_right he, sqrt_div hu.le] at hb
  have hr : 1-τ ≤ a/(a+u) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hc := sub_nonneg.mpr h.tsmall
  calc
    _ = (1-τ)^2 * (1-τ) := pow_succ _ _
    _ ≤ (a/(a+u))^2 * (q.eval (a/(a+u)) * (√u / √(a+u))) :=
      mul_le_mul (pow_le_pow_left₀ hc hr _) hb hc (sq_nonneg _)
    _ = _ := by rw [damp, kernel, rfun, max_eq_left ha.le, div_eq_mul_inv (√u)]; ring

end Window
end
end Profile
end Uniform
end QuantumCDS
end


-- Quantum/ScaleIntegrals.lean

section

namespace QuantumCDS.Uniform.Profile

noncomputable section

open Real Set MeasureTheory Filter

variable {a b c d δ : ℝ} {f : ℝ → ℝ}

lemma pos_segment (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi (0 : ℝ) := by
  simp [uIcc, Icc_subset_Ioi_iff, ha, hb]

lemma integrable (ha : 0 < a) (hb : 0 < b) (hf : Good f) : IntervalIntegrable f volume a b :=
  (hf.mono (pos_segment ha hb)).intervalIntegrable

lemma one_div_good : Good (fun u : ℝ => 1/u) :=
  continuousOn_const.div continuousOn_id (fun _ hu => (show (0:ℝ) < _ from hu).ne')

lemma log_int (ha : 0 < a) (hb : 0 < b) :
    (∫ u in a..b, 1/u) = log (b/a) := by
  exact integral_one_div (fun h => lt_irrefl (0:ℝ) (pos_segment ha hb h))

lemma tail_int (ha : 0 < a) (hb : 0 < b) :
    (∫ u in a..b, a/u^2) ≤ 1 := by
  have hf : Good (fun u => a/u^2) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun _ hu => pow_ne_zero _
      (show (0:ℝ) < _ from hu).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -(a/u)) _
    (integrable ha hb hf), div_self ha.ne']
  · linarith [div_pos ha hb]
  intro x hx
  have h : 0 < x := pos_segment ha hb hx
  have he := (hasDerivAt_const x a).div (hasDerivAt_id' x) h.ne'
  convert he.neg using 1 <;> try rfl
  simp [neg_div]

lemma avg_upper (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ 1) (hf : Good f)
    (h : ∀ u, 0 < u → f u ≤ 1/(δ*a) ∧ f u ≤ 1/u ∧ f u ≤ a/u^2) :
    ∀ᶠ T in atTop, avg f T ≤ 2 - log δ := by
  have hx := mul_pos hd ha
  have hy := mul_le_of_le_one_left ha.le hd'
  filter_upwards [eventually_ge_atTop (0:ℝ), cutoff_down.eventually (gt_mem_nhds hx),
    cutoff_up.eventually (eventually_ge_atTop a)] with T hT hlu hur
  change (T+1)⁻¹ < δ*a at hlu
  change a ≤ T+1 at hur
  have hl : 0 < (T+1)⁻¹ := by positivity
  have hr : 0 < T+1 := by positivity
  have h₁ : (∫ u in (T+1)⁻¹..(δ*a), f u) ≤ 1 := by
    refine (intervalIntegral.integral_mono_on hlu.le (integrable hl hx hf)
      (g := fun _ => 1/(δ*a)) intervalIntegrable_const
      (fun u hu => (h u (hl.trans_le hu.1)).1)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc, mul_one]
    exact (div_le_one hx).mpr (by linarith)
  have h₂ : (∫ u in (δ*a)..a, f u) ≤ -log δ := by
    refine (intervalIntegral.integral_mono_on hy (integrable hx ha hf)
      (integrable hx ha one_div_good) (fun u hu => (h u (hx.trans_le hu.1)).2.1)).trans_eq ?_
    rw [log_int hx ha, log_div ha.ne' hx.ne', log_mul hd.ne' ha.ne']
    ring
  have h₃ : (∫ u in a..(T+1), f u) ≤ 1 := by
    have hg : Good (fun u => a/u^2) :=
      continuousOn_const.div (continuousOn_id.pow _) (fun _ hu => pow_ne_zero _
        (show (0:ℝ) < _ from hu).ne')
    exact (intervalIntegral.integral_mono_on hur (integrable ha hr hf)
      (integrable ha hr hg) (fun u hu => (h u (ha.trans_le hu.1)).2.2)).trans (tail_int ha hr)
  rw [avg, ← intervalIntegral.integral_add_adjacent_intervals
    (integrable hl ha hf) (integrable ha hr hf),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable hl hx hf) (integrable hx ha hf)]
  linarith

lemma avg_lower (ha : 0 < a) (hab : a ≤ b) (c : ℝ) (hf : Good f)
    (hn : ∀ u, 0 < u → 0 ≤ f u) (h : ∀ u ∈ Icc a b, c ≤ f u * u) :
    ∀ᶠ T in atTop, c * log (b/a) ≤ avg f T := by
  have hb := ha.trans_le hab
  filter_upwards [eventually_ge_atTop (0:ℝ), cutoff_down.eventually (gt_mem_nhds ha),
    cutoff_up.eventually (eventually_ge_atTop b)] with T hT hlu hur
  change (T+1)⁻¹ < a at hlu
  change b ≤ T+1 at hur
  have hc : Good (fun u : ℝ => c*(1/u)) := continuousOn_const.mul one_div_good
  have he : (∫ u in a..b, c*(1/u)) ≤ ∫ u in a..b, f u := by
    apply intervalIntegral.integral_mono_on hab (integrable ha hb hc) (integrable ha hb hf)
    intro u hu
    rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (ha.trans_le hu.1)).mpr (h u hu)
  rw [intervalIntegral.integral_const_mul, log_int ha hb] at he
  refine he.trans (intervalIntegral.integral_mono_interval hlu.le hab hur ?_
    (cutoff_integrable hT hf))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hn u (lt_trans (by positivity) hu.1)

end
end Profile
end Uniform
end QuantumCDS
end


-- Quantum/ScaleScalar.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Real Set Filter

namespace Profile

variable {α τ δ a b β : ℝ} {q : Polynomial ℝ}

lemma Window.upper (h : Window q τ δ) (ha : 0 ≤ a) :
    ∀ᶠ T in atTop, avg (fun u => (kernel q a u)^2) T ≤ 2 - log δ := by
  rcases ha.eq_or_lt with rfl | ha
  · exact Eventually.of_forall fun T => by
      simp only [avg, kernel, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, intervalIntegral.integral_zero]
      linarith [log_nonpos h.dpos.le h.dsmall]
  exact avg_upper ha h.dpos h.dsmall ((kernel_good ha.le q).pow _) fun _ => h.kernel_upper ha

lemma Window.lower (h : Window q τ δ) (ha : 0 < a) (hab : α^2*a ≤ b) (hba : b ≤ a)
    (hα : 0 < α) (hβ : β = τ * α^2 / 2) (hd : δ ≤ β) :
    ∀ᶠ T in atTop, (1-6*τ) * log (β/δ) ≤ avg (fun u => damp q a u * damp q b u) T := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hab
  have hd' := h.dpos
  have ht := h.tpos
  have hx : 0 < 2*δ*a := by positivity
  have hxy : 2*δ*a ≤ 2*β*a := by gcongr
  have he : (2*β*a)/(2*δ*a) = β/δ := by field_simp
  rw [← he]
  refine avg_lower hx hxy _ ((damp_good ha.le q).mul (damp_good hb.le q))
    (fun u hu => mul_nonneg (h.damp_nn ha.le hu) (h.damp_nn hb.le hu)) ?_
  intro u hu
  have hu' := hx.trans_le hu.1
  have hu₁ : 2*δ*b ≤ u := (mul_le_mul_of_nonneg_left hba (by positivity)).trans hu.1
  have hu₂ : u ≤ τ*b := hu.2.trans (by
    rw [hβ, show 2*(τ * α^2 / 2)*a = τ*(α^2*a) by ring]
    exact mul_le_mul_of_nonneg_left hab ht.le)
  have hc := h.damp_lower ha hu' hu.1 (hu₂.trans (mul_le_mul_of_nonneg_left hba ht.le))
  have hd₂ := h.damp_lower hb hu' hu₁ hu₂
  have hpow := one_add_mul_le_pow (show -2 ≤ -τ by linarith [h.tsmall]) 6
  norm_num [← sub_eq_add_neg] at hpow
  have hnn := sub_nonneg.mpr h.tsmall
  calc
    _ ≤ (1-τ)^6 := by linarith
    _ = (1-τ)^3 * (1-τ)^3 := by ring
    _ ≤ (damp q a u * √u) * (damp q b u * √u) :=
      mul_le_mul hc hd₂ (by positivity) ((by positivity : 0 ≤ (1-τ)^3).trans hc)
    _ = _ := by rw [mul_mul_mul_comm, ← sq, sq_sqrt hu'.le]

lemma width (hα : 0 < α) (hα' : α < 1) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ δ, 0 < δ ∧ δ ≤ β ∧
      (1-α)*(2-log δ) ≤ (1-6*(α/12))*log (β/δ) := by
  let N := 2*(2-log β)/α
  have hg := log_nonpos hβ.le hβ'
  have hg' : 0 < 2-log β := by linarith
  have hn : 0 < N := by unfold N; positivity
  have he : α*N = 2*(2-log β) := by unfold N; field_simp
  refine ⟨β * exp (-N), by positivity,
    mul_le_of_le_one_right hβ.le (exp_le_one_iff.mpr (by linarith)), ?_⟩
  rw [log_div hβ.ne' (by positivity), log_mul hβ.ne' (by positivity), log_exp]
  nlinarith [mul_pos hα hg']

end Profile

theorem kernel_choice {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ (q : Polynomial ℝ) (L : ℝ), 0 < L ∧
      (∀ a, 0 ≤ a → ∀ u, 0 < u → 0 ≤ kernel q a u) ∧
      (∀ a, 0 ≤ a → ∀ᶠ T in atTop, avg (fun u => (kernel q a u)^2) T ≤ L) ∧
      (∀ a b, 0 < a → α^2*a ≤ b → b ≤ a →
        ∀ᶠ T in atTop, (1-α)*L ≤ avg (fun u => damp q a u * damp q b u) T) := by
  let β := (α/12) * α^2 / 2
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1 := by
    have hc := pow_le_one₀ hα.le hα'.le (n := 2)
    unfold β
    nlinarith [mul_le_of_le_one_right hα.le hc]
  obtain ⟨δ,hd,hδ,hw⟩ := Profile.width hα hα' hb hb'
  obtain ⟨q,h⟩ := Profile.choose (by positivity : 0 < α/12) (by linarith) hd (hδ.trans hb')
  refine ⟨q,2-log δ,by linarith [log_nonpos hd.le h.dsmall],
    fun _ ha _ hu => h.kernel_nn ha hu, fun _ => h.upper, ?_⟩
  intro a b ha hab hba
  exact (h.lower ha hab hba hα rfl hδ).mono fun _ ht => hw.trans ht

end
end Uniform
end QuantumCDS
end


-- Quantum/ResolventSeries.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

abbrev MatrixFamily := ∀ x : Input, ℝ → Mat x.K

inductive Series (k : ℕ) : MatrixFamily → Prop
  | atom (w : List Symbol) (h : k ≤ w.length) :
      Series k (fun x u => product x.state u w)
  | add {F G : MatrixFamily} (hf : Series k F) (hg : Series k G) :
      Series k (fun x u => F x u + G x u)
  | smul {F : MatrixFamily} (a : ℝ) (hf : Series k F) :
      Series k (fun x u => a • F x u)

namespace Series

variable {F G : MatrixFamily} {k l : ℕ}

theorem lower (h : Series k F) (hk : l ≤ k) : Series l F := by
  induction h with
  | atom w hw => exact .atom w (hk.trans hw)
  | add _ _ h1 h2 => exact .add h1 h2
  | smul a _ hh => exact .smul a hh

theorem single (a : Symbol) : Series 1 (fun x u => chunk x.state u a) := by
  simpa [product] using atom (k := 1) [a] (by simp)

theorem mul (h : Series k F) (hg : Series l G) :
    Series (k+l) (fun x u => F x u * G x u) := by
  induction h with
  | add _ _ h1 h2 => simpa only [Matrix.add_mul] using h1.add h2
  | smul a _ hh => simpa only [Matrix.smul_mul] using Series.smul a hh
  | atom w hw =>
    induction hg with
    | atom v hv =>
      simpa only [product, List.map_append, List.prod_append] using
        atom (k := k+l) (w ++ v) (by rw [List.length_append]; omega)
    | add _ _ h1 h2 => simpa only [Matrix.mul_add] using h1.add h2
    | smul a _ hh => simpa only [Matrix.mul_smul] using Series.smul a hh

theorem pow (h : Series 1 F) (n : ℕ) : Series n (fun x u => F x u ^ n) := by
  induction n with
  | zero => simpa [product] using atom (k := 0) [] (by simp)
  | succ n ih => simpa only [pow_succ] using ih.mul h

omit [Fintype I] in
theorem sum {F : I → MatrixFamily} (s : Finset I) (h : ∀ i, Series k (F i)) :
    Series k (fun x u => ∑ i ∈ s, F i x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Series.smul 0 (atom (k := k) (List.replicate k none) (by simp))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem cont (h : Series k F) (x : Input) : ContinuousOn (F x) (Set.Ioi 0) := by
  induction h with
  | atom w _ => exact product_cont x.nonneg w
  | add _ _ h1 h2 => exact h1.add h2
  | smul a _ hh => exact (continuousOn_const (c := a)).smul hh

theorem approx (h : Series 3 F) (hm : MomentApproximation) :
    Approx (fun x => avg (fun u => (F x u).trace.re)) := by
  induction h with
  | atom w hw => exact hm w hw
  | add hf hg h1 h2 =>
    refine approx_of_eventuallyEq ?_ (h1.add h2)
    intro x
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    simp only [trace_add, Complex.add_re]
    exact avg_add hT (trace_good (hf.cont x)) (trace_good (hg.cont x))
  | smul a _ hh =>
    refine approx_of_eventuallyEq ?_ (hh.mul a)
    intro x
    filter_upwards with T
    simp only [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    exact avg_mul _ _ _

end Series
end
end Uniform
end QuantumCDS
end


-- Quantum/ResolventPoly.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable [DecidableEq K]

omit [Fintype I] in
theorem diag_sum {P : Mat K} (h : P.IsHermitian) (s : Finset I) (f : I → K → ℝ) :
    (∑ i ∈ s, diagOf h (f i)) = diagOf h (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diagOf, Loss.D]
  | @insert i s hi ih => simp only [sum_insert hi, ih, diag_add]

def polyFilter (q : Polynomial ℝ) (P : Mat K) (u : ℝ) : Mat K :=
  ∑ i ∈ q.support, q.coeff i • wrap P P u ^ (i+1)

theorem filter_series (q : Polynomial ℝ) :
    Series 1 (fun x u => polyFilter q (marginal x.state) u) := by
  refine Series.sum (F := fun i x u =>
    q.coeff i • (chunk x.state u none)^(i+1)) q.support ?_
  intro i
  exact .smul (q.coeff i) (((Series.single none).pow (i+1)).lower (by omega))

theorem polyFilter_diag (q : Polynomial ℝ) {P : Mat K} (hp : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    polyFilter q P u = diagOf hp.posSemidef.isHermitian
      (fun i => let z := hp.posSemidef.isHermitian.eigenvalues i /
        (hp.posSemidef.isHermitian.eigenvalues i + u); z * q.eval z) := by
  simp only [polyFilter, diag_wrap hp hu, diag_pow, diag_smul, diag_sum]
  congr 1
  funext i
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, mul_sum, pow_succ]
  exact sum_congr rfl fun _ _ => by ring

theorem filter_eq (q : Polynomial ℝ) {P : Mat K} (hp : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    filterOp q P u = polyFilter q P u * rad P u ∧
      filterOp q P u = rad P u * polyFilter q P u := by
  let e := hp.posSemidef.isHermitian
  rw [polyFilter_diag q hp hu, diag_rad e, diag_mul, diag_mul, filterOp, e.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  constructor
  · rfl
  · conv_rhs => arg 2; ext i; rw [mul_comm]
    rfl

omit [DecidableEq K] in
theorem block_lift (A : Mat K) (Z : Op K) (s t : Q) :
    block (lift A * Z * lift A) s t = A * block Z s t * A := by
  ext i j
  change (lift A * Z * lift A) (s,i) (t,j) = _
  rw [mul_lift_apply]
  simp only [lift_mul_apply]
  simp only [Matrix.mul_apply]
  rfl

def filteredBlock (q : Polynomial ℝ) (r : ℝ) (Z : Op K) (u : ℝ) (a : Letter) : Mat K :=
  r • (polyFilter q (marginal Z) u * chunk Z u (some a) * polyFilter q (marginal Z) u)

theorem filtered_eq (q : Polynomial ℝ) (r : ℝ) {Z : Op K} (hz : 0 ≤ Z)
    {u : ℝ} (hu : 0 < u) (a : Letter) :
    block (scaled q r Z u) a.1 a.2 = filteredBlock q r Z u a := by
  let P := marginal Z
  let A := filterOp q P u
  change r • block (lift A * Z * lift A) a.1 a.2 = _
  rw [block_lift]
  obtain ⟨hl,hr⟩ := filter_eq q (marginal_nonneg hz) hu
  unfold A P
  conv_lhs => arg 2; arg 1; arg 1; rw [hl]
  rw [hr]
  simp only [filteredBlock, chunk, piece, wrap, Matrix.mul_assoc]

abbrev filteredWord (q : Polynomial ℝ) (r : ℝ) (w : List Letter) : MatrixFamily :=
  fun x u => (w.map (filteredBlock q r x.state u)).prod

theorem word_eq (q : Polynomial ℝ) (r : ℝ) (w : List Letter)
    (x : Input) {u : ℝ} (hu : 0 < u) :
    word (scaled q r x.state u) w = filteredWord q r w x u := by
  simp only [word, filteredWord, filtered_eq q r x.nonneg hu]

theorem filtered_series (q : Polynomial ℝ) (r : ℝ) (w : List Letter) :
    Series (3*w.length) (filteredWord q r w) := by
  unfold filteredWord
  induction w with
  | nil => simpa [product] using Series.atom (k := 0) [] (by simp)
  | cons a w ih =>
    have hb : Series 3 (fun x u => filteredBlock q r x.state u a) :=
      .smul r (((filter_series q).mul (Series.single (some a))).mul (filter_series q))
    rw [List.length_cons, mul_add, mul_one, add_comm]
    simpa only [List.map_cons, List.prod_cons] using hb.mul ih

theorem polynomial_approx (hm : MomentApproximation) (q : Polynomial ℝ) (r : ℝ)
    (p : TracePolynomial) : Approx (fun x => avg (fun u => p.apply (scaled q r x.state u))) := by
  have hw (i : Fin p.m) : Series 3 (filteredWord q r (p.words i)) := by
    have := List.length_pos_iff.mpr (p.ne_nil i)
    exact (filtered_series q r _).lower (by omega)
  let F : MatrixFamily := fun x u => ∑ i, p.coeff i • filteredWord q r (p.words i) x u
  have hf : Series 3 F :=
    Series.sum (F := fun i x u => p.coeff i • filteredWord q r (p.words i) x u)
      univ (fun i => .smul _ (hw i))
  refine approx_of_eventuallyEq ?_ (hf.approx hm)
  intro x
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  refine avg_eq hT fun u hu => ?_
  simp only [TracePolynomial.apply, word_eq q r _ x hu, F, trace_sum, trace_smul,
    Complex.real_smul, Complex.re_sum, Complex.re_ofReal_mul]

end
end Uniform
end QuantumCDS
end


-- Quantum/ScaleProof.lean

section

namespace QuantumCDS.Uniform

open Choi Filter

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem scale_of_profiles (hp : Choi.PolynomialApproximation) (hm : MomentApproximation)
    (hk : ∀ α : ℝ, 0 < α → α < 1 → ∃ q L, Scale.Profile q α L) :
    Approx (fun x _ => opt x.state) := by
  apply approx_limit
  intro ε hε
  let α := min (ε/18) (1/2)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨q,L,hq⟩ := hk α hα hα'
  obtain ⟨r,hr,C,hc,hbox⟩ := normalization q
  have hL := hq.mass
  let ξ := r*L*ε/(4*(C+2))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hcost : ξ*(C+2)*2 ≤ r*L*(ε/2) := le_of_eq (by unfold ξ; field_simp; ring)
  obtain ⟨p,hp',_⟩ := hp ξ hξ
  refine ⟨_,(polynomial_approx hm q r p).mul (r*L)⁻¹, fun x => ?_⟩
  exact Scale.normalized x.nonneg x.unit hq hr hc hξ hp' (hbox x.nonneg)
    (by linarith [show α ≤ ε/18 from min_le_left _ _]) hcost

theorem scale_approx (hp : Choi.PolynomialApproximation) (hm : MomentApproximation) :
    Approx (fun x _ => opt x.state) := by
  apply scale_of_profiles hp hm
  intro α hα hα'
  obtain ⟨q,L,hL,hn,hu,hl⟩ := kernel_choice hα hα'
  exact ⟨q,L,hα,hL,hn,hu,hl⟩

end Uniform
end QuantumCDS
end


-- Quantum/CycleDefs.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable {n : ℕ} [NeZero n]

def base (n : ℕ) (Z : Op K) : Mat (Fin n × K) :=
  fun i j => if i.1 = j.1 then marginal Z i.2 j.2 else 0

def forward (w : Fin n → Symbol) (Z : Op K) : Mat (Fin n × K) :=
  fun i j => if i.1 + 1 = j.1 then piece Z (w i.1) i.2 j.2 else 0

def backward (w : Fin n → Symbol) (Z : Op K) : Mat (Fin n × K) :=
  fun i j => if j.1 + 1 = i.1 then piece Z (flip (w j.1)) i.2 j.2 else 0

def direction (w : Fin n → Symbol) (z : ℂ) (Z : Op K) : Mat (Fin n × K) :=
  (1/2 : ℝ) • (z • forward w Z + star z • backward w Z)

def cycle (w : Fin n → Symbol) (z : ℂ) (t : ℝ) (Z : Op K) : Mat (Fin n × K) :=
  (n:ℝ)⁻¹ • (base n Z - t • direction w z Z)

end
end Uniform
end QuantumCDS
end


-- Quantum/CycleEdges.lean

section

namespace QuantumCDS.Uniform.Edge

noncomputable section

open Matrix Choi Filter Finset

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]

def leg [DecidableEq J] [DecidableEq K] (i : J) : Matrix (J × K) K ℂ :=
  fun x k => if x.1 = i ∧ x.2 = k then 1 else 0

def put [DecidableEq J] (i j : J) (P : Mat K) : Mat (J × K) :=
  fun x y => if x.1 = i then if y.1 = j then P x.2 y.2 else 0 else 0

omit [Fintype J] in
lemma put_eq [DecidableEq J] [DecidableEq K] (i j : J) (P : Mat K) :
    put i j P = leg (K := K) i * P * (leg (K := K) j)ᴴ := by
  ext x y
  by_cases hx : x.1 = i <;> by_cases hy : y.1 = j <;>
    simp [put, leg, Matrix.mul_apply, Matrix.conjTranspose_apply, hx, hy]

lemma put_nonneg [DecidableEq J] (i : J) {P : Mat K} (hp : 0 ≤ P) : 0 ≤ put i i P := by
  classical
  rw [put_eq]
  exact (hp.posSemidef.mul_mul_conjTranspose_same _).nonneg

lemma extract [DecidableEq J] [DecidableEq K] (a b : J) (P : Mat (J × K)) (x y : K) :
    ((leg (K := K) a)ᴴ * P * leg (K := K) b) x y = P (a,x) (b,y) := by
  simp [leg, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, ite_and, apply_ite (starRingEnd ℂ)]

lemma gram [DecidableEq J] (i j : J) (z : ℂ) (hz : ‖z‖ = 1)
    {P : Mat K} {T : Mat I} (ht : 0 ≤ T) (G H : Matrix K I ℂ)
    (hg : G * T * Gᴴ ≤ P) (hh : H * T * Hᴴ ≤ P) :
    0 ≤ put i i P + put j j P + (z • put i j (G*T*Hᴴ) + star z • put j i (H*T*Gᴴ)) := by
  classical
  let A : Matrix (J × K) I ℂ := leg (K := K) i * G
  let B : Matrix (J × K) I ℂ := leg (K := K) j * H
  have hc : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have he : (z • A + B) * T * (z • A + B)ᴴ =
      put i i (G*T*Gᴴ) + put j j (H*T*Hᴴ) +
        (z • put i j (G*T*Hᴴ) + star z • put j i (H*T*Gᴴ)) := by
    simp only [A, B, put_eq, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, show star z * z = 1 by rw [mul_comm, hc],
      one_smul, Matrix.mul_assoc]
    abel
  have ha := (ht.posSemidef.mul_mul_conjTranspose_same (z • A + B)).nonneg
  rw [he] at ha
  have hm (r : J) (L : Matrix K I ℂ) (h : L*T*Lᴴ ≤ P) : put r r (L*T*Lᴴ) ≤ put r r P := by
    rw [← sub_nonneg, put_eq, put_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same _).nonneg
  exact ha.trans (add_le_add_left (add_le_add (hm i G hg) (hm j H hh)) _)

omit [Fintype K] in
lemma block_le {Z : Op K} (hz : 0 ≤ Z) (a : Q) : block Z a a ≤ marginal Z := by
  fin_cases a
  · exact le_add_of_nonneg_right (hz.posSemidef.submatrix (1, ·)).nonneg
  · exact le_add_of_nonneg_left (hz.posSemidef.submatrix (0, ·)).nonneg

lemma single [DecidableEq J] (i j : J) (z : ℂ) (hz : ‖z‖ = 1)
    {Z : Op K} (hZ : 0 ≤ Z) (s : Symbol) :
    0 ≤ put i i (marginal Z) + put j j (marginal Z) +
      (z • put i j (piece Z s) + star z • put j i (piece Z (flip s))) := by
  classical
  rcases s with _ | ⟨a,b⟩
  · simpa [piece, flip] using gram i j z hz (marginal_nonneg hZ) 1 1
      (P := marginal Z) (by simp) (by simp)
  have he (r t : Q) : (leg (K := K) r)ᴴ * Z * ((leg (K := K) t)ᴴ)ᴴ = block Z r t := by
    rw [conjTranspose_conjTranspose]
    exact Matrix.ext (extract r t Z)
  simpa only [he, piece, flip, Option.map, Prod.swap] using
    gram i j z hz hZ (leg (K := K) a)ᴴ (leg (K := K) b)ᴴ (P := marginal Z)
      (by rw [he]; exact block_le hZ a) (by rw [he]; exact block_le hZ b)

end
end Edge
end Uniform
end QuantumCDS
end


-- Quantum/CycleRelative.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset Edge

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K]

omit [Fintype K] in
lemma cycle_diagonal (n : ℕ) (Z : Op K) :
    (∑ i : Fin n, put i i (marginal Z)) = base n Z := by
  ext x y
  simp only [Matrix.sum_apply, put, sum_ite_eq, mem_univ, ite_true, base]
  simp [eq_comm]

theorem cycle_base (n : ℕ) (Z : Op K) (hZ : 0 ≤ Z) : 0 ≤ base n Z := by
  rw [← cycle_diagonal]
  exact sum_nonneg fun i _ => put_nonneg i (marginal_nonneg hZ)

variable {n : ℕ} [NeZero n]

omit [Fintype K] in
lemma cycle_forward (w : Fin n → Symbol) (Z : Op K) :
    (∑ i, put i (i+1) (piece Z (w i))) = forward w Z := by
  ext x y
  simp only [Matrix.sum_apply, put, sum_ite_eq, mem_univ, ite_true, forward]
  simp [eq_comm]

omit [Fintype K] in
lemma cycle_backward (w : Fin n → Symbol) (Z : Op K) :
    (∑ i, put (i+1) i (piece Z (flip (w i)))) = backward w Z := by
  ext x y
  simp only [Matrix.sum_apply, put, backward]
  rw [sum_eq_single y.1]
  · simp [eq_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

lemma cycle_plus (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1) (Z : Op K) (hZ : 0 ≤ Z) :
    0 ≤ base n Z + direction w z Z := by
  have hh : (∑ i : Fin n, put (i+1) (i+1) (marginal Z)) = base n Z :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => put i i (marginal Z))).trans (cycle_diagonal _ _)
  have he := sum_nonneg (s := univ) (fun i _ => Edge.single i (i+1) z hz hZ (w i))
  simp only [sum_add_distrib, ← Finset.smul_sum, hh, cycle_diagonal, cycle_forward, cycle_backward] at he
  have ha := (he.posSemidef.smul (by norm_num : (0:ℝ) ≤ 1/2)).nonneg
  rw [smul_add, ← two_smul ℝ, smul_smul, show (1/2:ℝ) * 2 = 1 by norm_num, one_smul] at ha
  exact ha

theorem cycle_relative (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1) (Z : Op K) (hZ : 0 ≤ Z) :
    0 ≤ base n Z + direction w z Z ∧ 0 ≤ base n Z - direction w z Z := by
  refine ⟨cycle_plus w z hz Z hZ, ?_⟩
  simpa only [direction, star_neg, neg_smul, ← neg_add, smul_neg, sub_eq_add_neg] using
    cycle_plus w (-z) (by rwa [norm_neg]) Z hZ

theorem cycle_trace (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (Z : Op K) :
    (direction w z Z).trace = 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h (i : Fin n) : i + 1 ≠ i := by simp; omega
  simp [trace, direction, forward, backward, h]

end
end Uniform
end QuantumCDS
end


-- Quantum/CycleSpectrum.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K]

lemma trace_base (n : ℕ) (Z : Op K) : (base n Z).trace = n * Z.trace := by
  rw [← trace_marginal, trace, Fintype.sum_prod_type]
  simp [base, trace]

variable {n : ℕ} [NeZero n]

lemma cycle_density (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {Z : Op K} (hZ : density Z) :
    density (cycle w z t Z) := by
  have hm : Relative (base n Z) (direction w z Z) := cycle_relative w z hz Z hZ.1.nonneg
  constructor
  · exact ((hm.shrink (cycle_base n Z hZ.1.nonneg) ht ht').posSemidef.smul
      (by positivity : 0 ≤ (n:ℝ)⁻¹))
  · rw [cycle, trace_smul, trace_sub, trace_smul, cycle_trace hn, smul_zero, sub_zero,
      trace_base, hZ.2, mul_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)]

variable [DecidableEq K]

lemma spectral_real (Z : Mat K) (b : ℝ) :
    boundedSpectrum Z b ↔ (Fintype.card K : ℝ) • Z ≤ (2:ℝ)^b • (1 : Mat K) := by
  have he (r : ℝ) (X : Mat K) : (r:ℂ) • X = r • X := by ext; simp [Complex.real_smul]
  rw [← sub_nonneg, ← he, ← he, Complex.ofReal_natCast]
  exact ⟨fun h => h.nonneg, fun h => h.posSemidef⟩

lemma base_bound (n : ℕ) {Z : Op K} {b : ℝ} (hb : boundedSpectrum Z b) :
    (Fintype.card (Q × K) : ℝ) • base n Z ≤ (2:ℝ)^(b+1) • (1 : Mat (Fin n × K)) := by
  have hm := cycle_base n _ (sub_nonneg.mpr ((spectral_real _ _).mp hb))
  rw [← sub_nonneg]
  convert hm using 1
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  by_cases hi : i = j <;> by_cases hx : x = y <;>
    simp [base, marginal, block, hi, hx, Complex.real_smul] <;> ring

lemma cycle_spectral (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {Z : Op K} {b : ℝ} (hZ : density Z)
    (hb : boundedSpectrum Z b) : boundedSpectrum (cycle w z t Z) (b+1) := by
  have hm : Relative (base n Z) (-direction w z Z) := by
    obtain ⟨hp,hm⟩ := cycle_relative w z hz Z hZ.1.nonneg
    simpa [Relative, sub_eq_add_neg, and_comm] using And.intro hp hm
  have he : base n Z - t • direction w z Z ≤ (2:ℝ) • base n Z := by
    rw [← sub_nonneg, two_smul, add_sub_sub_cancel, ← sub_neg_eq_add, ← smul_neg]
    exact hm.shrink (cycle_base n Z hZ.1.nonneg) ht ht'
  rw [spectral_real, cycle, smul_smul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_comm (n:ℝ), mul_inv_cancel_right₀ (by exact_mod_cast NeZero.ne n)]
  refine (smul_le_smul_of_nonneg_left he (by positivity : 0 ≤ (Fintype.card K : ℝ))).trans ?_
  rw [smul_smul, mul_comm]
  simpa [Q, Fintype.card_prod] using base_bound n hb

end
end Uniform
end QuantumCDS
end


-- Quantum/CycleNorm.lean

section

namespace QuantumCDS.Uniform.Edge

noncomputable section

open Matrix Choi Filter Finset

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]

variable [DecidableEq K] [DecidableEq I] [DecidableEq J]

lemma leg_norm (i : J) : ‖leg (K := K) i‖ ≤ 1 := by
  have he : (leg (K := K) i)ᴴ * leg (K := K) i = 1 := by
    ext x y
    simpa [Matrix.one_apply] using extract i i (1 : Mat (J × K)) x y
  have ha : ‖(leg (K := K) i)ᴴ * leg (K := K) i‖ ≤ 1 := by
    rw [he]
    simpa [Loss.D] using (Loss.D_norm (s := fun _ : K => 1) (by simp))
  rw [l2_opNorm_conjTranspose_mul_self] at ha
  nlinarith

lemma contract {A B : Matrix J I ℂ} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (Z : Mat I) :
    nuclear (A * Z * Bᴴ) ≤ nuclear Z := by
  rw [← Loss.polar_nuclear, ← Matrix.mul_assoc, trace_mul_comm _ Bᴴ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply re_trace_mul_le_nuclear
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ha)
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (Loss.polar_norm _))
  rwa [l2_opNorm_conjTranspose]

lemma block_nuclear (i j : J) (a b : Q) (Z : Op K) :
    nuclear (put i j (block Z a b)) ≤ nuclear Z := by
  have he : (leg (K := K) a)ᴴ * Z * ((leg (K := K) b)ᴴ)ᴴ = block Z a b := by
    rw [conjTranspose_conjTranspose]
    exact Matrix.ext (extract a b Z)
  rw [put_eq, ← he]
  exact (contract (leg_norm _) (leg_norm _) _).trans (contract
    (by rw [l2_opNorm_conjTranspose]; exact leg_norm _)
    (by rw [l2_opNorm_conjTranspose]; exact leg_norm _) _)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def weight (p : QubitPair) (s : Bool) : ℝ :=
  ∑ r : p.J × p.J × Q × Q, ‖p.coeff s r.1 r.2.1 r.2.2.1 r.2.2.2‖

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
lemma apply_eq (p : QubitPair) (s : Bool) (Z : Mat ((Q × A) × B)) :
    reindex (Equiv.prodAssoc p.J A B) (Equiv.prodAssoc p.J A B) (p.apply s Z) =
      ∑ r : p.J × p.J × Q × Q, p.coeff s r.1 r.2.1 r.2.2.1 r.2.2.2 •
        put r.1 r.2.1 (block (blocks Z) r.2.2.1 r.2.2.2) := by
  ext ⟨i,x,y⟩ ⟨j,u,v⟩
  simp [Matrix.sum_apply, Fintype.sum_prod_type, put, block, blocks,
    QubitPair.apply, reindex_apply]

lemma amplification (p : QubitPair) (s : Bool) (Z : Mat ((Q × A) × B)) :
    nuclear (p.apply s Z) ≤ weight p s * nuclear Z := by
  rw [← nuclear_reindex (Equiv.prodAssoc p.J A B), apply_eq, weight, sum_mul]
  refine (Estimate.nuclear_sum_le ..).trans (sum_le_sum fun r _ => ?_)
  rw [nuclear_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (block_nuclear ..).trans_eq (nuclear_reindex (Equiv.prodAssoc Q A B) Z)

end
end Edge
end Uniform
end QuantumCDS
end


-- Quantum/CyclePair.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Edge

variable {K A B : Type} {n : ℕ} [NeZero n]

def unitCoeff : Symbol → Q → Q → ℂ
  | none, a, b => if a = b then 1 else 0
  | some (r,s), a, b => if a = r then if b = s then 1 else 0 else 0

lemma unit_sum (s : Symbol) (Z : Op K) (x y : K) :
    (∑ a, ∑ b, unitCoeff s a b * Z (a,x) (b,y)) = piece Z s x y := by
  rcases s with _ | ⟨r,t⟩
  · simp [unitCoeff, piece, marginal_apply]
  · simp [unitCoeff, piece, block]

def maps (w : Fin n → Symbol) (z : ℂ) (t : ℝ) : QubitPair where
  J := Fin n
  coeff := fun s i j a b =>
    (n:ℂ)⁻¹ * ((if i = j then 1 else 0) * unitCoeff none a b -
      (if s then (t:ℂ) else 0) * ((1/2:ℂ) *
        (z * ((if i+1 = j then 1 else 0) * unitCoeff (w i) a b) +
          star z * ((if j+1 = i then 1 else 0) * unitCoeff (flip (w j)) a b))))

lemma maps_apply (w : Fin n → Symbol) (z : ℂ) (t : ℝ) (s : Bool)
    (Z : Mat ((Q × A) × B)) :
    (maps w z t).apply s Z =
      reindex (Equiv.prodAssoc (Fin n) A B).symm (Equiv.prodAssoc (Fin n) A B).symm
        (cycle w z (if s then t else 0) (blocks Z)) := by
  ext ⟨⟨i,x⟩,y⟩ ⟨⟨j,u⟩,v⟩
  change (∑ a, ∑ b, (maps w z t).coeff s i j a b * blocks Z (a,x,y) (b,u,v)) =
    cycle w z (if s then t else 0) (blocks Z) (i,x,y) (j,u,v)
  simp only [maps, mul_assoc, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, unit_sum, cycle, base, direction, forward, backward, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  cases s <;> simp [piece]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma maps_density (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) (s : Bool) {Z : Mat ((Q × A) × B)} (hZ : density Z) :
    density (cycle w z (if s then t else 0) (blocks Z)) :=
  cycle_density hn w z hz (by split <;> linarith) (by split <;> linarith)
    (hZ.relabel (Equiv.prodAssoc Q A B))

lemma maps_valid (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ L, 1 ≤ L ∧ (maps w z t).Valid L := by
  refine ⟨max 1 (max (weight (maps w z t) true) (weight (maps w z t) false)),
    le_max_left .., ?_, ?_, ?_⟩
  · intro s A B _ _ Z hZ
    classical
    rw [maps_apply]
    exact (maps_density hn w z hz t ht ht' s hZ).relabel _
  · intro s A B _ _ _ _ Z b hZ hb
    rw [maps_apply]
    refine boundedSpectrum.relabel ?_ (maps_density hn w z hz t ht ht' s hZ) _
    apply cycle_spectral w z hz (by split <;> linarith) (by split <;> linarith)
      (hZ.relabel (Equiv.prodAssoc Q A B))
    exact hb.relabel hZ _
  · intro s A B _ _ _ _ Z
    refine (amplification _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (nuclear_nonneg _))
    apply le_max_of_le_right
    cases s
    · exact le_max_right ..
    · exact le_max_left ..

end Edge

open Edge

theorem cycle_pair {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    Approx (fun x _ => deficit (cycle w z t x.state) - deficit (cycle w z 0 x.state)) := by
  obtain ⟨L,hL,hv⟩ := maps_valid hn w z hz t ht ht'
  convert approx_pair _ hL hv using 1
  funext x _
  rw [QubitPair.difference, maps_apply, maps_apply]
  have h (s : Bool) := (maps_density hn w z hz t ht ht' s x.hd).deficit_relabel
    (Equiv.prodAssoc (Fin n) x.A x.B).symm
  exact congrArg₂ (fun a b : ℝ => a - b) (h true).symm (h false).symm

end
end Uniform
end QuantumCDS
end


-- Quantum/CycleTrace.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

open scoped Fin.CommRing

variable {n : ℕ} [NeZero n] [DecidableEq K]

def hop (F : Fin n → Mat K) : Mat (Fin n × K) :=
  fun i j => if i.1 + 1 = j.1 then F i.1 i.2 j.2 else 0

def slot (X : Mat (Fin n × K)) (i j : Fin n) : Mat K := X.submatrix (i,·) (j,·)

omit [DecidableEq K] in
theorem hop_left (F : Fin n → Mat K) (X : Mat (Fin n × K)) (i j : Fin n) :
    slot (hop F * X) i j = F i * slot X (i+1) j := by
  ext a b
  simp [slot, submatrix_apply, Matrix.mul_apply, hop, Fintype.sum_prod_type, ite_mul]

omit [DecidableEq K] in
theorem hop_right (F : Fin n → Mat K) (X : Mat (Fin n × K)) (i j : Fin n) :
    slot (X * hop F) i (j+1) = slot X i j * F j := by
  ext a b
  simp [slot, submatrix_apply, Matrix.mul_apply, hop, Fintype.sum_prod_type, mul_ite]

theorem hop_cycle (F : Fin n → Mat K) (i : Fin n) :
    (slot ((hop F)^n) i i).trace = (slot ((hop F)^n) (i+1) (i+1)).trace := by
  have hn := NeZero.pos n
  let X := (hop F)^(n-1)
  have he : (hop F)^n = hop F * X := by
    unfold X
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have he' : (hop F)^n = X * hop F := by
    unfold X
    rw [← pow_succ, Nat.sub_add_cancel hn]
  conv_lhs => rw [he,hop_left]
  conv_rhs => rw [he',hop_right]
  exact trace_mul_comm _ _

theorem hop_from_zero (F : Fin n → Mat K) (m : ℕ) :
    slot ((hop F)^m) 0 (Nat.cast m : Fin n) = ((List.range m).map fun i : ℕ => F (Nat.cast i : Fin n)).prod := by
  induction m with
  | zero =>
    ext a b
    simp [slot, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, hop_right, ih, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

theorem hop_trace (F : Fin n → Mat K) :
    ((hop F)^n).trace = (n:ℂ) * (List.ofFn F).prod.trace := by
  have he (m : ℕ) : (slot ((hop F)^n) (Nat.cast m : Fin n) (Nat.cast m : Fin n)).trace =
      (slot ((hop F)^n) 0 0).trace := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ← hop_cycle, ih]
  have he' (i : Fin n) : (slot ((hop F)^n) i i).trace =
      (slot ((hop F)^n) 0 0).trace := by simpa using he i.val
  have hl : ((List.range n).map fun i : ℕ => F (Nat.cast i : Fin n)) = List.ofFn F := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      congr 1
      ext
      simp at hj
      simp [Fin.val_natCast, Nat.mod_eq_of_lt hj]
  have hx := hop_from_zero F n
  rw [hl,Fin.natCast_self] at hx
  calc
    _ = ∑ i, (slot ((hop F)^n) i i).trace := by
      rw [Matrix.trace,Fintype.sum_prod_type]
      rfl
    _ = _ := by
      simp only [he',hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end Uniform
end QuantumCDS
end


-- Quantum/CycleFourier.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable {N : ℕ} {ζ : ℂ}

theorem phase_norm (h : IsPrimitiveRoot ζ N) (hn : 0 < N) (j : ℕ) : ‖ζ^j‖ = 1 := by
  have he : ‖ζ‖^N = 1 := by rw [← norm_pow, h.pow_eq_one, norm_one]
  have hw : ‖ζ‖ = 1 := by
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by rwa [one_pow])
  rw [norm_pow,hw,one_pow]

private theorem phase_sum (h : IsPrimitiveRoot ζ N) {k : ℕ} (hk : k ≤ N) (hn : 0 < N) :
    (∑ j ∈ range N, (ζ^j)^k) =
      (if k = 0 then (N:ℂ) else 0) + (if k = N then (N:ℂ) else 0) := by
  by_cases hk0 : k = 0
  · simp [hk0, Ne.symm hn.ne']
  by_cases he : k = N
  · subst k
    have hu (j : ℕ) : (ζ^j)^N = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,h.pow_eq_one,one_pow]
    simp [hu,hn.ne']
  simp only [hk0,he,↓reduceIte,add_zero]
  have hz : ζ ^ k ≠ 1 := h.pow_ne_one_of_pos_of_lt hk0 (lt_of_le_of_ne hk he)
  apply (mul_left_injective₀ (sub_ne_zero.mpr hz))
  simp only [zero_mul]
  have hs : (∑ j ∈ range N, (ζ ^ j) ^ k) = ∑ j ∈ range N, (ζ^k)^j :=
    sum_congr rfl fun _ _ => by rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [hs,geom_sum_mul,← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow,sub_self]

variable [DecidableEq K]

def sym (z : ℂ) (A B : Mat K) := z • A + star z • B

private def harmonic (N : ℕ) (ζ : ℂ) (A B : Mat K) (m k : ℕ) :=
  ∑ j ∈ range N, ((ζ^j)^k : ℂ) • (sym (ζ^j) A B)^m

private theorem harmonic_step (h : IsPrimitiveRoot ζ N) (hn : 0 < N)
    (A B : Mat K) (m k : ℕ) :
    harmonic N ζ A B (m+1) (k+1) =
      harmonic N ζ A B m (k+2) * A + harmonic N ζ A B m k * B := by
  unfold harmonic
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hunit : ζ^j * star (ζ^j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm h hn, one_pow,
      Complex.ofReal_one]
  rw [pow_succ (sym _ _ _), sym, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    smul_add, smul_smul, smul_smul, ← pow_succ, pow_succ (ζ^j) k, mul_assoc, hunit,
    mul_one, Matrix.smul_mul, Matrix.smul_mul]

private theorem harmonic_eval (h : IsPrimitiveRoot ζ N) (hn : 0 < N)
    (A B : Mat K) (m k : ℕ) (hl : m ≤ k) (hu : k+m ≤ N) :
    harmonic N ζ A B m k = (if k+m = N then (N:ℂ) • A^m else 0) +
      (if k=m then (N:ℂ) • B^m else 0) := by
  induction m generalizing k with
  | zero =>
    simp only [harmonic,pow_zero,← sum_smul,phase_sum h (by omega : k ≤ N) hn,
      add_smul,ite_smul,zero_smul,Nat.add_zero,add_comm]
  | succ m ih =>
    obtain _|k := k
    · omega
    rw [harmonic_step h hn, ih (k+2) (by omega) (by omega), ih k (by omega) (by omega)]
    have hi : k+2 ≠ m := by omega
    have hj : k+m ≠ N := by omega
    have he : k+2+m = k+1+(m+1) := by omega
    simp only [hi,hj,he,Nat.succ.injEq,↓reduceIte,add_zero,zero_add,ite_mul,zero_mul,
      Matrix.smul_mul, ← pow_succ]

theorem fourier_trace {n : ℕ} (h : IsPrimitiveRoot ζ (2*n)) (hn : 0 < n) (A : Mat K) :
    (∑ j ∈ range (2*n), ((ζ^j)^n).re *
      (((1/2:ℝ) • sym (ζ^j) A Aᴴ)^n).trace.re) =
      ((1/2:ℝ)^n * (4*n)) * (A^n).trace.re := by
  have he := harmonic_eval h (by omega) A Aᴴ n n le_rfl (by omega)
  simp only [show n+n = 2*n by omega, ite_true, harmonic] at he
  have he' := congrArg (fun M : Mat K => M.trace.re) he
  have hi (j : ℕ) : ((ζ^j)^n).im = 0 := by
    have hs : ((ζ^j)^n)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm n, ← pow_mul, Nat.mul_comm j, pow_mul, h.pow_eq_one, one_pow]
    rcases sq_eq_one_iff.mp hs with hh|hh <;> simp [hh]
  simp only [trace_sum,trace_smul,trace_add, Complex.re_sum, smul_eq_mul, Complex.mul_re,
    hi, Complex.add_re, ← conjTranspose_pow, trace_conjTranspose, Complex.star_def,
    Complex.conj_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at he'
  simp only [smul_pow, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  conv_lhs => arg 2; ext j; rw [mul_left_comm]
  rw [← mul_sum, he']
  push_cast
  ring

end
end Uniform
end QuantumCDS
end


-- Quantum/PowerApprox.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

theorem Approx.sub {F G : Family} (hf : Approx F) (hg : Approx G) :
    Approx (fun x t => F x t - G x t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.mul (-1))

omit [Fintype I] in
theorem approx_sum_on {F : I → Family} (s : Finset I) (h : ∀ i ∈ s, Approx (F i)) :
    Approx (fun x t => ∑ i ∈ s, F i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem isolate {a b d e c ε : ℝ} (hc : 0 < c)
    (h1 : |a + c*b - d| ≤ c * ε / 2) (h2 : |d-e| ≤ c * ε / 2) :
    |b - c⁻¹*(e-a)| ≤ ε := by
  apply le_of_mul_le_mul_left _ hc
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, mul_sub, mul_inv_cancel_left₀ hc.ne']
  have hh := (abs_sub_le (a+c*b) d e).trans (add_le_add h1 h2)
  rw [show c*b - (e-a) = a+c*b-e by ring]
  exact hh.trans (by linarith)

theorem power_approx {J : Input → Type} [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
    {P M : ∀ x : Input, Mat (J x)} {B : ℝ} (hB : 0 < B) (hp : ∀ x, 0 ≤ P x)
    (hb : ∀ x, (P x).trace.re < B) (hm : ∀ x, Relative (P x) (M x))
    (htm : ∀ x, (M x).trace = 0)
    (hh : ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      Approx (fun x _ => deficit (P x - t • M x) - deficit (P x))) (m : ℕ) :
    Approx (fun x => avg (trMoment (P x) (M x) (m+1))) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
  apply approx_limit
  intro ε hε
  let t := min (1/2) (ε/(4*B*((m:ℝ)+1)))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := min_le_left _ _
  have ht'' : t * (4*B*((m:ℝ)+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc : 0 < coeff t m := by unfold coeff; positivity
  have hl : 2 * t^(m+2) * B ≤ coeff t m * ε / 2 := by
    calc
      _ = coeff t m * (t * (4*B*((m:ℝ)+1))) / 2 := by
        rw [coeff, show m+2 = m+1+1 from rfl, pow_succ t (m+1)]
        field_simp
        ring
      _ ≤ _ := by gcongr
  have hsum : Approx (fun x T =>
      ∑ k ∈ range m, coeff t k * avg (trMoment (P x) (M x) (k+1)) T) :=
    approx_sum_on (F := fun k x T => coeff t k * avg (trMoment (P x) (M x) (k+1)) T)
      _ (fun k hk => (ih k (mem_range.mp hk)).mul _)
  refine ⟨_, (((hh t ht ht').mul (Real.log 2)).sub hsum).mul (coeff t m)⁻¹, fun x => ?_⟩
  have hs := (hm x).shrink (hp x) ht.le (by linarith : t ≤ 1)
  have htr : (P x).trace = (P x - t • M x).trace := by
    rw [trace_sub, trace_smul, htm, smul_zero, sub_zero]
  have hlim := entropy_limit (hp x) hs htr
  have hclose := (Metric.tendsto_nhds.mp hlim) _ (show 0 < coeff t m * ε / 2 by positivity)
  have hbd := (avg_squareMass (hp x)).eventually (gt_mem_nhds (hb x))
  filter_upwards [eventually_ge_atTop (0:ℝ),hclose,hbd] with T hT h1 h2
  rw [Real.dist_eq] at h1
  refine isolate hc ?_ h1.le
  have he := global_expansion (hp x) (hm x) ht ht' hT m
  rw [sum_range_succ] at he
  exact he.trans ((mul_le_mul_of_nonneg_left h2.le (by positivity)).trans hl)

end
end Uniform
end QuantumCDS
end


-- Quantum/CycleWrap.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable {n : ℕ}

def repeatOp (n : ℕ) (X : Mat K) : Mat (Fin n × K) :=
  fun i j => if i.1 = j.1 then X i.2 j.2 else 0

theorem repeat_left (X : Mat K) (Y : Mat (Fin n × K)) (i j : Fin n) (a b : K) :
    (repeatOp n X * Y) (i,a) (j,b) = ∑ t, X a t * Y (i,t) (j,b) := by
  simp [repeatOp, Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

theorem repeat_right (X : Mat K) (Y : Mat (Fin n × K)) (i j : Fin n) (a b : K) :
    (Y * repeatOp n X) (i,a) (j,b) = ∑ t, Y (i,a) (j,t) * X t b := by
  simp [repeatOp, Matrix.mul_apply,Fintype.sum_prod_type,mul_ite]

variable [DecidableEq K]

def repeatHom (n : ℕ) : Mat K →⋆ₐ[ℝ] Mat (Fin n × K) where
  toFun := repeatOp n
  map_zero' := by ext i j; simp [repeatOp]
  map_one' := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j <;> simp [repeatOp, Matrix.one_apply,h]
  map_mul' X Y := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [repeat_left]
    by_cases h : i = j <;> simp [repeatOp, Matrix.mul_apply,h]
  map_add' X Y := by
    ext i j
    simp only [repeatOp,Matrix.add_apply]
    split <;> simp
  commutes' r := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one,repeatOp, Matrix.one_apply,h]
  map_star' X := by
    ext i j
    by_cases h : i.1 = j.1 <;> simp [repeatOp,h,Ne.symm]

theorem base_rad (n : ℕ) {Z : Op K} (hz : 0 ≤ Z) {u : ℝ} (hu : 0 < u) :
    rad (base n Z) u = repeatOp n (rad (marginal Z) u) := by
  have hc : Continuous (repeatOp n (K := K)) := by
    apply continuous_matrix
    intro i j
    simp only [repeatOp]
    split <;> fun_prop
  have hh := (marginal_nonneg hz).posSemidef.isHermitian.isSelfAdjoint
  exact ((repeatHom n).map_cfc _ _ (rfun_cont hu).continuousOn hc hh (hh.map _)).symm

variable [NeZero n]

omit [DecidableEq K] [Fintype K] in
theorem backward_eq (w : Fin n → Symbol) {Z : Op K} (hz : 0 ≤ Z) :
    backward w Z = (forward w Z)ᴴ := by
  ext i j
  simp only [backward,forward,conjTranspose_apply,piece_star hz.posSemidef.isHermitian]
  split <;> simp

theorem forward_rad (w : Fin n → Symbol) {Z : Op K} (hz : 0 ≤ Z)
    {u : ℝ} (hu : 0 < u) :
    wrap (base n Z) (forward w Z) u = hop (fun i => chunk Z u (w i)) := by
  rw [wrap,base_rad _ hz hu]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [repeat_right]
  simp only [repeat_left]
  by_cases h : i+1 = j <;> simp [forward,hop,h,chunk,wrap,Matrix.mul_apply]

theorem direction_rad (w : Fin n → Symbol) (z : ℂ) {Z : Op K} (hz : 0 ≤ Z)
    {u : ℝ} (hu : 0 < u) :
    wrap (base n Z) (direction w z Z) u =
      (1/2:ℝ) • sym z (hop (fun i => chunk Z u (w i))) (hop (fun i => chunk Z u (w i)))ᴴ := by
  have hr : (rad (base n Z) u)ᴴ = rad (base n Z) u := by
    rw [base_rad _ hz hu]
    exact (map_star (repeatHom n) _).symm.trans
      (congrArg (repeatHom n (K := K)) (rad_star (marginal_nonneg hz).posSemidef.isHermitian u))
  rw [← forward_rad w hz hu]
  simp only [direction, wrap, sym, backward_eq w hz, conjTranspose_mul,hr,
    Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_add, Matrix.add_mul,Matrix.mul_assoc]

theorem phase_extract (w : Fin n → Symbol) {Z : Op K} (hz : 0 ≤ Z)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*n)) {u : ℝ} (hu : 0 < u) :
    (∑ j ∈ range (2*n), ((ζ^j)^n).re *
      trMoment (base n Z) (direction w (ζ^j) Z) n u) =
      ((1/2:ℝ)^n * (4*n) * n) * (product Z u (List.ofFn w)).trace.re := by
  simp only [trMoment, direction_rad w _ hz hu]
  rw [fourier_trace hζ (NeZero.pos n),hop_trace]
  simp only [product,List.map_ofFn,Function.comp_def, Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,mul_assoc]

end
end Uniform
end QuantumCDS
end


-- Quantum/EntropyScale.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable [DecidableEq K] {P M : Mat K}

theorem diagonal_eigen_sum (hp : P.IsHermitian) (h : M.IsHermitian) (f : K → ℝ)
    (he : M = diagOf hp f) (g : ℝ → ℝ) :
    ∑ i, g (h.eigenvalues i) = ∑ i, g (f i) := by
  have hc : M.charpoly = (Loss.D f).charpoly := by
    have hu : hp.eigenvectorUnitary.valᴴ * hp.eigenvectorUnitary.val = 1 :=
      hp.eigenvectorUnitary.property.1
    rw [he,diagOf,charpoly_mul_comm,← Matrix.mul_assoc,hu,one_mul]
  have hr := h.roots_charpoly_eq_eigenvalues
  rw [hc,Loss.D,charpoly_diagonal,Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ => (m.map (fun x => g x.re)).sum) hr.symm
    simp only [Multiset.map_map,Function.comp_def,Complex.ofReal_re] at hh
    exact hh
  · exact prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

theorem entropy_scaled (hp : 0 ≤ P) {a : ℝ} (ha : 0 < a) :
    entropy (a • P) = a * entropy P - a * Real.logb 2 a * P.trace.re := by
  let h := hp.posSemidef.isHermitian
  let h' := (hp.posSemidef.smul ha.le).isHermitian
  have he : a • P = diagOf h (fun i => a * h.eigenvalues i) := by
    conv_lhs => rw [← diag_self h,diag_smul]
  rw [entropy,dif_pos h',entropy,dif_pos h,
    diagonal_eigen_sum h h' _ he (fun z => -(z * Real.logb 2 z)),trace_sum_eigs h,
    mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : h.eigenvalues i = 0
  · simp [hh]
  · rw [Real.logb_mul ha.ne' hh]
    ring

theorem deficit_scaled (hp : 0 ≤ P) (hm : 0 ≤ M) (he : P.trace = M.trace)
    {a : ℝ} (ha : 0 < a) :
    deficit (a • P) - deficit (a • M) = a * (deficit P - deficit M) := by
  rw [deficit,deficit,deficit,deficit, entropy_scaled hp ha,entropy_scaled hm ha, he]
  ring

end
end Uniform
end QuantumCDS
end


-- Quantum/Moments.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable {n : ℕ} [NeZero n]

theorem cycle_coefficient (hn : 3 ≤ n) (w : Fin n → Symbol) (z : ℂ) (hz : ‖z‖ = 1) :
    Approx (fun x => avg (trMoment (base n x.state) (direction w z x.state) n)) := by
  let P := fun x : Input => base n x.state
  let M := fun x : Input => direction w z x.state
  have hp (x : Input) : 0 ≤ P x := cycle_base _ _ x.nonneg
  have hm (x : Input) : Relative (P x) (M x) := cycle_relative w z hz _ x.nonneg
  have ht (x : Input) : (M x).trace = 0 := cycle_trace hn w z _
  have hb (x : Input) : (P x).trace.re < (n:ℝ)+1 := by
    have hu : (P x).trace = ∑ _ : Fin n, (marginal x.state).trace := by
      simp only [P, base, Matrix.trace, diag_apply, Fintype.sum_prod_type, ite_true]
    rw [hu]
    simp [trace_marginal, x.unit]
  have hpair (t : ℝ) (ht' : 0 < t) (ht'' : t ≤ 1/2) :
      Approx (fun x _ => deficit (P x - t • M x) - deficit (P x)) := by
    convert (cycle_pair hn w z hz t ht' ht'').mul (n:ℝ) using 1
    funext x _
    have hs : 0 ≤ P x - t • M x := (hm x).shrink (hp x) ht'.le (by linarith)
    have he : (P x - t • M x).trace = (P x).trace := by
      rw [trace_sub,trace_smul,ht x,smul_zero,sub_zero]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    change _ = (n:ℝ) * (deficit ((n:ℝ)⁻¹ • (P x - t • M x)) -
        deficit ((n:ℝ)⁻¹ • (P x - (0:ℝ) • M x)))
    rw [zero_smul,sub_zero,deficit_scaled hs (hp x) he (inv_pos.mpr hn'),
      mul_inv_cancel_left₀ hn'.ne']
  have hh := power_approx (J := fun x => Fin n × x.K) (P := P) (M := M)
    (by positivity : 0 < (n:ℝ)+1) hp hb hm ht hpair (n-1)
  rw [Nat.sub_add_cancel (NeZero.pos n)] at hh
  exact hh

theorem cycle_moment (hn : 3 ≤ n) (w : Fin n → Symbol) :
    Approx (moment (List.ofFn w)) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (2*n:ℕ))
  have hζ : IsPrimitiveRoot ζ (2*n) := Complex.isPrimitiveRoot_exp _ (by omega)
  let c := (1/2:ℝ)^n * (4*n) * n
  have hc : 0 < c := by unfold c; positivity
  let F (j : ℕ) (x : Input) := trMoment (base n x.state) (direction w (ζ^j) x.state) n
  let a (j : ℕ) := ((ζ^j)^n).re
  have h (j : ℕ) : Approx (fun x T => a j * avg (F j x) T) :=
    (cycle_coefficient hn w _ (phase_norm hζ (by omega) j)).mul _
  refine approx_of_eventuallyEq ?_ ((approx_sum (F := fun j x T => a j * avg (F j x) T)
    (range (2*n)) h).mul c⁻¹)
  intro x
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hf (j : ℕ) : Good (fun u => a j * F j x u) :=
    continuousOn_const.mul (trMoment_good (cycle_base n _ x.nonneg) _ n)
  have he := avg_eq hT (fun _ hu => phase_extract w x.nonneg hζ hu)
  change avg (fun u => ∑ j ∈ range (2*n), a j * F j x u) T =
    avg (fun u => c * (product x.state u (List.ofFn w)).trace.re) T at he
  rw [avg_sum _ hT hf, avg_mul] at he
  simp only [avg_mul] at he
  rw [he, inv_mul_cancel_left₀ hc.ne']
  rfl

theorem moments : MomentApproximation := by
  intro w hw
  have : NeZero w.length := ⟨by omega⟩
  simpa only [List.ofFn_get] using cycle_moment hw w.get

end
end Uniform
end QuantumCDS
end


-- Proofs.lean

section

namespace QuantumCDS

theorem representation : Representation :=
  Uniform.finish (Uniform.scale_approx Choi.polynomial_approximation Uniform.moments)

end QuantumCDS
end

open QuantumCDS

theorem solution : DecoderApproximation :=
  decoder_of_representation representation
