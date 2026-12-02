-- Prove2me | solution 1 for OAI.DefocusingNLS.exists_spectral_counting_boundary
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:03.048506+00:00
-- url     : https://prove2.me/submissions/a0ead031-1794-4aa5-a400-37e9e3faf999

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_2b.hex_a5.Def_OAIQ533NLSB004
import Definitions.hex_15.hex_a3.Def_OAIQ533NLSB005
import Theorems.hex_12.hex_bb.Thm_OAI_DefocusingNLS_BoundaryCertificate_certificate_first

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryCertificatePositivity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace DefocusingNLS.BoundaryCertificate

theorem row_zero_second_positive : positiveFirst16 (transformed 0 1 10 1) = true := by decide +kernel
theorem row_zero_third_positive : positiveFirst16 (transformed 0 10 1 0) = true := by decide +kernel

theorem row_one_second_positive : positiveFirst16 (transformed 1 1 10 1) = true := by decide +kernel
theorem row_one_third_positive : positiveFirst16 (transformed 1 10 1 0) = true := by decide +kernel

theorem row_two_second_positive : positiveFirst16 (transformed 2 1 10 1) = true := by decide +kernel
theorem row_two_third_positive : positiveFirst16 (transformed 2 10 1 0) = true := by decide +kernel

theorem row_three_second_positive : positiveFirst16 (transformed 3 1 10 1) = true := by decide +kernel
theorem row_three_third_positive : positiveFirst16 (transformed 3 10 1 0) = true := by decide +kernel

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ForwardConeTransport
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Forward transport of the homotopy cone -/

open Matrix Polynomial

namespace DefocusingNLS

/-- Avoiding the explicit forward/backward factors excludes a zero column,
without any assumption about the determinant of the two-channel problem. -/
theorem matchingHomotopyColumn_ne_zero_of_factors (M K : ℕ) (s q : ℂ) (ρ : ℝ)
    (h₁ : (ascPochhammer ℂ K).eval q ≠ 0)
    (h₂ : (ascPochhammer ℂ K).eval (q - M) ≠ 0) :
    matchingHomotopyColumn M K s ρ q ≠ 0 := by
  intro hz
  have h := forward_matchingHomotopyColumn M K s q ρ
  rw [hz, Matrix.mulVec_zero] at h
  have he := congrFun h 1
  change 0 = ((ascPochhammer ℂ K).eval q * (ascPochhammer ℂ K).eval (q - M)) * 1 at he
  rw [mul_one] at he
  exact (mul_ne_zero h₁ h₂) he.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A finite-dimensional criterion excluding matching zeros

Positivity of the sum of forward cone forms excludes two dependent nonzero
matching columns with nonpositive individual forms.
-/

open Matrix

namespace DefocusingNLS

theorem matchingColumnDeterminant_eq_zero_imp_smul (u v : Fin 2 → ℂ)
    (hu : u ≠ 0) (hdet : matchingColumnDeterminant u v = 0) :
    ∃ a : ℂ, v = a • u := by
  change u 0 * v 1 - u 1 * v 0 = 0 at hdet
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro hz
      apply hu
      ext i
      fin_cases i <;> simp [h₀, hz]
    have hv₀ : v 0 = 0 := by
      rw [h₀, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left h₁
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i <;> simp [h₀, hv₀, h₁]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [h₀]
    · change v 1 = (v 0 / u 0) * u 1
      field_simp [h₀]
      linear_combination hdet

/-- A positive sum of forward forms is incompatible with two dependent
nonzero columns having nonpositive individual forms. -/
theorem matchingColumnDeterminant_ne_zero_of_forward_forms (M : ℝ) (s₁ s₂ : ℂ)
    (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h₁ : matrixCone M s₁ T₁ u ≤ 0) (h₂ : matrixCone M s₂ T₂ v ≤ 0)
    (hpos : ∀ w : Fin 2 → ℂ, w ≠ 0 → 0 < matrixCone M s₁ T₁ w + matrixCone M s₂ T₂ w) :
    matchingColumnDeterminant u v ≠ 0 := by
  intro hdet
  obtain ⟨a, ha⟩ := matchingColumnDeterminant_eq_zero_imp_smul u v hu hdet
  have ha0 : a ≠ 0 := by intro hz; apply hv; simp [ha, hz]
  rw [ha, matrixCone_smul] at h₂
  have h₂' : matrixCone M s₂ T₂ u ≤ 0 := by
    by_contra hn
    have hp : 0 < Complex.normSq a * matrixCone M s₂ T₂ u :=
      mul_pos (Complex.normSq_pos.mpr ha0) (lt_of_not_ge hn)
    linarith
  exact (not_lt_of_ge (add_nonpos h₁ h₂')) (hpos u hu)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HermitianBoundaryForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positivity of the two-dimensional Hermitian boundary form -/

namespace DefocusingNLS

theorem hermitianPairForm_square (a d : ℝ) (c u v : ℂ) :
    a * hermitianPairForm a d c u v = Complex.normSq ((a : ℂ) * u + c * v) +
      (a * d - Complex.normSq c) * Complex.normSq v := by
  simp only [hermitianPairForm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The elementary two-dimensional positive-definiteness criterion. -/
theorem hermitianPairForm_pos (a d : ℝ) (c u v : ℂ) (ha : 0 < a)
    (hdet : 0 < a * d - Complex.normSq c) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < hermitianPairForm a d c u v := by
  by_cases hv : v = 0
  · have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    simpa only [hermitianPairForm, hv, mul_zero, Complex.zero_re, Complex.normSq_zero,
      zero_mul, add_zero] using mul_pos ha (Complex.normSq_pos.mpr hu)
  · have hpos : 0 < a * hermitianPairForm a d c u v := by
      rw [hermitianPairForm_square]
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
        (mul_pos hdet (Complex.normSq_pos.mpr hv))
    exact pos_of_mul_pos_right hpos ha.le

/-- A positive determinant prevents the leading coefficient from crossing zero.
A single positive value therefore determines the sign on the whole line. -/
theorem positive_leading_coefficient_of_det (a d : ℝ → ℝ) (c : ℝ → ℂ)
    (ha : Continuous a) (hdet : ∀ t, 0 < a t * d t - Complex.normSq (c t))
    (t₀ : ℝ) (h₀ : 0 < a t₀) : ∀ t, 0 < a t := by
  intro t
  by_contra ht
  have ht' : a t ≤ 0 := le_of_not_gt ht
  obtain ⟨x, hx⟩ := intermediate_value_univ t t₀ ha ⟨ht', h₀.le⟩
  have h := hdet x
  rw [hx, zero_mul, zero_sub] at h
  linarith [Complex.normSq_nonneg (c x)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ForwardHermitianForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Hermitian matrix represented by a finite forward cone -/

open Matrix

namespace DefocusingNLS

theorem hermitianPairForm_add (a₁ a₂ d₁ d₂ : ℝ) (c₁ c₂ u v : ℂ) :
    hermitianPairForm (a₁ + a₂) (d₁ + d₂) (c₁ + c₂) u v =
      hermitianPairForm a₁ d₁ c₁ u v + hermitianPairForm a₂ d₂ c₂ u v := by
  simp only [hermitianPairForm, add_mul, Complex.add_re]
  ring

/-- Positive leading entry and determinant of the summed Hermitian matrix
supply the positivity needed for exclusion of matching zeros. -/
theorem positive_sum_matrixCone (M : ℝ) (s₁ s₂ : ℂ)
    (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) (hs₁ : s₁.re = 0) (hs₂ : s₂.re = 0)
    (ha : 0 < (forwardFormEntry M s₁ T₁ 0 0).re + (forwardFormEntry M s₂ T₂ 0 0).re)
    (hdet : 0 <
      ((forwardFormEntry M s₁ T₁ 0 0).re + (forwardFormEntry M s₂ T₂ 0 0).re) *
      ((forwardFormEntry M s₁ T₁ 1 1).re + (forwardFormEntry M s₂ T₂ 1 1).re) -
      Complex.normSq (forwardFormEntry M s₁ T₁ 0 1 + forwardFormEntry M s₂ T₂ 0 1))
    (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    0 < matrixCone M s₁ T₁ w + matrixCone M s₂ T₂ w := by
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hw
    ext i
    fin_cases i <;> simp [hn.1, hn.2]
  have h := hermitianPairForm_pos _ _ _ (w 0) (w 1) ha hdet hw'
  rw [hermitianPairForm_add, forwardFormEntry_pairForm M s₁ T₁ hs₁,
    forwardFormEntry_pairForm M s₂ T₂ hs₂] at h
  have he : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
  rw [he] at h
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial structure of the finite forward matrix

Only the constant coefficient depends on the spectral shift. The leading
matrix is computed for every truncation depth, independently of parameters.
-/

open Polynomial Matrix

namespace DefocusingNLS

theorem boundaryLinear_degree (a : ℂ) : (boundaryLinear a).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le (Complex.I : ℂ) (X : Polynomial ℂ)).trans (by simp)

theorem boundaryForwardStep_degree (M : ℝ) (s a : ℂ) (i j : Fin 2) :
    (boundaryForwardStep M s a i j).natDegree ≤ 1 := by
  fin_cases i <;> fin_cases j
  · exact boundaryLinear_degree _
  · change (C s).natDegree ≤ 1
    simp
  · change (-boundaryLinear a).natDegree ≤ 1
    simpa only [natDegree_neg] using boundaryLinear_degree a
  · change (boundaryLinear a - C (M : ℂ) - C s).natDegree ≤ 1
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (by simp)
    exact (natDegree_sub_le _ _).trans (max_le (boundaryLinear_degree _) (by simp))

theorem boundaryForwardProduct_degree (M : ℝ) (s : ℂ) (a : ℕ → ℂ)
    (K : ℕ) (i j : Fin 2) : (boundaryForwardProduct M s a K i j).natDegree ≤ K := by
  induction K generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [boundaryForwardProduct]
  | succ K ih =>
    change (∑ k, boundaryForwardStep M s (a K) i k *
      boundaryForwardProduct M s a K k j).natDegree ≤ K + 1
    rw [Fin.sum_univ_two]
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le.trans (add_le_add (boundaryForwardStep_degree ..) (ih ..))).trans
        (by omega)
    · exact (natDegree_mul_le.trans (add_le_add (boundaryForwardStep_degree ..) (ih ..))).trans
        (by omega)

theorem boundaryLinear_mul_top (a : ℂ) (p : Polynomial ℂ) (K : ℕ)
    (hp : p.natDegree ≤ K) :
    (boundaryLinear a * p).coeff (K + 1) = Complex.I * p.coeff K := by
  have hz : p.coeff (K + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [boundaryLinear, add_mul, mul_assoc, coeff_X_mul, hz]

theorem boundaryForwardProduct_top (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ) :
    (boundaryForwardProduct M s a K 0 0).coeff K = Complex.I ^ K ∧
    (boundaryForwardProduct M s a K 0 1).coeff K = 0 ∧
    (boundaryForwardProduct M s a K 1 0).coeff K = -(K : ℂ) * Complex.I ^ K ∧
    (boundaryForwardProduct M s a K 1 1).coeff K = Complex.I ^ K := by
  induction K with
  | zero => simp [boundaryForwardProduct]
  | succ K ih =>
    have hz (i j : Fin 2) : (boundaryForwardProduct M s a K i j).coeff (K + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((boundaryForwardProduct_degree M s a K i j).trans_lt (by omega))
    have ht (i j : Fin 2) := boundaryLinear_mul_top (a K)
      (boundaryForwardProduct M s a K i j) K (boundaryForwardProduct_degree ..)
    simp only [boundaryForwardProduct, Matrix.mul_apply, Fin.sum_univ_two,
      boundaryForwardStep, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_mul, neg_mul, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, hz, mul_zero,
      add_zero, sub_zero, ht, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    push_cast
    simp only [pow_succ]
    constructor
    · ring
    constructor
    · trivial
    constructor <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHermitianPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Hermitian polynomial and its reflected boundary sum -/

open Polynomial Matrix

namespace DefocusingNLS

theorem coeff_sharpPolynomial (p : Polynomial ℂ) (n : ℕ) :
    (sharpPolynomial p).coeff n = star (p.coeff n) * (-1) ^ n := by
  rw [sharpPolynomial, comp_C_mul_X_coeff, coeff_conjugatePolynomial]

theorem sharpPolynomial_degree (p : Polynomial ℂ) :
    (sharpPolynomial p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sharpPolynomial, coeff_eq_zero_of_natDegree_lt hn, star_zero, zero_mul]

theorem hermitianPolynomial_degree (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (K : ℕ)
    (hT : ∀ i j, (T i j).natDegree ≤ K) (i j : Fin 2) :
    (hermitianPolynomial M s T i j).natDegree ≤ 2 * K := by
  have hp (a b c d : Fin 2) :
      (conjugatePolynomial (T a b) * T c d).natDegree ≤ 2 * K := by
    exact natDegree_mul_le.trans ((add_le_add
      ((conjugatePolynomial_degree _).trans (hT a b)) (hT c d)).trans (by omega))
  apply natDegree_add_le_of_degree_le
  · simpa only [mul_assoc] using
      (natDegree_C_mul_le (M : ℂ) (conjugatePolynomial (T 0 i) * T 0 j)).trans (hp ..)
  · exact (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le_of_le (hp 0 i 1 j) (hp 1 i 0 j)).trans (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

theorem hermitianPolynomial_top (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (K : ℕ)
    (hT : ∀ i j, (T i j).natDegree ≤ K) (i j : Fin 2) :
    (hermitianPolynomial M s T i j).coeff (2 * K) =
      forwardFormEntry M s (fun a b => (T a b).coeff K) i j := by
  have hc (a b c d : Fin 2) :
      (conjugatePolynomial (T a b) * T c d).coeff (2 * K) =
        star ((T a b).coeff K) * (T c d).coeff K := by
    rw [show 2 * K = K + K by omega, coeff_mul_add_eq_of_natDegree_le
      ((conjugatePolynomial_degree _).trans (hT a b)) (hT c d), coeff_conjugatePolynomial]
  simp only [hermitianPolynomial, mul_assoc, coeff_add, coeff_C_mul, coeff_sub, hc,
    forwardFormEntry]

theorem reflectedHermitianPolynomial_degree (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (K : ℕ)
    (hT : ∀ i j, (T i j).natDegree ≤ K) (i j : Fin 2) :
    (reflectedHermitianPolynomial M s T i j).natDegree ≤ 2 * K :=
  natDegree_add_le_of_degree_le (hermitianPolynomial_degree M s T K hT i j)
    ((sharpPolynomial_degree _).trans (hermitianPolynomial_degree M s T K hT i j))

theorem reflectedHermitianPolynomial_coefficient (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) (n : ℕ) :
    (reflectedHermitianPolynomial M s T i j).coeff n =
      (hermitianPolynomial M s T i j).coeff n +
        star ((hermitianPolynomial M s T i j).coeff n) * (-1) ^ n := by
  simp only [reflectedHermitianPolynomial, coeff_add, coeff_sharpPolynomial]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryCertificateSemantics
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Soundness of the boundary coefficient recipe -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem sharpPolynomial_cons (z : ℂ) (p : Polynomial ℂ) :
    sharpPolynomial (C z + X * p) = C (star z) - X * sharpPolynomial p := by
  simp only [sharpPolynomial, conjugatePolynomial, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_X, add_comp, mul_comp, C_comp, X_comp]
  simp only [map_neg, map_one, neg_one_mul, starRingEnd_apply]
  ring

theorem sharpAux_sound (b : Bool) {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) :
    EnclosesPolynomial (sharpAux b as) (if b then -sharpPolynomial p else sharpPolynomial p) := by
  induction as generalizing b p with
  | nil =>
    change p = 0 at hp
    subst p
    cases b <;> simp [sharpAux, EnclosesPolynomial, sharpPolynomial, conjugatePolynomial]
  | cons a as ih =>
    obtain ⟨z, q, hz, hq, rfl⟩ := hp
    cases b
    · refine ⟨star z, -sharpPolynomial q, conj_sound hz, ih true hq, ?_⟩
      change sharpPolynomial (C z + X * q) = C (star z) + X * (-sharpPolynomial q)
      rw [sharpPolynomial_cons]
      ring
    · refine ⟨-star z, sharpPolynomial q, neg_sound (conj_sound hz), ih false hq, ?_⟩
      change -sharpPolynomial (C z + X * q) = C (-star z) + X * sharpPolynomial q
      rw [sharpPolynomial_cons, map_neg]
      ring

theorem sharp_sound {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) : EnclosesPolynomial (sharp as) (sharpPolynomial p) :=
  sharpAux_sound false hp

theorem symmetrize_sound {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) :
    EnclosesPolynomial (symmetrize as) (p + sharpPolynomial p) :=
  addPolynomial_sound hp (sharp_sound hp)

theorem hermitian_sound (ell : ℕ) (s : ℂ)
    (hs : EnclosesPolynomial [coefficient 0 270506819 2] (C s))
    {x y z w : List GaussianEnclosure} {X Y Z W : Polynomial ℂ}
    (hx : EnclosesPolynomial x X) (hy : EnclosesPolynomial y Y)
    (hz : EnclosesPolynomial z Z) (hw : EnclosesPolynomial w W) :
    EnclosesPolynomial (hermitian ell x y z w)
      (C ((100000000 * (ell + 5) : ℤ) : ℂ) * conjugatePolynomial X * Z +
        C s * (conjugatePolynomial X * W - conjugatePolynomial Y * Z)) :=
  addPolynomial_sound
    (mulPolynomial_sound (mulPolynomial_sound (constant_sound _) (conjPolynomial_sound hx)) hz)
    (mulPolynomial_sound hs (subPolynomial_sound
      (mulPolynomial_sound (conjPolynomial_sound hx) hw)
      (mulPolynomial_sound (conjPolynomial_sound hy) hz)))

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureInputs
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Parameter-box inputs to the exact boundary enclosure -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem inputS_sound (Z : ℝ) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    EnclosesPolynomial [coefficient 0 270506819 2] (inputS Z) := by
  refine ⟨Complex.I * (100000000 * Z : ℝ), 0, ?_, rfl, by simp [inputS]⟩
  change ‖Complex.I * (100000000 * Z : ℝ) -
    ((⟨0, 270506819⟩ : GaussianInt) : ℂ)‖ ≤ 2
  have he : Complex.I * (100000000 * Z : ℝ) -
      ((⟨0, 270506819⟩ : GaussianInt) : ℂ) =
      ((100000000 * Z - 270506819 : ℝ) : ℂ) * Complex.I := by
    rw [GaussianInt.toComplex_def']
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  exact hZ

theorem inputT_sound (ell n : ℕ) (b : ℝ) (hb : |100000000 * b - 33477607| ≤ 2) :
    EnclosesPolynomial
      [coefficient (inputReal ell n) (-33477607) 2, coefficient 0 100000000 0]
      (inputT ell n b) := by
  refine ⟨(inputReal ell n : ℂ) - Complex.I * (100000000 * b : ℝ),
    C (Complex.I * (100000000 : ℝ)), ?_, ?_, rfl⟩
  · change ‖(inputReal ell n : ℂ) - Complex.I * (100000000 * b : ℝ) -
      ((⟨inputReal ell n, -33477607⟩ : GaussianInt) : ℂ)‖ ≤ 2
    have he : (inputReal ell n : ℂ) - Complex.I * (100000000 * b : ℝ) -
        ((⟨inputReal ell n, -33477607⟩ : GaussianInt) : ℂ) =
        ((100000000 * b - 33477607 : ℝ) : ℂ) * (-Complex.I) := by
      rw [GaussianInt.toComplex_def']
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I, mul_one]
    exact hb
  · refine ⟨Complex.I * (100000000 : ℝ), 0, ?_, rfl, by simp⟩
    norm_num [Encloses, coefficient, GaussianInt.toComplex_def', mul_comm]

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureState
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Soundness of the complete uncertain forward recurrence -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem step_sound (ell n : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    {xy : State} {pq : PolynomialState} (h : EnclosesState xy pq) :
    EnclosesState (step ell n xy)
      (polynomialStep (C ((100000000 * (ell + 5) : ℤ) : ℂ)) (inputS Z) (inputT ell n b) pq) := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := h
  have ht := inputT_sound ell n b hb
  have hs := inputS_sound Z hZ
  have hM := constant_sound (100000000 * (ell + 5))
  have hd := subPolynomial_sound ht hM
  have hx₀' := addPolynomial_sound (mulPolynomial_sound ht hx₀) (mulPolynomial_sound hs hy₀)
  have hx₁' := addPolynomial_sound (mulPolynomial_sound ht hx₁) (mulPolynomial_sound hs hy₁)
  exact ⟨hx₀', hx₁', subPolynomial_sound (mulPolynomial_sound hd hy₀) hx₀',
    subPolynomial_sound (mulPolynomial_sound hd hy₁) hx₁'⟩

/-- Every coefficient enclosure is valid for the same actual parameter pair. -/
theorem state_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (n : ℕ) : EnclosesState (state ell n) (polynomialState ell b Z n) := by
  induction n with
  | zero =>
    exact ⟨by simpa [state, polynomialState] using constant_sound 1,
      by simpa [state, polynomialState] using constant_sound 0,
      by simpa [state, polynomialState] using constant_sound 0,
      by simpa [state, polynomialState] using constant_sound 1⟩
  | succ n ih => exact step_sound ell n b Z hb hZ ih

attribute [local irreducible] state polynomialState

/-- The raw determinant enclosure bounds the coherent determinant before any
reality, parity or degree truncation is applied. -/
theorem determinant_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    let pq := polynomialState ell b Z 8
    let M := ((100000000 * (ell + 5) : ℤ) : ℂ)
    let s := Complex.I * (100000000 * Z : ℝ)
    let A := C M * conjugatePolynomial pq.1.1 * pq.1.1 +
      C s * (conjugatePolynomial pq.1.1 * pq.2.1 - conjugatePolynomial pq.2.1 * pq.1.1)
    let D := C M * conjugatePolynomial pq.1.2 * pq.1.2 +
      C s * (conjugatePolynomial pq.1.2 * pq.2.2 - conjugatePolynomial pq.2.2 * pq.1.2)
    let C' := C M * conjugatePolynomial pq.1.1 * pq.1.2 +
      C s * (conjugatePolynomial pq.1.1 * pq.2.2 - conjugatePolynomial pq.2.1 * pq.1.2)
    EnclosesPolynomial (determinant ell)
      ((A + sharpPolynomial A) * (D + sharpPolynomial D) -
        (C' + sharpPolynomial C') * conjugatePolynomial (C' + sharpPolynomial C')) := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := state_sound ell b Z hb hZ 8
  have hs := inputS_sound Z hZ
  have hA := symmetrize_sound (hermitian_sound ell _ hs hx₀ hy₀ hx₀ hy₀)
  have hD := symmetrize_sound (hermitian_sound ell _ hs hx₁ hy₁ hx₁ hy₁)
  have hC := symmetrize_sound (hermitian_sound ell _ hs hx₀ hy₀ hx₁ hy₁)
  exact subPolynomial_sound (mulPolynomial_sound hA hD)
    (mulPolynomial_sound hC (conjPolynomial_sound hC))

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomialDegree
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Structural cancellation in the boundary determinant

The proof holds for every coherent choice of constant terms. It never uses
cancellation observed at the certificate's central parameter values.
-/

open Polynomial Matrix

namespace DefocusingNLS

theorem boundaryForwardProduct_top_matrix (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ) :
    (fun i j => (boundaryForwardProduct M s a K i j).coeff K) = boundaryLeadingMatrix K := by
  have h := boundaryForwardProduct_top M s a K
  ext i j
  fin_cases i <;> fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem star_I_pow_mul (K : ℕ) : star (Complex.I ^ K) * Complex.I ^ K = 1 := by
  rw [star_pow, ← mul_pow]
  simp

theorem forwardFormEntry_boundaryLeadingMatrix (M : ℝ) (s : ℂ) (K : ℕ) (i j : Fin 2) :
    forwardFormEntry M s (boundaryLeadingMatrix K) i j =
      (!![(M : ℂ), s; -s, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have h := star_I_pow_mul K
  have hK : star (K : ℂ) = (K : ℂ) := by simp
  fin_cases i <;> fin_cases j
  · change (M : ℂ) * star (Complex.I ^ K) * Complex.I ^ K +
      s * (star (Complex.I ^ K) * (-(K : ℂ) * Complex.I ^ K) -
        star (-(K : ℂ) * Complex.I ^ K) * Complex.I ^ K) = M
    simp only [star_mul, star_neg, hK]
    linear_combination (M : ℂ) * h
  · change (M : ℂ) * star (Complex.I ^ K) * 0 +
      s * (star (Complex.I ^ K) * Complex.I ^ K -
        star (-(K : ℂ) * Complex.I ^ K) * 0) = s
    simp only [mul_zero, sub_zero, zero_add]
    rw [h, mul_one]
  · change (M : ℂ) * star (0 : ℂ) * Complex.I ^ K +
      s * (star (0 : ℂ) * (-(K : ℂ) * Complex.I ^ K) -
        star (Complex.I ^ K) * Complex.I ^ K) = -s
    simp only [star_zero, mul_zero, zero_mul, zero_add, zero_sub, h, mul_neg_one]
  · change (M : ℂ) * star (0 : ℂ) * 0 +
      s * (star (0 : ℂ) * Complex.I ^ K - star (Complex.I ^ K) * 0) = 0
    simp

theorem boundaryHermitian_top (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ) (i j : Fin 2) :
    (hermitianPolynomial M s (boundaryForwardProduct M s a K) i j).coeff (2 * K) =
      (!![(M : ℂ), s; -s, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [hermitianPolynomial_top M s _ K (boundaryForwardProduct_degree M s a K),
    boundaryForwardProduct_top_matrix, forwardFormEntry_boundaryLeadingMatrix]

theorem boundaryReflected_top (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ)
    (hs : s.re = 0) (i j : Fin 2) :
    (reflectedHermitianPolynomial M s (boundaryForwardProduct M s a K) i j).coeff (2 * K) =
      (!![((2 * M : ℝ) : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [reflectedHermitianPolynomial_coefficient, boundaryHermitian_top]
  have he : (-1 : ℂ) ^ (2 * K) = 1 := by rw [pow_mul]; simp
  have hM : star (M : ℂ) = (M : ℂ) := Complex.conj_ofReal M
  fin_cases i <;> fin_cases j <;>
    simp [he, hM, star_eq_neg_of_re_zero s hs]
  ring

theorem conjugatePolynomial_add (p q : Polynomial ℂ) :
    conjugatePolynomial (p + q) = conjugatePolynomial p + conjugatePolynomial q := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_sub (p q : Polynomial ℂ) :
    conjugatePolynomial (p - q) = conjugatePolynomial p - conjugatePolynomial q := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_mul (p q : Polynomial ℂ) :
    conjugatePolynomial (p * q) = conjugatePolynomial p * conjugatePolynomial q := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_C (z : ℂ) : conjugatePolynomial (C z) = C (star z) := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_conjugate (p : Polynomial ℂ) :
    conjugatePolynomial (conjugatePolynomial p) = p := by
  ext n
  simp only [coeff_conjugatePolynomial, star_star]

theorem hermitianPolynomial_conjugate (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (i j : Fin 2) :
    conjugatePolynomial (hermitianPolynomial M s T j i) = hermitianPolynomial M s T i j := by
  have hM : star (M : ℂ) = (M : ℂ) := Complex.conj_ofReal M
  simp only [hermitianPolynomial, conjugatePolynomial_add, conjugatePolynomial_mul,
    conjugatePolynomial_sub, conjugatePolynomial_C, conjugatePolynomial_conjugate,
    hM, star_eq_neg_of_re_zero s hs, map_neg]
  ring

theorem hermitianPolynomial_diagonal_coefficient (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (i : Fin 2) (n : ℕ) :
    star ((hermitianPolynomial M s T i i).coeff n) =
      (hermitianPolynomial M s T i i).coeff n := by
  have h := congrArg (fun p : Polynomial ℂ => p.coeff n)
    (hermitianPolynomial_conjugate M s T hs i i)
  simpa only [coeff_conjugatePolynomial] using h

theorem reflectedHermitianPolynomial_diagonal_odd (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (i : Fin 2) (n : ℕ)
    (hn : Odd n) : (reflectedHermitianPolynomial M s T i i).coeff n = 0 := by
  rw [reflectedHermitianPolynomial_coefficient,
    hermitianPolynomial_diagonal_coefficient M s T hs, hn.neg_one_pow]
  ring

theorem boundaryReflected_offDiagonal_degree (M : ℝ) (s : ℂ) (a : ℕ → ℂ)
    (K : ℕ) (hK : 0 < K) (hs : s.re = 0) :
    (reflectedHermitianPolynomial M s (boundaryForwardProduct M s a K) 0 1).natDegree ≤ 2 * K - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = 2 * K
  · subst n
    exact boundaryReflected_top M s a K hs 0 1
  · exact coeff_eq_zero_of_natDegree_lt
      ((reflectedHermitianPolynomial_degree M s _ K (boundaryForwardProduct_degree M s a K) 0 1).trans_lt
        (by omega))

theorem boundaryReflected_secondDiagonal_degree (M : ℝ) (s : ℂ) (a : ℕ → ℂ)
    (K : ℕ) (hK : 0 < K) (hs : s.re = 0) :
    (reflectedHermitianPolynomial M s (boundaryForwardProduct M s a K) 1 1).natDegree ≤ 2 * K - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = 2 * K
  · subst n
    exact boundaryReflected_top M s a K hs 1 1
  by_cases ho : n = 2 * K - 1
  · apply reflectedHermitianPolynomial_diagonal_odd M s _ hs 1 n
    exact ⟨K - 1, by omega⟩
  · exact coeff_eq_zero_of_natDegree_lt
      ((reflectedHermitianPolynomial_degree M s _ K (boundaryForwardProduct_degree M s a K) 1 1).trans_lt
        (by omega))

/-- The cancellation required by the finite certificate is uniform throughout
its parameter box: at depth eight the determinant has degree at most thirty. -/
theorem boundaryDeterminantPolynomial_degree (M : ℝ) (s : ℂ) (a : ℕ → ℂ)
    (K : ℕ) (hK : 0 < K) (hs : s.re = 0) :
    (boundaryDeterminantPolynomial M s a K).natDegree ≤ 4 * K - 2 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans ((add_le_add
      (reflectedHermitianPolynomial_degree M s _ K (boundaryForwardProduct_degree M s a K) 0 0)
      (boundaryReflected_secondDiagonal_degree M s a K hK hs)).trans (by omega))
  · exact natDegree_mul_le.trans ((add_le_add
      (boundaryReflected_offDiagonal_degree M s a K hK hs)
      ((conjugatePolynomial_degree _).trans
        (boundaryReflected_offDiagonal_degree M s a K hK hs))).trans (by omega))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomialParity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Reality and evenness of the coherent boundary determinant -/

open Polynomial

namespace DefocusingNLS

theorem coeff_reflectPolynomial (p : Polynomial ℂ) (n : ℕ) :
    (reflectPolynomial p).coeff n = p.coeff n * (-1) ^ n := by
  rw [reflectPolynomial, comp_C_mul_X_coeff]

theorem reflectPolynomial_add (p q : Polynomial ℂ) :
    reflectPolynomial (p + q) = reflectPolynomial p + reflectPolynomial q := by
  simp [reflectPolynomial]

theorem reflectPolynomial_sub (p q : Polynomial ℂ) :
    reflectPolynomial (p - q) = reflectPolynomial p - reflectPolynomial q := by
  simp [reflectPolynomial]

theorem reflectPolynomial_mul (p q : Polynomial ℂ) :
    reflectPolynomial (p * q) = reflectPolynomial p * reflectPolynomial q := by
  simp [reflectPolynomial]

theorem reflectPolynomial_reflect (p : Polynomial ℂ) :
    reflectPolynomial (reflectPolynomial p) = p := by
  ext n
  rw [coeff_reflectPolynomial, coeff_reflectPolynomial, mul_assoc, ← mul_pow]
  simp

theorem reflectPolynomial_conjugate (p : Polynomial ℂ) :
    reflectPolynomial (conjugatePolynomial p) = conjugatePolynomial (reflectPolynomial p) := by
  ext n
  simp only [coeff_reflectPolynomial, coeff_conjugatePolynomial, star_mul, star_pow]
  simp [mul_comm]

theorem sharpPolynomial_eq_reflect (p : Polynomial ℂ) :
    sharpPolynomial p = reflectPolynomial (conjugatePolynomial p) := rfl

theorem reflectedHermitian_reflect_conjugate (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) :
    reflectPolynomial (reflectedHermitianPolynomial M s T i j) =
      conjugatePolynomial (reflectedHermitianPolynomial M s T i j) := by
  unfold reflectedHermitianPolynomial
  rw [reflectPolynomial_add, conjugatePolynomial_add, sharpPolynomial_eq_reflect,
    reflectPolynomial_reflect, ← reflectPolynomial_conjugate,
    conjugatePolynomial_conjugate]
  exact add_comm _ _

theorem reflectedHermitian_conjugate_transpose (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (i j : Fin 2) :
    conjugatePolynomial (reflectedHermitianPolynomial M s T j i) =
      reflectedHermitianPolynomial M s T i j := by
  unfold reflectedHermitianPolynomial
  rw [conjugatePolynomial_add, sharpPolynomial_eq_reflect, ← reflectPolynomial_conjugate,
    conjugatePolynomial_conjugate, hermitianPolynomial_conjugate M s T hs]
  rw [sharpPolynomial_eq_reflect, hermitianPolynomial_conjugate M s T hs]

theorem boundaryDeterminantPolynomial_real (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ)
    (hs : s.re = 0) :
    conjugatePolynomial (boundaryDeterminantPolynomial M s a K) =
      boundaryDeterminantPolynomial M s a K := by
  unfold boundaryDeterminantPolynomial
  simp only [conjugatePolynomial_sub, conjugatePolynomial_mul,
    conjugatePolynomial_conjugate,
    reflectedHermitian_conjugate_transpose M s _ hs 0 0,
    reflectedHermitian_conjugate_transpose M s _ hs 1 1]
  ring

theorem boundaryDeterminantPolynomial_even (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ)
    (hs : s.re = 0) :
    reflectPolynomial (boundaryDeterminantPolynomial M s a K) =
      boundaryDeterminantPolynomial M s a K := by
  unfold boundaryDeterminantPolynomial
  simp only [reflectPolynomial_sub, reflectPolynomial_mul,
    reflectedHermitian_reflect_conjugate, reflectPolynomial_conjugate,
    reflectedHermitian_conjugate_transpose M s _ hs 0 0,
    reflectedHermitian_conjugate_transpose M s _ hs 1 1,
    conjugatePolynomial_conjugate]
  ring

theorem boundaryDeterminantPolynomial_coeff_im (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K n : ℕ)
    (hs : s.re = 0) : ((boundaryDeterminantPolynomial M s a K).coeff n).im = 0 := by
  have h := congrArg (fun p : Polynomial ℂ => (p.coeff n).im)
    (boundaryDeterminantPolynomial_real M s a K hs)
  simp only [coeff_conjugatePolynomial, Complex.star_def, Complex.conj_im] at h
  linarith

theorem boundaryDeterminantPolynomial_coeff_odd (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K n : ℕ)
    (hs : s.re = 0) (hn : Odd n) : (boundaryDeterminantPolynomial M s a K).coeff n = 0 := by
  have h := congrArg (fun p : Polynomial ℂ => p.coeff n)
    (boundaryDeterminantPolynomial_even M s a K hs)
  rw [coeff_reflectPolynomial, hn.neg_one_pow] at h
  linear_combination (-1 / 2 : ℂ) * h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureStateLink
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The coherent enclosure state is the polynomial forward matrix -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] polynomialState

theorem inputT_eq_comp (ell n : ℕ) (b : ℝ) :
    inputT ell n b = (boundaryLinear (scaledConstant ell n b)).comp variableScale := by
  have hc : C (Complex.I * (100000000 : ℝ)) =
      C Complex.I * C (100000000 : ℂ) := by norm_num [map_mul]
  simp only [inputT, boundaryLinear, scaledConstant, variableScale, add_comp,
    mul_comp, C_comp, X_comp, hc]
  ring

theorem boundaryForwardStep_scaled_comp (ell n : ℕ) (b Z : ℝ) (i j : Fin 2) :
    ((boundaryForwardStep (scaledMass ell) (scaledShift Z) (scaledConstant ell n b) i j).comp
      variableScale) =
      (!![inputT ell n b, inputS Z; -inputT ell n b,
        inputT ell n b - C ((100000000 * (ell + 5) : ℤ) : ℂ) - inputS Z] :
        Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [boundaryForwardStep, ← inputT_eq_comp, inputS, scaledShift, scaledMass]

/-- This identity connects the exact uncertain-coefficient recursion to the
parameter-uniform polynomial degree and parity theorems. -/
theorem polynomialState_matrix (ell : ℕ) (b Z : ℝ) (K : ℕ) (i j : Fin 2) :
    stateMatrix (polynomialState ell b Z K) i j =
      (boundaryForwardProduct (scaledMass ell) (scaledShift Z)
        (fun n => scaledConstant ell n b) K i j).comp variableScale := by
  induction K generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [polynomialState, stateMatrix, boundaryForwardProduct]
  | succ K ih =>
    rw [polynomialState, polynomialStep_matrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ih, boundaryForwardProduct,
      add_comp, mul_comp]
    rw [boundaryForwardStep_scaled_comp, boundaryForwardStep_scaled_comp]

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureDeterminant
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Structural identities for the determinant enclosed by the certificate -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

attribute [local irreducible] polynomialState state

theorem rawDeterminant_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    EnclosesPolynomial (determinant ell) (rawDeterminant ell b Z) := by
  convert determinant_sound ell b Z hb hZ using 1
  all_goals try with_reducible_and_instances rfl
  simp only [rawDeterminant, reflectedHermitianPolynomial, hermitianPolynomial,
    stateMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaledMass, scaledShift]
  norm_cast

theorem conjugatePolynomial_comp_scale (p : Polynomial ℂ) :
    conjugatePolynomial (p.comp variableScale) = (conjugatePolynomial p).comp variableScale := by
  have hc : (starRingEnd ℂ) (100000000 : ℂ) = 100000000 :=
    map_ofNat (starRingEnd ℂ) 100000000
  simp [conjugatePolynomial, variableScale, Polynomial.map_comp, hc]

theorem sharpPolynomial_comp_scale (p : Polynomial ℂ) :
    sharpPolynomial (p.comp variableScale) = (sharpPolynomial p).comp variableScale := by
  rw [sharpPolynomial, conjugatePolynomial_comp_scale, comp_assoc, sharpPolynomial, comp_assoc]
  congr 1
  simp only [variableScale, mul_comp, C_comp, X_comp]
  ring

theorem hermitianPolynomial_comp_scale (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) :
    hermitianPolynomial M s (fun a b => (T a b).comp variableScale) i j =
      (hermitianPolynomial M s T i j).comp variableScale := by
  simp only [hermitianPolynomial, conjugatePolynomial_comp_scale, add_comp, mul_comp,
    sub_comp, C_comp]

theorem reflectedHermitianPolynomial_comp_scale (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) :
    reflectedHermitianPolynomial M s (fun a b => (T a b).comp variableScale) i j =
      (reflectedHermitianPolynomial M s T i j).comp variableScale := by
  simp only [reflectedHermitianPolynomial, hermitianPolynomial_comp_scale,
    sharpPolynomial_comp_scale, add_comp]

theorem rawDeterminant_eq (ell : ℕ) (b Z : ℝ) :
    rawDeterminant ell b Z =
      (boundaryDeterminantPolynomial (scaledMass ell) (scaledShift Z)
        (fun n => scaledConstant ell n b) 8).comp variableScale := by
  have hT : stateMatrix (polynomialState ell b Z 8) =
      fun i j => (boundaryForwardProduct (scaledMass ell) (scaledShift Z)
        (fun n => scaledConstant ell n b) 8 i j).comp variableScale := by
    apply Matrix.ext
    intro i j
    exact polynomialState_matrix ell b Z 8 i j
  simp only [rawDeterminant, hT, reflectedHermitianPolynomial_comp_scale,
    conjugatePolynomial_comp_scale, boundaryDeterminantPolynomial, sub_comp, mul_comp]

theorem rawDeterminant_degree (ell : ℕ) (b Z : ℝ) : (rawDeterminant ell b Z).natDegree ≤ 30 := by
  rw [rawDeterminant_eq]
  have h := boundaryDeterminantPolynomial_degree (scaledMass ell) (scaledShift Z)
    (fun n => scaledConstant ell n b) 8 (by decide) (by simp [scaledShift])
  calc
    _ ≤ (boundaryDeterminantPolynomial (scaledMass ell) (scaledShift Z)
      (fun n => scaledConstant ell n b) 8).natDegree * variableScale.natDegree := natDegree_comp_le
    _ ≤ 30 := by simpa [variableScale] using h

theorem rawDeterminant_coeff_im (ell : ℕ) (b Z : ℝ) (n : ℕ) :
    ((rawDeterminant ell b Z).coeff n).im = 0 := by
  rw [rawDeterminant_eq]
  simp only [variableScale, comp_C_mul_X_coeff]
  have hn : ((100000000 : ℂ) ^ n).im = 0 := by
    have he : (100000000 : ℂ) = ((100000000 : ℝ) : ℂ) := by norm_num
    rw [he, ← Complex.ofReal_pow]
    rfl
  rw [Complex.mul_im]
  rw [boundaryDeterminantPolynomial_coeff_im (scaledMass ell) (scaledShift Z)
    (fun n => scaledConstant ell n b) 8 n (by simp [scaledShift]), hn]
  ring

theorem rawDeterminant_coeff_odd (ell : ℕ) (b Z : ℝ) (n : ℕ) (hn : Odd n) :
    (rawDeterminant ell b Z).coeff n = 0 := by
  rw [rawDeterminant_eq]
  simp only [variableScale, comp_C_mul_X_coeff]
  rw [boundaryDeterminantPolynomial_coeff_odd (scaledMass ell) (scaledShift Z)
    (fun n => scaledConstant ell n b) 8 n (by simp [scaledShift]) hn, zero_mul]

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHornerTransform
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sound homogeneous Horner transforms for the three certificate charts -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem chartNumerator_sound (U V : ℤ) :
    EnclosesPolynomial [coefficient U 0 0, coefficient V 0 0] (chartNumerator U V) := by
  refine ⟨(U : ℂ), C (V : ℂ), ?_, ?_, rfl⟩
  · simpa [constant] using coefficient_sound (constant_sound U) 0
  · exact constant_sound V

theorem chartDenominator_sound (J : ℤ) :
    EnclosesPolynomial [coefficient 1 0 0, coefficient J 0 0] (chartDenominator J) := by
  simpa [chartDenominator, chartNumerator] using chartNumerator_sound 1 J

theorem polynomialTransformAux_append (U V J : ℤ) (as bs : List ℂ)
    (qm : Polynomial ℂ × Polynomial ℂ) :
    polynomialTransformAux U V J (as ++ bs) qm =
      polynomialTransformAux U V J bs (polynomialTransformAux U V J as qm) := by
  induction as generalizing qm with
  | nil => rfl
  | cons a as ih => exact ih _

theorem polynomialTransformAux_second (U V J : ℤ) (as : List ℂ)
    (qm : Polynomial ℂ × Polynomial ℂ) :
    (polynomialTransformAux U V J as qm).2 = qm.2 * chartDenominator J ^ as.length := by
  induction as generalizing qm with
  | nil => simp [polynomialTransformAux]
  | cons a as ih =>
    rw [polynomialTransformAux, ih]
    simp only [List.length_cons, pow_succ]
    ring

theorem polynomialTransformAux_reverse (U V J : ℤ) (as : List ℂ) :
    (polynomialTransformAux U V J as.reverse (0, 1)).1 = homogeneousHorner U V J as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, polynomialTransformAux_append]
    simp only [polynomialTransformAux]
    rw [ih, polynomialTransformAux_second]
    simp only [one_mul, List.length_reverse, homogeneousHorner]
    ring

theorem transformAux_sound (U V J : ℤ) {as : List GaussianEnclosure} {zs : List ℂ}
    (has : List.Forall₂ (fun a z => a.Encloses z) as zs)
    {q m : EnclosurePolynomial} {Q M : Polynomial ℂ}
    (hq : EnclosesPolynomial q Q) (hm : EnclosesPolynomial m M) :
    EnclosesPolynomial (transformAux U V J as (q, m)).1
      (polynomialTransformAux U V J zs (Q, M)).1 ∧
    EnclosesPolynomial (transformAux U V J as (q, m)).2
      (polynomialTransformAux U V J zs (Q, M)).2 := by
  induction has generalizing q m Q M with
  | nil => exact ⟨hq, hm⟩
  | @cons a z as zs hz htail ih =>
    apply ih
    · exact addPolynomial_sound (mulPolynomial_sound hq (chartNumerator_sound U V))
        (mulPolynomial_sound hm ⟨z, 0, hz, rfl, by simp⟩)
    · exact mulPolynomial_sound hm (chartDenominator_sound J)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEvenCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Extracting the coherent determinant's even coefficients -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

attribute [local irreducible] rawDeterminant determinant state polynomialState

theorem evenCoefficients_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    List.Forall₂ (fun a z => a.Encloses z) (evenCoefficients ell) (evenValues ell b Z) := by
  rw [evenCoefficients, evenValues, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, List.forall₂_same]
  intro j _
  have h := realPart_sound (coefficient_sound (rawDeterminant_sound ell b Z hb hZ) (2 * j))
  have hr : (((rawDeterminant ell b Z).coeff (2 * j)).re : ℂ) =
      (rawDeterminant ell b Z).coeff (2 * j) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (rawDeterminant_coeff_im ell b Z (2 * j)).symm
  rw [hr] at h
  exact h

attribute [local irreducible] transformAux polynomialTransformAux evenCoefficients evenValues

/-- The actual homogeneous transform is enclosed by precisely the list whose
sixteen coefficient inequalities were checked in the kernel. -/
theorem transformed_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (U V J : ℤ) :
    EnclosesPolynomial (transformed ell U V J)
      (homogeneousHorner U V J (evenValues ell b Z)) := by
  have h := transformAux_sound U V J (q := constant 0) (m := constant 1) (Q := 0) (M := 1)
    (List.forall₂_reverse_iff.mpr (evenCoefficients_sound ell b Z hb hZ))
    (by simpa using constant_sound 0) (by simpa using constant_sound 1)
  rw [polynomialTransformAux_reverse] at h
  exact h.1

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPositiveEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positive evaluation from the exact coefficient checks -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem positiveFirst16_spec (as : EnclosurePolynomial) (h : positiveFirst16 as = true)
    (n : ℕ) (hn : n < 16) :
    (as[n]?.getD zero).error < (as[n]?.getD zero).center.re := by
  have hh : ∀ j, j < 16 → (as[j]?.getD zero).error < (as[j]?.getD zero).center.re := by
    simpa [positiveFirst16, coefficientPositive, List.all_eq_true] using h
  exact hh n hn

theorem positiveFirst16_coefficients (as : EnclosurePolynomial) (p : Polynomial ℂ)
    (h : positiveFirst16 as = true) (hp : EnclosesPolynomial as p)
    (n : ℕ) (hn : n < 16) : 0 < (p.coeff n).re :=
  realPart_pos (coefficient_sound hp n) (positiveFirst16_spec as h n hn)

theorem eval_re_eq_sum16 (p : Polynomial ℂ) (hp : p.natDegree ≤ 15) (w : ℝ) :
    (p.eval (w : ℂ)).re = ∑ n ∈ Finset.range 16, (p.coeff n).re * w ^ n := by
  conv_lhs => rw [p.as_sum_range' 16 (by omega)]
  simp only [eval_finsetSum, eval_monomial, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hr : ((w : ℂ) ^ n).re = w ^ n := by
    rw [← Complex.ofReal_pow]
    rfl
  have hi : ((w : ℂ) ^ n).im = 0 := by
    rw [← Complex.ofReal_pow]
    rfl
  rw [Complex.mul_re, hr, hi]
  ring

/-- Every nonnegative evaluation is positive, including the constant endpoint. -/
theorem positive_eval_of_positiveFirst16 (as : EnclosurePolynomial) (p : Polynomial ℂ)
    (h : positiveFirst16 as = true) (hp : EnclosesPolynomial as p)
    (hdeg : p.natDegree ≤ 15) (w : ℝ) (hw : 0 ≤ w) : 0 < (p.eval (w : ℂ)).re := by
  rw [eval_re_eq_sum16 p hdeg w]
  apply Finset.sum_pos'
  · intro n hn
    exact mul_nonneg (positiveFirst16_coefficients as p h hp n (Finset.mem_range.mp hn)).le
      (pow_nonneg hw n)
  · refine ⟨0, by simp, ?_⟩
    simpa using positiveFirst16_coefficients as p h hp 0 (by decide)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHornerEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Degree and rational-substitution identity for the chart transform -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate

theorem chartNumerator_degree (U V : ℤ) : (chartNumerator U V).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem chartDenominator_degree (J : ℤ) : (chartDenominator J).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem homogeneousHorner_cons_degree (U V J : ℤ) (a : ℂ) (as : List ℂ) :
    (homogeneousHorner U V J (a :: as)).natDegree ≤ as.length := by
  induction as generalizing a with
  | nil => simp [homogeneousHorner]
  | cons b as ih =>
    change (C a * chartDenominator J ^ (b :: as).length +
      chartNumerator U V * homogeneousHorner U V J (b :: as)).natDegree ≤ (b :: as).length
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_pow_le_of_le _ (chartDenominator_degree J)).trans (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    · exact natDegree_mul_le.trans ((add_le_add (chartNumerator_degree U V) (ih b)).trans (by simp; omega))

theorem homogeneousHorner_degree (U V J : ℤ) (as : List ℂ) :
    (homogeneousHorner U V J as).natDegree ≤ as.length - 1 := by
  cases as with
  | nil => simp [homogeneousHorner]
  | cons a as => simpa using homogeneousHorner_cons_degree U V J a as

theorem homogeneousHorner_eval (U V J : ℤ) (as : List ℂ) (x : ℂ)
    (hd : (chartDenominator J).eval x ≠ 0) :
    (homogeneousHorner U V J as).eval x =
      (chartDenominator J).eval x ^ (as.length - 1) *
        (coefficientPolynomial as).eval ((chartNumerator U V).eval x / (chartDenominator J).eval x) := by
  induction as with
  | nil => simp [homogeneousHorner, coefficientPolynomial]
  | cons a as ih =>
    cases as with
    | nil => simp [homogeneousHorner, coefficientPolynomial]
    | cons b as =>
      conv_lhs => rw [homogeneousHorner]
      simp only [eval_add, eval_mul, eval_C, eval_pow, List.length_cons]
      rw [ih]
      simp only [coefficientPolynomial, eval_add, eval_C, eval_mul, eval_X,
        List.length_cons, Nat.add_sub_cancel]
      field_simp [hd]
      ring

attribute [local irreducible] GaussianEnclosure.EnclosesPolynomial
  homogeneousHorner evenValues transformed

/-- Each of the three exact certificate charts is strictly positive on its
nonnegative parameter half-line, throughout the actual parameter box. -/
theorem homogeneousHorner_positive (ell : Fin 4) (b Z w : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (hw : 0 ≤ w) (U V J : ℤ)
    (hcert : positiveFirst16 (transformed ell U V J) = true) :
    0 < ((homogeneousHorner U V J (evenValues ell b Z)).eval (w : ℂ)).re := by
  apply positive_eval_of_positiveFirst16 _ _ hcert (transformed_sound ell b Z hb hZ U V J)
  · have hd := homogeneousHorner_degree U V J (evenValues ell b Z)
    simpa [evenValues] using hd
  · exact hw

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEvenPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recovering the raw determinant from its sixteen even coefficients -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] rawDeterminant determinant state polynomialState

theorem coefficientPolynomial_coeff (as : List ℂ) (n : ℕ) :
    (coefficientPolynomial as).coeff n = as[n]?.getD 0 := by
  induction as generalizing n with
  | nil => simp [coefficientPolynomial]
  | cons a as ih =>
    cases n with
    | zero => simp [coefficientPolynomial]
    | succ n => simp [coefficientPolynomial, coeff_X_mul, ih]

theorem coefficientPolynomial_evenValues (ell : ℕ) (b Z : ℝ) (n : ℕ) :
    (coefficientPolynomial (evenValues ell b Z)).coeff n =
      (rawDeterminant ell b Z).coeff (2 * n) := by
  rw [coefficientPolynomial_coeff]
  by_cases hn : n < 16
  · simp only [evenValues, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  · have hn' : (List.range 16)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp only [evenValues, List.getElem?_map, hn', Option.map_none, Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt ((rawDeterminant_degree ell b Z).trans_lt (by omega))).symm

theorem rawDeterminant_eq_expand_even (ell : ℕ) (b Z : ℝ) :
    expand ℂ 2 (coefficientPolynomial (evenValues ell b Z)) = rawDeterminant ell b Z := by
  ext n
  rw [coeff_expand (by decide : 0 < 2)]
  split_ifs with hd
  · rw [coefficientPolynomial_evenValues]
    congr 1
    omega
  · rcases Nat.even_or_odd n with he | ho
    · exact (hd he.two_dvd).elim
    · exact (rawDeterminant_coeff_odd ell b Z n ho).symm

theorem rawDeterminant_eval_square (ell : ℕ) (b Z v : ℝ) :
    (rawDeterminant ell b Z).eval (v : ℂ) =
      (coefficientPolynomial (evenValues ell b Z)).eval ((v ^ 2 : ℝ) : ℂ) := by
  rw [← rawDeterminant_eq_expand_even, expand_eval]
  norm_cast

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryChartCover
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The three positive half-line charts cover every squared frequency -/

namespace DefocusingNLS.BoundaryCertificate

theorem nonnegative_chart_cover (w : ℝ) (hw : 0 ≤ w) :
    (∃ t : ℝ, 0 ≤ t ∧ w = t / (1 + t)) ∨
    (∃ t : ℝ, 0 ≤ t ∧ w = (1 + 10 * t) / (1 + t)) ∨
    (∃ t : ℝ, 0 ≤ t ∧ w = 10 + t) := by
  by_cases h₁ : w < 1
  · left
    refine ⟨w / (1 - w), div_nonneg hw (by linarith), ?_⟩
    have hd : 1 - w ≠ 0 := by linarith
    have ht : 1 + w / (1 - w) ≠ 0 := by positivity
    field_simp
    ring
  · by_cases h₁₀ : w < 10
    · right; left
      refine ⟨(w - 1) / (10 - w), div_nonneg (by linarith) (by linarith), ?_⟩
      have hd : 10 - w ≠ 0 := by linarith
      have hq : 0 ≤ (w - 1) / (10 - w) := div_nonneg (by linarith) (by linarith)
      have ht : 1 + (w - 1) / (10 - w) ≠ 0 := by linarith
      field_simp
      ring
    · right; right
      exact ⟨w - 10, by linarith, by ring⟩

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryDeterminantPositivity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positivity of the coherent raw boundary determinant -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] GaussianEnclosure.EnclosesPolynomial
  rawDeterminant evenValues homogeneousHorner transformed

theorem certificate_second (ell : Fin 4) : positiveFirst16 (transformed ell 1 10 1) = true := by
  fin_cases ell
  · exact row_zero_second_positive
  · exact row_one_second_positive
  · exact row_two_second_positive
  · exact row_three_second_positive

theorem certificate_third (ell : Fin 4) : positiveFirst16 (transformed ell 10 1 0) = true := by
  fin_cases ell
  · exact row_zero_third_positive
  · exact row_one_third_positive
  · exact row_two_third_positive
  · exact row_three_third_positive

theorem chart_value_positive (ell : Fin 4) (b Z t : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (ht : 0 ≤ t) (U V J : ℤ) (hd : 0 < 1 + (J : ℝ) * t)
    (hcert : positiveFirst16 (transformed ell U V J) = true) :
    0 < ((coefficientPolynomial (evenValues ell b Z)).eval
      ((((U : ℝ) + (V : ℝ) * t) / (1 + (J : ℝ) * t) : ℝ) : ℂ)).re := by
  have hn : (chartNumerator U V).eval (t : ℂ) = ((((U : ℝ) + (V : ℝ) * t) : ℝ) : ℂ) := by
    simp [chartNumerator]
    ring
  have hden : (chartDenominator J).eval (t : ℂ) = (((1 + (J : ℝ) * t) : ℝ) : ℂ) := by
    simp [chartDenominator]
    ring
  have hden0 : (chartDenominator J).eval (t : ℂ) ≠ 0 := by
    rw [hden]
    exact Complex.ofReal_ne_zero.mpr hd.ne'
  have h := homogeneousHorner_positive ell b Z t hb hZ ht U V J hcert
  rw [homogeneousHorner_eval U V J _ _ hden0, hn, hden] at h
  have hlen : (evenValues ell b Z).length - 1 = 15 := by simp [evenValues]
  rw [hlen, ← Complex.ofReal_div, ← Complex.ofReal_pow] at h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  exact pos_of_mul_pos_right h (pow_nonneg hd.le 15)

/-- The entire parameter box, including repeated coherent occurrences of b,Z,
has strictly positive determinant at every real frequency. -/
theorem rawDeterminant_positive (ell : Fin 4) (b Z v : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    0 < ((rawDeterminant ell b Z).eval (v : ℂ)).re := by
  rw [rawDeterminant_eval_square]
  rcases nonnegative_chart_cover (v ^ 2) (sq_nonneg v) with h | h | h
  · obtain ⟨t, ht, he⟩ := h
    rw [he]
    simpa using chart_value_positive ell b Z t hb hZ ht 0 1 1
      (by norm_num <;> linarith) (certificate_first ell)
  · obtain ⟨t, ht, he⟩ := h
    rw [he]
    simpa using chart_value_positive ell b Z t hb hZ ht 1 10 1
      (by norm_num <;> linarith) (certificate_second ell)
  · obtain ⟨t, ht, he⟩ := h
    rw [he]
    simpa using chart_value_positive ell b Z t hb hZ ht 10 1 0
      (by norm_num) (certificate_third ell)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryDiagonalCertificate
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A positive first diagonal value for the boundary Hermitian matrix -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem firstDiagonal_zero_positive (ell : Fin 4) :
    ((firstDiagonal ell)[0]?.getD zero).error <
      ((firstDiagonal ell)[0]?.getD zero).center.re := by
  fin_cases ell <;> decide +kernel

attribute [local irreducible] state polynomialState

theorem rawFirstDiagonal_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    EnclosesPolynomial (firstDiagonal ell) (rawFirstDiagonal ell b Z) := by
  obtain ⟨hx₀, _, hy₀, _⟩ := state_sound ell b Z hb hZ 8
  have h := symmetrize_sound (hermitian_sound ell _ (inputS_sound Z hZ) hx₀ hy₀ hx₀ hy₀)
  convert h using 1 <;> first | (with_reducible_and_instances rfl) | (simp [firstDiagonal, rawFirstDiagonal, reflectedHermitianPolynomial, hermitianPolynomial, stateMatrix, scaledMass, scaledShift])

attribute [local irreducible] EnclosesPolynomial firstDiagonal rawFirstDiagonal

theorem rawFirstDiagonal_at_zero_pos (ell : Fin 4) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    0 < ((rawFirstDiagonal ell b Z).eval 0).re := by
  rw [← coeff_zero_eq_eval_zero]
  exact realPart_pos (coefficient_sound (rawFirstDiagonal_sound ell b Z hb hZ) 0)
    (firstDiagonal_zero_positive ell)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryFormEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Evaluation of the certified Hermitian polynomial -/

open Polynomial Matrix

namespace DefocusingNLS

theorem sharpPolynomial_eval_real (p : Polynomial ℂ) (v : ℝ) :
    (sharpPolynomial p).eval (v : ℂ) = star (p.eval ((-v : ℝ) : ℂ)) := by
  simp only [sharpPolynomial, eval_comp, eval_mul, eval_C, eval_X]
  simpa using conjugatePolynomial_eval_real p (-v)

theorem hermitianPolynomial_eval (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (v : ℝ) (i j : Fin 2) :
    (hermitianPolynomial M s T i j).eval (v : ℂ) =
      forwardFormEntry M s (fun a b => (T a b).eval (v : ℂ)) i j := by
  simp only [hermitianPolynomial, eval_add, eval_mul, eval_sub, eval_C,
    conjugatePolynomial_eval_real, forwardFormEntry]

theorem forwardFormEntry_conjugate (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    star (forwardFormEntry M s T i j) =
      forwardFormEntry M (star s) (fun a b => star (T a b)) i j := by
  simp only [forwardFormEntry, star_add, star_mul, star_sub,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- Reflection of the polynomial is exactly the second conjugate channel. -/
theorem reflectedHermitianPolynomial_eval (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (v : ℝ) (i j : Fin 2) :
    (reflectedHermitianPolynomial M s T i j).eval (v : ℂ) =
      forwardFormEntry M s (fun a b => (T a b).eval (v : ℂ)) i j +
      forwardFormEntry M (star s) (fun a b => star ((T a b).eval ((-v : ℝ) : ℂ))) i j := by
  rw [reflectedHermitianPolynomial, eval_add, sharpPolynomial_eval_real,
    hermitianPolynomial_eval, hermitianPolynomial_eval]
  exact congrArg (fun z => forwardFormEntry M s (fun a b => (T a b).eval (v : ℂ)) i j + z)
    (forwardFormEntry_conjugate M s (fun a b => (T a b).eval ((-v : ℝ) : ℂ)) i j)

theorem reflectedHermitianPolynomial_eval_diagonal (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (v : ℝ) (i : Fin 2) :
    (reflectedHermitianPolynomial M s T i i).eval (v : ℂ) =
      (((reflectedHermitianPolynomial M s T i i).eval (v : ℂ)).re : ℂ) := by
  have h := congrArg (fun p : Polynomial ℂ => p.eval (v : ℂ))
    (reflectedHermitian_conjugate_transpose M s T hs i i)
  rw [conjugatePolynomial_eval_real] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPositiveForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The certified boundary matrix is positive definite -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] polynomialState state

theorem rawBoundaryEntry_diagonal (ell : ℕ) (b Z v : ℝ) (i : Fin 2) :
    rawBoundaryEntry ell b Z v i i = ((rawBoundaryEntry ell b Z v i i).re : ℂ) :=
  reflectedHermitianPolynomial_eval_diagonal _ _ _ (by simp [scaledShift]) v i

theorem rawBoundaryEntry_continuous (ell : ℕ) (b Z : ℝ) (i j : Fin 2) :
    Continuous (fun v => rawBoundaryEntry ell b Z v i j) :=
  (reflectedHermitianPolynomial (scaledMass ell) (scaledShift Z)
    (stateMatrix (polynomialState ell b Z 8)) i j).continuous.comp Complex.continuous_ofReal

theorem rawBoundaryEntry_determinant (ell : ℕ) (b Z v : ℝ) :
    ((rawDeterminant ell b Z).eval (v : ℂ)).re =
      (rawBoundaryEntry ell b Z v 0 0).re * (rawBoundaryEntry ell b Z v 1 1).re -
        Complex.normSq (rawBoundaryEntry ell b Z v 0 1) := by
  simp only [rawDeterminant, eval_sub, eval_mul, conjugatePolynomial_eval_real]
  change (rawBoundaryEntry ell b Z v 0 0 * rawBoundaryEntry ell b Z v 1 1 -
    rawBoundaryEntry ell b Z v 0 1 * star (rawBoundaryEntry ell b Z v 0 1)).re = _
  rw [rawBoundaryEntry_diagonal ell b Z v 0, rawBoundaryEntry_diagonal ell b Z v 1]
  simp [Complex.mul_re, Complex.normSq_apply]

theorem rawBoundaryEntry_leading_pos (ell : Fin 4) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (v : ℝ) : 0 < (rawBoundaryEntry ell b Z v 0 0).re := by
  have hdet (t : ℝ) : 0 <
      (rawBoundaryEntry ell b Z t 0 0).re * (rawBoundaryEntry ell b Z t 1 1).re -
        Complex.normSq (rawBoundaryEntry ell b Z t 0 1) := by
    rw [← rawBoundaryEntry_determinant]
    exact rawDeterminant_positive ell b Z t hb hZ
  have hzero : 0 < (rawBoundaryEntry ell b Z 0 0 0).re := by
    simpa only [rawBoundaryEntry, rawFirstDiagonal, Complex.ofReal_zero] using
      rawFirstDiagonal_at_zero_pos ell b Z hb hZ
  exact positive_leading_coefficient_of_det
    (fun t => (rawBoundaryEntry ell b Z t 0 0).re)
    (fun t => (rawBoundaryEntry ell b Z t 1 1).re)
    (fun t => rawBoundaryEntry ell b Z t 0 1)
    (Complex.continuous_re.comp (rawBoundaryEntry_continuous ell b Z 0 0)) hdet 0 hzero v

/-- A direct positivity statement for the two actual evaluated forward forms. -/
theorem evaluated_boundary_cones_pos (ell : Fin 4) (b Z v : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    0 < matrixCone (scaledMass ell) (scaledShift Z)
      (fun i j => ((stateMatrix (polynomialState ell b Z 8)) i j).eval (v : ℂ)) w +
      matrixCone (scaledMass ell) (star (scaledShift Z))
      (fun i j => star (((stateMatrix (polynomialState ell b Z 8)) i j).eval
        ((-v : ℝ) : ℂ))) w := by
  have he (i j : Fin 2) : rawBoundaryEntry ell b Z v i j =
      forwardFormEntry (scaledMass ell) (scaledShift Z)
        (fun a c => ((stateMatrix (polynomialState ell b Z 8)) a c).eval (v : ℂ)) i j +
      forwardFormEntry (scaledMass ell) (star (scaledShift Z))
        (fun a c => star (((stateMatrix (polynomialState ell b Z 8)) a c).eval
          ((-v : ℝ) : ℂ))) i j :=
    reflectedHermitianPolynomial_eval _ _ _ v i j
  apply positive_sum_matrixCone _ _ _ _ _ (by simp [scaledShift])
    (by simp [scaledShift]) _ _ w hw
  · simpa only [he, Complex.add_re] using rawBoundaryEntry_leading_pos ell b Z hb hZ v
  · simpa only [rawBoundaryEntry_determinant, he, Complex.add_re] using
      rawDeterminant_positive ell b Z v hb hZ

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryForwardScaling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Removal of the integer scaling in the boundary certificate -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

theorem inputT_eval_scaled (ell n : ℕ) (b v : ℝ) :
    (inputT ell n b).eval (v : ℂ) =
      (100000000 : ℂ) * (boundaryQ ell b v + n) := by
  simp only [inputT, eval_add, eval_C, eval_mul, eval_X, boundaryQ, inputReal]
  push_cast
  ring

attribute [local irreducible] polynomialState

theorem polynomialState_eval_scaled (ell : ℕ) (b Z v : ℝ) (N : ℕ) (i j : Fin 2) :
    ((stateMatrix (polynomialState ell b Z N)) i j).eval (v : ℂ) =
      (100000000 : ℂ) ^ N * forwardProduct (ell + 5) (Complex.I * Z)
        (boundaryQ ell b v) N i j := by
  induction N generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [polynomialState, stateMatrix, forwardProduct]
  | succ N ih =>
    rw [polynomialState, polynomialStep_matrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eval_add, eval_mul, ih]
    have ht := inputT_eval_scaled ell N b v
    fin_cases i <;> fin_cases j <;>
      simp [forwardProduct, forwardMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        eval_sub, eval_neg, eval_C, inputS, ht, pow_succ] <;> ring

theorem forwardProduct_conjugate (M : ℝ) (s q : ℂ) (N : ℕ) (i j : Fin 2) :
    star (forwardProduct (M : ℂ) s q N i j) =
      forwardProduct (M : ℂ) (star s) (star q) N i j := by
  induction N generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [forwardProduct]
  | succ N ih =>
    simp only [forwardProduct, Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul, ih]
    have hs (a c : Fin 2) : star (forwardMatrix (M : ℂ) s (q + N) a c) =
        forwardMatrix (M : ℂ) (star s) (star q + N) a c := by
      fin_cases a <;> fin_cases c <;> simp [forwardMatrix]
    rw [hs, hs]
    ring

theorem boundaryQ_conjugate (ell : ℕ) (b v : ℝ) :
    star (boundaryQ ell b (-v)) = boundaryQ ell (-b) v := by
  simp only [boundaryQ, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring

theorem coneForm_scale_parameters (h M : ℝ) (s B C : ℂ) :
    coneForm (h * M) ((h : ℂ) * s) B C = h * coneForm M s B C := by
  simp only [coneForm, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem matrixCone_real_scaling (h a M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    matrixCone (h * M) ((h : ℂ) * s) ((a : ℂ) • T) w =
      h * a ^ 2 * matrixCone M s T w := by
  simp only [matrixCone, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [coneForm_scale, coneForm_scale_parameters]
  simp only [Complex.normSq_ofReal]
  ring

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryMatchingExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exclusion of matching zeros on the left counting boundary -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] polynomialState

theorem boundary_forward_cones_pos (ell : Fin 4) (b Z v : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    0 < matrixCone (ell + 5) (Complex.I * Z)
      (forwardProduct (ell + 5) (Complex.I * Z) (boundaryQ ell b v) 8) w +
      matrixCone (ell + 5) (-Complex.I * Z)
      (forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8) w := by
  have hp := evaluated_boundary_cones_pos ell b Z v hb hZ w hw
  have h₁ : (fun i j => ((stateMatrix (polynomialState ell b Z 8)) i j).eval (v : ℂ)) =
      (((100000000 : ℝ) ^ 8 : ℝ) : ℂ) •
        forwardProduct (ell + 5) (Complex.I * Z) (boundaryQ ell b v) 8 := by
    apply Matrix.ext
    intro i j
    change _ = (((100000000 : ℝ) ^ 8 : ℝ) : ℂ) *
      forwardProduct (ell + 5) (Complex.I * Z) (boundaryQ ell b v) 8 i j
    simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using
      polynomialState_eval_scaled ell b Z v 8 i j
  have h₂ : (fun i j => star (((stateMatrix (polynomialState ell b Z 8)) i j).eval
      ((-v : ℝ) : ℂ))) = (((100000000 : ℝ) ^ 8 : ℝ) : ℂ) •
        forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8 := by
    apply Matrix.ext
    intro i j
    change _ = (((100000000 : ℝ) ^ 8 : ℝ) : ℂ) *
      forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8 i j
    have hc := forwardProduct_conjugate (((ell : ℕ) : ℝ) + 5) (Complex.I * Z)
      (boundaryQ ell b (-v)) 8 i j
    push_cast at hc
    rw [polynomialState_eval_scaled, star_mul, hc, boundaryQ_conjugate]
    simp only [star_mul, star_pow, Complex.star_def, Complex.conj_ofNat,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [mul_comm (Z : ℂ) (-Complex.I)]
    exact mul_comm (forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8 i j)
      ((100000000 : ℂ) ^ 8)
  have hM : scaledMass ell = (100000000 : ℝ) * ((ell : ℝ) + 5) := by
    simp [scaledMass]
  have hs : scaledShift Z = (100000000 : ℂ) * (Complex.I * Z) := by
    simp [scaledShift]
    ring
  have hs' : star (scaledShift Z) = (100000000 : ℂ) * (-Complex.I * Z) := by
    rw [hs]
    simp
  have hscale (s : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
    matrixCone_real_scaling (100000000 : ℝ) ((100000000 : ℝ) ^ 8)
      ((ell : ℝ) + 5) s T w
  simp only [Complex.ofReal_ofNat] at hscale
  rw [h₁, h₂, hM, hs', hs, hscale, hscale] at hp
  have ha : 0 < (100000000 : ℝ) * ((100000000 : ℝ) ^ 8) ^ 2 := by positivity
  exact pos_of_mul_pos_right (by simpa only [mul_add] using hp) ha.le

theorem boundaryQ_add_nat_ne_zero (ell n : ℕ) (b v : ℝ) :
    boundaryQ ell b v + n ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [boundaryQ, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, mul_zero,
    sub_zero, Complex.zero_re] at hr
  have he : (16 : ℝ) * ell + 32 * n = 1 := by linarith
  have hi : (16 : ℤ) * ell + 32 * n = 1 := by exact_mod_cast he
  omega

theorem boundaryQ_sub_mass_add_nat_ne_zero (ell n : ℕ) (b v : ℝ) :
    boundaryQ ell b v - (ell + 5) + n ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [boundaryQ, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, zero_mul, mul_zero, sub_zero,
    Complex.zero_re] at hr
  norm_num at hr
  have he : (32 : ℝ) * n = 16 * ell + 161 := by linarith
  have hi : (32 : ℤ) * n = 16 * ell + 161 := by exact_mod_cast he
  omega

theorem boundaryQ_pochhammer_ne_zero (ell N : ℕ) (b v : ℝ) :
    (ascPochhammer ℂ N).eval (boundaryQ ell b v) ≠ 0 ∧
    (ascPochhammer ℂ N).eval (boundaryQ ell b v - (ell + 5)) ≠ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [ascPochhammer_succ_eval, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨ih.1, boundaryQ_add_nat_ne_zero ell N b v⟩,
      ⟨ih.2, boundaryQ_sub_mass_add_nat_ne_zero ell N b v⟩⟩

/-- No member of the actual tail homotopy has a matching zero on the left
counting boundary. The only assumptions are the certified parameter box and
the homotopy parameter interval. -/
theorem matchingHomotopy_left_boundary_ne_zero (ell : Fin 4) (b Z v ρ : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    matchingColumnDeterminant
      (matchingHomotopyColumn (ell + 5) 8 (Complex.I * Z) ρ (boundaryQ ell b v))
      (matchingHomotopyColumn (ell + 5) 8 (-Complex.I * Z) ρ (boundaryQ ell (-b) v)) ≠ 0 := by
  have hZ0 : Z ≠ 0 := by intro hz; rw [hz] at hZ; norm_num at hZ
  have hq (b' : ℝ) : (boundaryQ ell b' v).re = -(1 / 32 : ℝ) + (ell : ℝ) / 2 := by
    simp [boundaryQ]
    ring
  apply matchingColumnDeterminant_ne_zero_of_forward_forms (ell + 5)
    (Complex.I * Z) (-Complex.I * Z)
    (forwardProduct (ell + 5) (Complex.I * Z) (boundaryQ ell b v) 8)
    (forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8)
  · exact matchingHomotopyColumn_ne_zero_of_factors _ _ _ _ _
      (boundaryQ_pochhammer_ne_zero ell 8 b v).1
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using (boundaryQ_pochhammer_ne_zero ell 8 b v).2)
  · exact matchingHomotopyColumn_ne_zero_of_factors _ _ _ _ _
      (boundaryQ_pochhammer_ne_zero ell 8 (-b) v).1
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using (boundaryQ_pochhammer_ne_zero ell 8 (-b) v).2)
  · exact forward_matchingHomotopyColumn_cone (-(1 / 32)) ell 8 _ _ ρ (by rfl) (by decide)
      (hq b) (by simp) (by simpa using hZ0) hρ hρ1
  · exact forward_matchingHomotopyColumn_cone (-(1 / 32)) ell 8 _ _ ρ (by rfl) (by decide)
      (hq (-b)) (by simp) (by simpa using hZ0) hρ hρ1
  · exact boundary_forward_cones_pos ell b Z v hb hZ

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_NormalizedForwardJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Forward jets and their Pochhammer divisors -/

open Matrix Polynomial

namespace DefocusingNLS

theorem normalizedForwardJet_eq (M s q : ℂ) (w : Fin 2 → ℂ) (n : ℕ) :
    normalizedForwardJet M s q w n =
      ((ascPochhammer ℂ n).eval (q - M))⁻¹ • (forwardProduct M s q n *ᵥ w) := by
  induction n with
  | zero => simp [normalizedForwardJet, forwardProduct]
  | succ n ih =>
    rw [normalizedForwardJet, ih, Matrix.mulVec_smul, smul_smul,
      forwardProduct, ← Matrix.mulVec_mulVec, ascPochhammer_succ_eval, _root_.mul_inv_rev]
    congr 1
    congr 1
    ring

theorem normalizedForwardJet_succ_first (M s q : ℂ) (w : Fin 2 → ℂ) (n : ℕ) :
    normalizedForwardJet M s q w (n + 1) 0 =
      ((q + n) * normalizedForwardJet M s q w n 0 +
        s * normalizedForwardJet M s q w n 1) / (q + n - M) := by
  simp [normalizedForwardJet, forwardMatrix, dotProduct, Fin.sum_univ_two,
    div_eq_mul_inv, mul_comm]

theorem normalizedForwardJet_succ_second (M s q : ℂ) (w : Fin 2 → ℂ) (n : ℕ)
    (hd : q + n - M ≠ 0) :
    normalizedForwardJet M s q w (n + 1) 1 = normalizedForwardJet M s q w n 1 -
      normalizedForwardJet M s q w (n + 1) 0 := by
  rw [normalizedForwardJet_succ_first]
  conv_lhs => rw [normalizedForwardJet]
  simp [forwardMatrix, dotProduct, Fin.sum_univ_two]

  field_simp [hd]
  ring

theorem normalizedForwardJet_increment (M : ℝ) (s q : ℂ) (w : Fin 2 → ℂ) (n : ℕ)
    (hs : s.re = 0) (hd : q + n - (M : ℂ) ≠ 0) :
    coneForm M s (normalizedForwardJet M s q w (n + 1) 0)
      (normalizedForwardJet M s q w (n + 1) 1) -
      coneForm M s (normalizedForwardJet M s q w n 0)
        (normalizedForwardJet M s q w n 1) =
      ((q + n).re - M / 2) * Complex.normSq
        (normalizedForwardJet M s q w n 0 - normalizedForwardJet M s q w (n + 1) 0) := by
  let B := normalizedForwardJet M s q w n 0
  let C := normalizedForwardJet M s q w n 1
  let B' := normalizedForwardJet M s q w (n + 1) 0
  have hB : B' = ((q + n) * B + s * C) / (q + n - M) :=
    normalizedForwardJet_succ_first M s q w n
  have hrec : (q + n) * (B - B') = -(M : ℂ) * (B - (B - B')) - s * C := by
    rw [hB]
    field_simp [hd]
    ring
  have h := coneForm_increment M s (q + n) B C (B - B') hs hrec
  simpa only [sub_sub_cancel, B, C, B', ← normalizedForwardJet_succ_second M s q w n hd] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ForwardConeMonotonicity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positive forward cone growth to the right of the counting region -/

namespace DefocusingNLS

theorem normalizedForwardJet_cone_monotone (M : ℝ) (s q : ℂ) (w : Fin 2 → ℂ)
    (hs : s.re = 0) (hq : M / 2 ≤ q.re)
    (hd : ∀ n : ℕ, q + n - (M : ℂ) ≠ 0) :
    Monotone (fun n => coneForm M s (normalizedForwardJet M s q w n 0)
      (normalizedForwardJet M s q w n 1)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := normalizedForwardJet_increment M s q w n hs (hd n)
  have hnonneg : 0 ≤ ((q + n).re - M / 2) * Complex.normSq
      (normalizedForwardJet M s q w n 0 - normalizedForwardJet M s q w (n + 1) 0) := by
    apply mul_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

theorem normalizedForwardJet_first_strict (M : ℝ) (s q : ℂ) (w : Fin 2 → ℂ)
    (hs : s.re = 0) (hq : M / 2 < q.re) (hd : q - (M : ℂ) ≠ 0)
    (hs0 : s ≠ 0) (hw0 : w 0 = 0) (hw1 : w 1 ≠ 0) :
    coneForm M s (w 0) (w 1) <
      coneForm M s (normalizedForwardJet M s q w 1 0)
        (normalizedForwardJet M s q w 1 1) := by
  have hfirst : normalizedForwardJet M s q w 1 0 ≠ 0 := by
    rw [normalizedForwardJet_succ_first _ _ _ _ 0]
    simpa [normalizedForwardJet, hw0] using div_ne_zero (mul_ne_zero hs0 hw1) hd
  have h := normalizedForwardJet_increment M s q w 0 hs (by simpa using hd)
  simp only [Nat.cast_zero, add_zero] at h
  change coneForm M s (normalizedForwardJet M s q w 1 0)
      (normalizedForwardJet M s q w 1 1) - coneForm M s (w 0) (w 1) =
      (q.re - M / 2) * Complex.normSq (w 0 - normalizedForwardJet M s q w 1 0) at h
  rw [hw0, zero_sub, Complex.normSq_neg] at h
  rw [hw0]

  have hp := mul_pos (sub_pos.mpr hq) (Complex.normSq_pos.mpr hfirst)
  linarith

/-- Opposite initial cross terms cancel. Strict growth in one channel covers
initial vectors whose first coordinate vanishes. -/
theorem normalizedForwardJet_sum_cone_pos (M : ℝ) (s q₁ q₂ : ℂ)
    (w : Fin 2 → ℂ) (N : ℕ) (hM : 0 < M) (hs : s.re = 0) (hs0 : s ≠ 0)
    (hq₁ : M / 2 < q₁.re) (hq₂ : M / 2 < q₂.re)
    (hd₁ : ∀ n : ℕ, q₁ + n - (M : ℂ) ≠ 0)
    (hd₂ : ∀ n : ℕ, q₂ + n - (M : ℂ) ≠ 0) (hN : 1 ≤ N) (hw : w ≠ 0) :
    0 < coneForm M s (normalizedForwardJet M s q₁ w N 0)
        (normalizedForwardJet M s q₁ w N 1) +
      coneForm M (-s) (normalizedForwardJet M (-s) q₂ w N 0)
        (normalizedForwardJet M (-s) q₂ w N 1) := by
  have hm₁ := normalizedForwardJet_cone_monotone M s q₁ w hs hq₁.le hd₁
  have hm₂ := normalizedForwardJet_cone_monotone M (-s) q₂ w (by simpa using hs) hq₂.le hd₂
  have hsum : coneForm M s (w 0) (w 1) + coneForm M (-s) (w 0) (w 1) =
      M * Complex.normSq (w 0) := by
    simp [coneForm]
    ring
  have h₂ := hm₂ (Nat.zero_le N)
  change coneForm M (-s) (w 0) (w 1) ≤ _ at h₂
  by_cases hw0 : w 0 = 0
  · have hw1 : w 1 ≠ 0 := by
      intro hz
      apply hw
      funext i
      fin_cases i <;> simp [hw0, hz]
    have hstrict := normalizedForwardJet_first_strict M s q₁ w hs hq₁
      (by simpa using hd₁ 0) hs0 hw0 hw1
    have h₁ := hm₁ hN
    rw [hw0, Complex.normSq_zero, mul_zero] at hsum
    rw [hw0] at hstrict h₂
    linarith
  · have h₁ := hm₁ (Nat.zero_le N)
    change coneForm M s (w 0) (w 1) ≤ _ at h₁
    have hp := mul_pos hM (Complex.normSq_pos.mpr hw0)
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalCompactification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The forward recurrence at inverse imaginary frequency zero -/

open Matrix

namespace DefocusingNLS

theorem horizontalDifference_zero (ell n : ℕ) (h σ b Z : ℝ) (B C : ℂ) :
    horizontalDifference ell n h σ b Z 0 B C = -(h : ℂ) * Z * C := by
  simp only [horizontalDifference, Complex.ofReal_zero, zero_mul, zero_add, add_zero]
  apply (div_eq_iff Complex.I_ne_zero).mpr
  calc
    -((h : ℂ) * Complex.I * Z * C) =
      (-(h : ℂ) * Z * C) * Complex.I := by ring

theorem horizontalState_zero (ell n : ℕ) (h σ b Z : ℝ) (B C : ℂ) :
    horizontalState ell h σ b Z 0 B C n = (B + n * (h : ℂ) * Z * C, C) := by
  induction n with
  | zero => simp [horizontalState]
  | succ n ih =>
    rw [horizontalState, ih, horizontalDifference_zero]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    congr 1
    push_cast
    ring

theorem horizontalIncrementSum_zero (ell N : ℕ) (h σ b Z : ℝ) (B C : ℂ) :
    horizontalIncrementSum ell h σ b Z 0 B C N =
      ((N : ℝ) * σ + (N : ℝ) * (N - 1 : ℝ) / 2 - (N : ℝ) * (5 / 2)) *
        (h ^ 2 * Z ^ 2 * Complex.normSq C) := by
  simp only [horizontalIncrementSum, horizontalState_zero, horizontalDifference_zero]
  have hn : Complex.normSq (-(h : ℂ) * Z * C) = h ^ 2 * Z ^ 2 * Complex.normSq C := by
    simp [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, pow_two]
  simp only [hn]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The horizontal limiting form is uniformly positive in the counting strip.
No asymptotic assumption is used: this is the exact value at inverse frequency zero. -/
theorem horizontal_limiting_form_pos (ell : ℕ) (σ b Z : ℝ) (B C : ℂ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hZ : Z ≠ 0) (hBC : B ≠ 0 ∨ C ≠ 0) :
    0 < ((ell : ℝ) + 5) * Complex.normSq B +
      horizontalIncrementSum ell 1 σ b Z 0 B C 8 +
      horizontalIncrementSum ell (-1) σ b Z 0 B C 8 := by
  rw [horizontalIncrementSum_zero, horizontalIncrementSum_zero]
  norm_num
  have hM : 0 < (ell : ℝ) + 5 := by positivity
  have hcoef : 0 < 8 * σ + 8 := by linarith
  have hZ2 : 0 < Z ^ 2 := sq_pos_of_ne_zero hZ
  rcases hBC with hB | hC
  · have hp := mul_pos hM (Complex.normSq_pos.mpr hB)
    have hn : 0 ≤ (8 * σ + 8) * (Z ^ 2 * Complex.normSq C) :=
      mul_nonneg hcoef.le (mul_nonneg hZ2.le (Complex.normSq_nonneg C))
    nlinarith
  · have hp := mul_pos hcoef (mul_pos hZ2 (Complex.normSq_pos.mpr hC))
    have hn := mul_nonneg hM.le (Complex.normSq_nonneg B)
    nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of the compactified finite recurrence -/

open Filter Topology

namespace DefocusingNLS

theorem continuousAt_horizontalStateAt (ell : ℕ) (h : ℝ) (n : ℕ)
    (p : HorizontalParameters) : ContinuousAt (horizontalStateAt ell h n) (0, p) := by
  induction n with
  | zero =>
    change ContinuousAt (fun x : ℝ × HorizontalParameters =>
      (x.2.2.2.2.1, x.2.2.2.2.2)) (0, p)
    fun_prop
  | succ n ih =>
    have hd : ContinuousAt (horizontalDifferenceAt ell n h) (0, p) := by
      unfold horizontalDifferenceAt horizontalDifference
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simp
    change ContinuousAt (fun x : ℝ × HorizontalParameters =>
      ((horizontalStateAt ell h n x).1 - horizontalDifferenceAt ell n h x,
        (horizontalStateAt ell h n x).2 - (x.1 : ℂ) *
          ((horizontalStateAt ell h n x).1 - horizontalDifferenceAt ell n h x))) (0, p)
    fun_prop

theorem continuousAt_horizontalDifferenceAt (ell n : ℕ) (h : ℝ)
    (p : HorizontalParameters) : ContinuousAt (horizontalDifferenceAt ell n h) (0, p) := by
  have hc := continuousAt_horizontalStateAt ell h n p
  unfold horizontalDifferenceAt horizontalDifference
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · simp

theorem continuousAt_horizontalFormAt (ell : ℕ) (p : HorizontalParameters) :
    ContinuousAt (horizontalFormAt ell) (0, p) := by
  have hsum (h : ℝ) : ContinuousAt (fun x : ℝ × HorizontalParameters =>
      horizontalIncrementSum ell h x.2.1 x.2.2.1 x.2.2.2.1 x.1 x.2.2.2.2.1 x.2.2.2.2.2 8)
      (0, p) := by
    unfold horizontalIncrementSum
    apply tendsto_finsetSum
    intro n hn
    change ContinuousAt (fun x : ℝ × HorizontalParameters =>
      (x.2.1 + n - 5 / 2) * Complex.normSq (horizontalDifferenceAt ell n h x)) (0, p)
    have hc := continuousAt_horizontalDifferenceAt ell n h p
    fun_prop
  unfold horizontalFormAt
  fun_prop

/-- Compactness makes the positive limiting form uniform over all normalized
initial data and spectral parameters in a compact set. -/
theorem eventually_horizontalForm_positive (ell : ℕ) (P : Set HorizontalParameters)
    (hP : IsCompact P) (hσ : ∀ p ∈ P, -(1 / 32 : ℝ) ≤ p.1)
    (hZ : ∀ p ∈ P, p.2.2.1 ≠ 0)
    (hBC : ∀ p ∈ P, p.2.2.2.1 ≠ 0 ∨ p.2.2.2.2 ≠ 0) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ p ∈ P, 0 < horizontalFormAt ell (τ, p) := by
  apply hP.eventually_forall_of_forall_eventually
  intro p hp
  have hz : 0 < horizontalFormAt ell (0, p) :=
    horizontal_limiting_form_pos ell p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      (hσ p hp) (hZ p hp) (hBC p hp)
  exact (continuousAt_horizontalFormAt ell p).eventually (eventually_gt_nhds hz)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalForwardLink
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The compactified recurrence is the actual forward jet -/

open Matrix

namespace DefocusingNLS

theorem horizontalDifference_forward (ell n : ℕ) (h σ b Z v : ℝ)
    (hv : v ≠ 0) (B C : ℂ) :
    horizontalDifference ell n h σ b Z v⁻¹ B ((v⁻¹ : ℝ) * C) =
      -(((ell : ℂ) + 5) * B + ((h : ℂ) * Complex.I * Z) * C) /
        (horizontalQ ell h σ b v + n - (ell + 5)) := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hd : Complex.I + ((v⁻¹ : ℝ) : ℂ) *
      ((((σ + (ell : ℝ) / 2 + n - ((ell : ℝ) + 5) : ℝ) : ℂ)) -
        (h : ℂ) * Complex.I * b) =
      ((v⁻¹ : ℝ) : ℂ) * (horizontalQ ell h σ b v + n - (ell + 5)) := by
    simp only [horizontalQ]
    push_cast
    field_simp [hvC]
    ring
  rw [horizontalDifference, hd]
  have hn : -(((v⁻¹ : ℝ) : ℂ) * ((ell : ℂ) + 5) * B +
      (h : ℂ) * Complex.I * Z * (((v⁻¹ : ℝ) : ℂ) * C)) =
      ((v⁻¹ : ℝ) : ℂ) * -(((ell : ℂ) + 5) * B + (h : ℂ) * Complex.I * Z * C) := by ring
  rw [hn, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hv))]

theorem horizontalState_forward (ell N : ℕ) (h σ b Z v : ℝ) (hv : v ≠ 0)
    (hd : ∀ n : ℕ, horizontalQ ell h σ b v + n - (ell + 5) ≠ 0) (B C : ℂ) :
    horizontalState ell h σ b Z v⁻¹ B C N =
      (normalizedForwardJet (ell + 5) ((h : ℂ) * Complex.I * Z)
        (horizontalQ ell h σ b v) ![B, (v : ℂ) * C] N 0,
       ((v⁻¹ : ℝ) : ℂ) * normalizedForwardJet (ell + 5) ((h : ℂ) * Complex.I * Z)
        (horizontalQ ell h σ b v) ![B, (v : ℂ) * C] N 1) := by
  let q := horizontalQ ell h σ b v
  let s := (h : ℂ) * Complex.I * Z
  let w : Fin 2 → ℂ := ![B, (v : ℂ) * C]
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  induction N with
  | zero =>
    simp [horizontalState, normalizedForwardJet, Complex.ofReal_inv, hvC]
  | succ N ih =>
    rw [horizontalState, ih, horizontalDifference_forward ell N h σ b Z v hv]
    have hg : normalizedForwardJet (ell + 5) s q w N 0 -
        -(((ell : ℂ) + 5) * normalizedForwardJet (ell + 5) s q w N 0 +
          s * normalizedForwardJet (ell + 5) s q w N 1) / (q + N - (ell + 5)) =
        normalizedForwardJet (ell + 5) s q w (N + 1) 0 := by
      rw [normalizedForwardJet_succ_first]
      dsimp only [q, s, w]
      field_simp [hd N]
      ring
    change (_, _) = (_, _)
    apply Prod.ext
    · exact hg
    · rw [normalizedForwardJet_succ_second _ _ _ _ _ (hd N)]
      change ((v⁻¹ : ℝ) : ℂ) * normalizedForwardJet (ell + 5) s q w N 1 -
        ((v⁻¹ : ℝ) : ℂ) * _ = _
      rw [hg, mul_sub]

/-- The finite telescoping identity retains the exact cone weights. -/
theorem normalizedForwardJet_cone_sum (ell N : ℕ) (h σ b Z v : ℝ)
    (hv : v ≠ 0) (hd : ∀ n : ℕ, horizontalQ ell h σ b v + n - (ell + 5) ≠ 0)
    (B C : ℂ) :
    coneForm ((ell : ℝ) + 5) ((h : ℂ) * Complex.I * Z)
      (normalizedForwardJet (ell + 5) ((h : ℂ) * Complex.I * Z)
        (horizontalQ ell h σ b v) ![B, (v : ℂ) * C] N 0)
      (normalizedForwardJet (ell + 5) ((h : ℂ) * Complex.I * Z)
        (horizontalQ ell h σ b v) ![B, (v : ℂ) * C] N 1) =
    coneForm ((ell : ℝ) + 5) ((h : ℂ) * Complex.I * Z) B ((v : ℂ) * C) +
      horizontalIncrementSum ell h σ b Z v⁻¹ B C N := by
  induction N with
  | zero => simp [normalizedForwardJet, horizontalIncrementSum]
  | succ N ih =>
    let q := horizontalQ ell h σ b v
    let s := (h : ℂ) * Complex.I * Z
    let w : Fin 2 → ℂ := ![B, (v : ℂ) * C]
    have hi := normalizedForwardJet_increment ((ell : ℝ) + 5) s q w N
      (by simp [s, Complex.mul_re, Complex.mul_im])
      (by simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hd N)
    have he : ((q + N).re - ((ell : ℝ) + 5) / 2) = σ + N - 5 / 2 := by
      simp [q, horizontalQ]
      ring
    rw [he] at hi
    have hs := horizontalState_forward ell N h σ b Z v hv hd B C
    have hg := horizontalDifference_forward ell N h σ b Z v hv
      (normalizedForwardJet (ell + 5) s q w N 0) (normalizedForwardJet (ell + 5) s q w N 1)
    have hdiff : horizontalDifference ell N h σ b Z v⁻¹
        (horizontalState ell h σ b Z v⁻¹ B C N).1
        (horizontalState ell h σ b Z v⁻¹ B C N).2 =
        normalizedForwardJet (ell + 5) s q w N 0 -
          normalizedForwardJet (ell + 5) s q w (N + 1) 0 := by
      rw [hs, hg, normalizedForwardJet_succ_first]
      dsimp only [q, s, w]
      field_simp [hd N]
      ring
    rw [horizontalIncrementSum, Finset.sum_range_succ, hdiff]
    change _ = _ + (horizontalIncrementSum ell h σ b Z v⁻¹ B C N + _)
    push_cast at hi
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RightMatchingExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform exclusion to the right of the counting rectangle -/

open Matrix Polynomial

namespace DefocusingNLS

theorem normalizedForwardJet_eq_mulVec (M s q : ℂ) (w : Fin 2 → ℂ) (N : ℕ) :
    normalizedForwardJet M s q w N = normalizedForwardMatrix M s q N *ᵥ w := by
  rw [normalizedForwardJet_eq, normalizedForwardMatrix, Matrix.smul_mulVec]

theorem matrixCone_normalizedForwardMatrix (M : ℝ) (s q : ℂ) (N : ℕ)
    (w : Fin 2 → ℂ) :
    matrixCone M s (normalizedForwardMatrix M s q N) w =
      Complex.normSq (((ascPochhammer ℂ N).eval (q - M))⁻¹) *
        matrixCone M s (forwardProduct M s q N) w := by
  simp only [matrixCone, normalizedForwardMatrix, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]
  exact coneForm_scale M s _ _ _

theorem ascPochhammer_eval_ne_zero_of_re_pos (q : ℂ) (N : ℕ) (hq : 0 < q.re) :
    (ascPochhammer ℂ N).eval q ≠ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ascPochhammer_succ_eval]
    apply mul_ne_zero ih
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) N]

/-- The right boundary may be taken uniformly beyond `Re q = ell + 5`.
This proves absence of homotopy zeros throughout that entire half-plane. -/
theorem matchingHomotopy_right_ne_zero (ell K : ℕ) (s q₁ q₂ : ℂ) (ρ : ℝ)
    (hK : 3 ≤ K) (hs : s.re = 0) (hs0 : s.im ≠ 0)
    (hq₁ : (ell : ℝ) + 5 < q₁.re) (hq₂ : (ell : ℝ) + 5 < q₂.re)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    matchingColumnDeterminant
      (matchingHomotopyColumn (ell + 5) K s ρ q₁)
      (matchingHomotopyColumn (ell + 5) K (-s) ρ q₂) ≠ 0 := by
  have hM : 0 < (ell : ℝ) + 5 := by positivity
  have hsne : s ≠ 0 := by intro h; apply hs0; simp [h]
  have hd (q : ℂ) (hq : (ell : ℝ) + 5 < q.re) (n : ℕ) :
      q + n - (((ell : ℝ) + 5) : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.zero_re] at hr
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp (q : ℂ) (hq : (ell : ℝ) + 5 < q.re) :
      (ascPochhammer ℂ K).eval q ≠ 0 ∧
        (ascPochhammer ℂ K).eval (q - (ell + 5)) ≠ 0 := by
    constructor
    · exact ascPochhammer_eval_ne_zero_of_re_pos q K (lt_trans hM hq)
    · apply ascPochhammer_eval_ne_zero_of_re_pos
      simpa using (sub_pos.mpr hq)
  have hcone (q : ℂ) (hq : (ell : ℝ) + 5 < q.re) (s' : ℂ)
      (hs' : s'.re = 0) (hi' : s'.im ≠ 0) :
      matrixCone ((ell : ℝ) + 5) s' (normalizedForwardMatrix (ell + 5) s' q K)
        (matchingHomotopyColumn (ell + 5) K s' ρ q) ≤ 0 := by
    have he := matrixCone_normalizedForwardMatrix ((ell : ℝ) + 5) s' q K
      (matchingHomotopyColumn (ell + 5) K s' ρ q)
    push_cast at he
    rw [he]
    apply mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
    have hc := forward_matchingHomotopyColumn_cone (q.re - (ell : ℝ) / 2)
      ell K q s' ρ (by linarith [Nat.cast_nonneg (α := ℝ) ell]) hK (by ring)
      hs' hi' hρ hρ1
    simpa only [matrixCone, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_ofNat] using hc
  apply matchingColumnDeterminant_ne_zero_of_forward_forms ((ell : ℝ) + 5) s (-s)
    (normalizedForwardMatrix (ell + 5) s q₁ K) (normalizedForwardMatrix (ell + 5) (-s) q₂ K)
  · exact matchingHomotopyColumn_ne_zero_of_factors _ _ _ _ _ (hp q₁ hq₁).1
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using (hp q₁ hq₁).2)
  · exact matchingHomotopyColumn_ne_zero_of_factors _ _ _ _ _ (hp q₂ hq₂).1
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using (hp q₂ hq₂).2)
  · exact hcone q₁ hq₁ s hs hs0
  · exact hcone q₂ hq₂ (-s) (by simpa using hs) (by simpa using hs0)
  · intro w hw
    have hc := normalizedForwardJet_sum_cone_pos ((ell : ℝ) + 5) s q₁ q₂ w K hM hs hsne
      (by linarith) (by linarith)
      (by simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hd q₁ hq₁)
      (by simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hd q₂ hq₂)
      (by omega) hw
    simpa only [normalizedForwardJet_eq_mulVec, matrixCone, Nat.cast_add, Nat.cast_ofNat,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalConeIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Identification of the horizontal form with the two forward cones -/

open Matrix Polynomial

namespace DefocusingNLS

theorem horizontalCone_eq_increment (ell : ℕ) (h σ b Z v : ℝ) (B C : ℂ)
    (hv : v ≠ 0) (hd : ∀ n : ℕ, horizontalQ ell h σ b v + n - (ell + 5) ≠ 0) :
    horizontalCone ell h σ b Z v B C =
      coneForm ((ell : ℝ) + 5) ((h : ℂ) * Complex.I * Z) B ((v : ℂ) * C) +
        horizontalIncrementSum ell h σ b Z v⁻¹ B C 8 := by
  have he := normalizedForwardJet_cone_sum ell 8 h σ b Z v hv hd B C
  simpa only [normalizedForwardJet_eq_mulVec, horizontalCone, matrixCone] using he

theorem horizontalFormAt_eq_cones (ell : ℕ) (σ b Z v : ℝ) (B C : ℂ) (hv : v ≠ 0)
    (hd₁ : ∀ n : ℕ, horizontalQ ell 1 σ b v + n - (ell + 5) ≠ 0)
    (hd₂ : ∀ n : ℕ, horizontalQ ell (-1) σ b v + n - (ell + 5) ≠ 0) :
    horizontalFormAt ell (v⁻¹, σ, b, Z, B, C) =
      horizontalCone ell 1 σ b Z v B C + horizontalCone ell (-1) σ b Z v B C := by
  rw [horizontalCone_eq_increment ell 1 σ b Z v B C hv hd₁,
    horizontalCone_eq_increment ell (-1) σ b Z v B C hv hd₂]
  have hi : coneForm ((ell : ℝ) + 5) ((1 : ℂ) * Complex.I * Z) B ((v : ℂ) * C) +
      coneForm ((ell : ℝ) + 5) ((-1 : ℂ) * Complex.I * Z) B ((v : ℂ) * C) =
      ((ell : ℝ) + 5) * Complex.normSq B := by
    simp [coneForm]
    ring
  change ((ell : ℝ) + 5) * Complex.normSq B + _ + _ = _
  norm_num only [Complex.ofReal_neg, Complex.ofReal_one]
  linear_combination -hi

theorem ascPochhammer_eval_ne_zero_of_im_ne_zero (q : ℂ) (N : ℕ) (hq : q.im ≠ 0) :
    (ascPochhammer ℂ N).eval q ≠ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ascPochhammer_succ_eval]
    apply mul_ne_zero ih
    intro h
    apply hq
    have hi := congrArg Complex.im h
    simpa using hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalUniformPositivity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform positive neighborhood at inverse frequency zero -/

open Filter Topology Set Metric

namespace DefocusingNLS

theorem isCompact_horizontalParameterBox (R b₀ b₁ Z₀ Z₁ : ℝ) :
    IsCompact (horizontalParameterBox R b₀ b₁ Z₀ Z₁) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _)))

theorem horizontalParameterBox_nonzero {R b₀ b₁ Z₀ Z₁ : ℝ} {p : HorizontalParameters}
    (hp : p ∈ horizontalParameterBox R b₀ b₁ Z₀ Z₁) :
    p.2.2.2.1 ≠ 0 ∨ p.2.2.2.2 ≠ 0 := by
  by_contra h
  push Not at h
  have hz : p.2.2.2 = (0 : ℂ × ℂ) := Prod.ext h.1 h.2
  have hs := hp.2.2.2
  rw [mem_sphere, hz, dist_self] at hs
  norm_num at hs

/-- One inverse-frequency neighborhood works for the full parameter box and
all unit initial vectors. The estimate is symmetric in positive/negative frequency. -/
theorem exists_horizontal_positive_neighborhood (ell : ℕ) (R b₀ b₁ Z₀ Z₁ : ℝ)
    (hZ : 0 < Z₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, |τ| < ε →
      ∀ p ∈ horizontalParameterBox R b₀ b₁ Z₀ Z₁, 0 < horizontalFormAt ell (τ, p) := by
  have hev := eventually_horizontalForm_positive ell
    (horizontalParameterBox R b₀ b₁ Z₀ Z₁)
    (isCompact_horizontalParameterBox R b₀ b₁ Z₀ Z₁)
    (fun p hp => hp.1.1)
    (fun p hp => ne_of_gt (lt_of_lt_of_le hZ hp.2.2.1.1))
    (fun p hp => horizontalParameterBox_nonzero hp)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun τ hτ => he ?_⟩
  simpa only [Real.dist_eq, sub_zero] using hτ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalHomogeneity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Removing the unit-vector normalization from the horizontal estimate -/

open Set Metric

namespace DefocusingNLS

theorem horizontalDifference_mul (ell n : ℕ) (h σ b Z τ : ℝ) (a B C : ℂ) :
    horizontalDifference ell n h σ b Z τ (a * B) (a * C) =
      a * horizontalDifference ell n h σ b Z τ B C := by
  unfold horizontalDifference
  ring

theorem horizontalState_mul (ell n : ℕ) (h σ b Z τ : ℝ) (a B C : ℂ) :
    horizontalState ell h σ b Z τ (a * B) (a * C) n =
      (a * (horizontalState ell h σ b Z τ B C n).1,
       a * (horizontalState ell h σ b Z τ B C n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [horizontalState, ih, horizontalDifference_mul]
    apply Prod.ext <;> simp only [horizontalState] <;> ring

theorem horizontalIncrementSum_mul (ell N : ℕ) (h σ b Z τ : ℝ) (a B C : ℂ) :
    horizontalIncrementSum ell h σ b Z τ (a * B) (a * C) N =
      Complex.normSq a * horizontalIncrementSum ell h σ b Z τ B C N := by
  simp only [horizontalIncrementSum, horizontalState_mul, horizontalDifference_mul,
    Complex.normSq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem horizontalFormAt_mul (ell : ℕ) (τ σ b Z : ℝ) (a B C : ℂ) :
    horizontalFormAt ell (τ, σ, b, Z, a * B, a * C) =
      Complex.normSq a * horizontalFormAt ell (τ, σ, b, Z, B, C) := by
  simp only [horizontalFormAt, horizontalIncrementSum_mul, Complex.normSq_mul]
  ring

/-- Homogeneity extends the compact unit-sphere estimate to every nonzero jet. -/
theorem horizontalForm_positive_of_unit_sphere (ell : ℕ) (τ σ b Z : ℝ)
    (hunit : ∀ B C : ℂ, (B, C) ∈ sphere (0 : ℂ × ℂ) 1 →
      0 < horizontalFormAt ell (τ, σ, b, Z, B, C))
    (B C : ℂ) (hBC : B ≠ 0 ∨ C ≠ 0) :
    0 < horizontalFormAt ell (τ, σ, b, Z, B, C) := by
  have hpair : (B, C) ≠ (0 : ℂ × ℂ) := by
    intro h
    have hB := congrArg Prod.fst h
    have hC := congrArg Prod.snd h
    exact hBC.elim (fun hn => hn hB) (fun hn => hn hC)
  have hn : 0 < ‖(B, C)‖ := norm_pos_iff.mpr hpair
  let a : ℝ := ‖(B, C)‖⁻¹
  have ha : 0 < a := inv_pos.mpr hn
  have hsphere : ((a : ℂ) * B, (a : ℂ) * C) ∈ sphere (0 : ℂ × ℂ) 1 := by
    change a • (B, C) ∈ sphere (0 : ℂ × ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact inv_mul_cancel₀ hn.ne'
  have hp := hunit ((a : ℂ) * B) ((a : ℂ) * C) hsphere
  rw [horizontalFormAt_mul] at hp
  exact pos_of_mul_pos_right hp (Complex.normSq_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalMatchingExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Horizontal boundary exclusion from the uniform compactified form -/

open Matrix Polynomial

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn normalizedForwardMatrix horizontalFormAt
  horizontalCone normalizedForwardJet horizontalState horizontalDifference

theorem horizontalQ_im (ell : ℕ) (h σ b v : ℝ) :
    (horizontalQ ell h σ b v).im = v - h * b := by simp [horizontalQ]

theorem horizontalQ_re (ell : ℕ) (h σ b v : ℝ) :
    (horizontalQ ell h σ b v).re = σ + (ell : ℝ) / 2 := by simp [horizontalQ]

theorem horizontalQ_im_ne_zero (ell : ℕ) (h σ b v : ℝ)
    (hh : |h| = 1) (hbv : |b| < |v|) : (horizontalQ ell h σ b v).im ≠ 0 := by
  rw [horizontalQ_im]
  intro hz
  have hvb : v = h * b := sub_eq_zero.mp hz
  rw [hvb, abs_mul, hh, one_mul] at hbv
  exact lt_irrefl _ hbv

theorem horizontalQ_sub_mass_add_ne_zero (ell : ℕ) (h σ b v : ℝ)
    (hh : |h| = 1) (hbv : |b| < |v|) (n : ℕ) :
    horizontalQ ell h σ b v + n - (ell + 5) ≠ 0 := by
  intro hz
  apply horizontalQ_im_ne_zero ell h σ b v hh hbv
  have he := congrArg Complex.im hz
  simpa using he

theorem horizontal_homotopyColumn_ne_zero (ell : ℕ) (h σ b Z v ρ : ℝ)
    (hh : |h| = 1) (hbv : |b| < |v|) :
    matchingHomotopyColumn (ell + 5) 8 ((h : ℂ) * Complex.I * Z) ρ
      (horizontalQ ell h σ b v) ≠ 0 := by
  apply matchingHomotopyColumn_ne_zero_of_factors (ell + 5) 8
    ((h : ℂ) * Complex.I * Z) (horizontalQ ell h σ b v) ρ
  · exact ascPochhammer_eval_ne_zero_of_im_ne_zero _ _
      (horizontalQ_im_ne_zero ell h σ b v hh hbv)
  · apply ascPochhammer_eval_ne_zero_of_im_ne_zero
    simpa using horizontalQ_im_ne_zero ell h σ b v hh hbv

theorem horizontal_homotopy_cone_nonpos (ell : ℕ) (h σ b Z v ρ : ℝ)
    (hh : |h| = 1) (hσ : -(1 / 32 : ℝ) ≤ σ) (hZ : Z ≠ 0)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    matrixCone ((ell : ℝ) + 5) ((h : ℂ) * Complex.I * Z)
      (normalizedForwardMatrix (ell + 5) ((h : ℂ) * Complex.I * Z)
        (horizontalQ ell h σ b v) 8)
      (matchingHomotopyColumn (ell + 5) 8 ((h : ℂ) * Complex.I * Z) ρ
        (horizontalQ ell h σ b v)) ≤ 0 := by
  have hs : ((h : ℂ) * Complex.I * Z).re = 0 := by simp
  have hsim : ((h : ℂ) * Complex.I * Z).im ≠ 0 := by
    have hh0 : h ≠ 0 := by intro hz; simp [hz] at hh
    simpa using mul_ne_zero hh0 hZ
  have he := matrixCone_normalizedForwardMatrix ((ell : ℝ) + 5)
    ((h : ℂ) * Complex.I * Z) (horizontalQ ell h σ b v) 8
    (matchingHomotopyColumn (ell + 5) 8 ((h : ℂ) * Complex.I * Z) ρ
      (horizontalQ ell h σ b v))
  push_cast at he
  rw [he]
  apply mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
  have hf := forward_matchingHomotopyColumn_cone σ ell 8
    (horizontalQ ell h σ b v) ((h : ℂ) * Complex.I * Z) ρ hσ (by decide)
    (horizontalQ_re ell h σ b v) hs hsim hρ hρ1
  simpa only [matrixCone, Nat.cast_add, Nat.cast_ofNat] using hf

theorem horizontal_forward_forms_pos (ell : ℕ) (σ b Z v : ℝ)
    (hbv : |b| < |v|)
    (hform : ∀ B C : ℂ, B ≠ 0 ∨ C ≠ 0 →
      0 < horizontalFormAt ell (v⁻¹, σ, b, Z, B, C))
    (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    0 < matrixCone ((ell : ℝ) + 5) ((1 : ℂ) * Complex.I * Z)
      (normalizedForwardMatrix (ell + 5) ((1 : ℂ) * Complex.I * Z)
        (horizontalQ ell 1 σ b v) 8) w +
      matrixCone ((ell : ℝ) + 5) ((-1 : ℂ) * Complex.I * Z)
      (normalizedForwardMatrix (ell + 5) ((-1 : ℂ) * Complex.I * Z)
        (horizontalQ ell (-1) σ b v) 8) w := by
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hbv
    linarith [abs_nonneg b]
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have he : ![w 0, (v : ℂ) * (((v⁻¹ : ℝ) : ℂ) * w 1)] = w := by
    funext i
    fin_cases i <;> simp [Complex.ofReal_inv, hvC]
  have hBC : w 0 ≠ 0 ∨ (((v⁻¹ : ℝ) : ℂ) * w 1) ≠ 0 := by
    by_contra hn
    push Not at hn
    have hw1 : w 1 = 0 := (mul_eq_zero.mp hn.2).resolve_left
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero hv))
    apply hw
    funext i
    fin_cases i <;> simp [hn.1, hw1]
  have hp := hform (w 0) (((v⁻¹ : ℝ) : ℂ) * w 1) hBC
  rw [horizontalFormAt_eq_cones ell σ b Z v _ _ hv
    (horizontalQ_sub_mass_add_ne_zero ell 1 σ b v (by norm_num) hbv)
    (horizontalQ_sub_mass_add_ne_zero ell (-1) σ b v (by norm_num) hbv)] at hp
  simpa only [horizontalCone, he, Complex.ofReal_one, Complex.ofReal_neg] using hp

/-- The finite positive form excludes horizontal homotopy zeros. Its uniform
positivity is supplied by `exists_horizontal_positive_neighborhood`. -/
theorem matchingHomotopy_horizontal_ne_zero_of_form (ell : ℕ) (σ b Z v ρ : ℝ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hZ : Z ≠ 0) (hbv : |b| < |v|)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hform : ∀ B C : ℂ, B ≠ 0 ∨ C ≠ 0 →
      0 < horizontalFormAt ell (v⁻¹, σ, b, Z, B, C)) :
    matchingColumnDeterminant
      (matchingHomotopyColumn (ell + 5) 8 ((1 : ℂ) * Complex.I * Z) ρ
        (horizontalQ ell 1 σ b v))
      (matchingHomotopyColumn (ell + 5) 8 ((-1 : ℂ) * Complex.I * Z) ρ
        (horizontalQ ell (-1) σ b v)) ≠ 0 := by
  exact matchingColumnDeterminant_ne_zero_of_forward_forms ((ell : ℝ) + 5)
    ((1 : ℂ) * Complex.I * Z) ((-1 : ℂ) * Complex.I * Z)
    (normalizedForwardMatrix (ell + 5) ((1 : ℂ) * Complex.I * Z) (horizontalQ ell 1 σ b v) 8)
    (normalizedForwardMatrix (ell + 5) ((-1 : ℂ) * Complex.I * Z) (horizontalQ ell (-1) σ b v) 8)
    _ _
    (by simpa using horizontal_homotopyColumn_ne_zero ell 1 σ b Z v ρ (by norm_num) hbv)
    (by simpa using horizontal_homotopyColumn_ne_zero ell (-1) σ b Z v ρ (by norm_num) hbv)
    (by simpa using horizontal_homotopy_cone_nonpos ell 1 σ b Z v ρ (by norm_num) hσ hZ hρ hρ1)
    (by simpa using horizontal_homotopy_cone_nonpos ell (-1) σ b Z v ρ (by norm_num) hσ hZ hρ hρ1)
    (horizontal_forward_forms_pos ell σ b Z v hbv hform)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_UniformHorizontalExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A common upper and lower horizontal counting boundary -/

namespace DefocusingNLS

/-- Every sufficiently high horizontal line is free of homotopy zeros,
uniformly over the compact spectral strip and parameter box. -/
theorem exists_uniform_horizontal_exclusion (ell : ℕ) (R b₀ b₁ Z₀ Z₁ : ℝ)
    (hZ₀ : 0 < Z₀) :
    ∃ V : ℝ, 0 < V ∧ ∀ σ b Z v ρ : ℝ,
      σ ∈ Set.Icc (-(1 / 32 : ℝ)) R → b ∈ Set.Icc b₀ b₁ → Z ∈ Set.Icc Z₀ Z₁ →
      V < |v| → 0 ≤ ρ → ρ ≤ 1 →
      matchingColumnDeterminant
        (matchingHomotopyColumn (ell + 5) 8 ((1 : ℂ) * Complex.I * Z) ρ
          (horizontalQ ell 1 σ b v))
        (matchingHomotopyColumn (ell + 5) 8 ((-1 : ℂ) * Complex.I * Z) ρ
          (horizontalQ ell (-1) σ b v)) ≠ 0 := by
  obtain ⟨ε, hε, he⟩ := exists_horizontal_positive_neighborhood ell R b₀ b₁ Z₀ Z₁ hZ₀
  let V : ℝ := ε⁻¹ + |b₀| + |b₁| + 1
  have hV : 0 < V := by dsimp [V] <;> positivity
  refine ⟨V, hV, ?_⟩
  intro σ b Z v ρ hσ hb hZ hv hρ hρ1
  have habs : |b| ≤ |b₀| + |b₁| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le b₀, abs_nonneg b₁, hb.1]
    · linarith [le_abs_self b₁, abs_nonneg b₀, hb.2]
  have hbv : |b| < |v| := by
    dsimp [V] at hv
    linarith [inv_pos.mpr hε]
  have hvpos : 0 < |v| := lt_of_le_of_lt (abs_nonneg b) hbv
  have hinv : |v⁻¹| < ε := by
    rw [abs_inv, inv_eq_one_div]
    apply (div_lt_iff₀ hvpos).mpr
    have hbound : 1 / ε < |v| := by
      dsimp [V] at hv
      rw [one_div]
      linarith [abs_nonneg b₀, abs_nonneg b₁]
    have hmul := (div_lt_iff₀ hε).mp hbound
    nlinarith
  apply matchingHomotopy_horizontal_ne_zero_of_form ell σ b Z v ρ hσ.1
    (ne_of_gt (lt_of_lt_of_le hZ₀ hZ.1)) hbv hρ hρ1
  intro B C hBC
  apply horizontalForm_positive_of_unit_sphere ell (v⁻¹) σ b Z _ B C hBC
  intro B' C' hunit
  exact he (v⁻¹) hinv (σ, b, Z, B', C') ⟨hσ, hb, hZ, hunit⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCountingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform zero-free counting boundary for the true tail homotopy -/

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn matchingColumnDeterminant

theorem spectralQ_eq_horizontal (ell : ℕ) (h b : ℝ) (z : ℂ) :
    spectralQ ell h b z = horizontalQ ell h z.re b z.im := by
  apply Complex.ext <;> simp [spectralQ, horizontalQ, Complex.mul_re, Complex.mul_im]

theorem spectralHomotopyDeterminant_horizontal (ell : ℕ) (b Z ρ : ℝ) (z : ℂ) :
    spectralHomotopyDeterminant ell b Z ρ z =
      matchingColumnDeterminant
        (matchingHomotopyColumn (ell + 5) 8 ((1 : ℂ) * Complex.I * Z) ρ
          (horizontalQ ell 1 z.re b z.im))
        (matchingHomotopyColumn (ell + 5) 8 ((-1 : ℂ) * Complex.I * Z) ρ
          (horizontalQ ell (-1) z.re b z.im)) := by
  simp only [spectralHomotopyDeterminant, spectralQ_eq_horizontal, one_mul, neg_mul]

theorem spectralHomotopyDeterminant_left (ell : Fin 4) (b Z ρ : ℝ) (z : ℂ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : z.re = -(1 / 32 : ℝ)) :
    spectralHomotopyDeterminant ell b Z ρ z ≠ 0 := by
  have hq (h : ℝ) : spectralQ ell h b z = BoundaryCertificate.boundaryQ ell (h * b) z.im := by
    apply Complex.ext <;>
      simp [spectralQ, BoundaryCertificate.boundaryQ, hz, Complex.mul_re, Complex.mul_im]
    all_goals ring
  simpa only [spectralHomotopyDeterminant, hq, one_mul, neg_one_mul] using
    BoundaryCertificate.matchingHomotopy_left_boundary_ne_zero ell b Z z.im ρ hb hZ hρ hρ1

theorem spectralHomotopyDeterminant_right (ell : Fin 4) (b Z ρ : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : 8 ≤ z.re) :
    spectralHomotopyDeterminant ell b Z ρ z ≠ 0 := by
  have hbound : (ell : ℝ) < 4 := by exact_mod_cast ell.isLt
  have hq (h : ℝ) : (ell : ℝ) + 5 < (spectralQ ell h b z).re := by
    simp [spectralQ, Complex.mul_re, Complex.mul_im]
    linarith
  unfold spectralHomotopyDeterminant
  simpa only [neg_mul] using matchingHomotopy_right_ne_zero ell 8 (Complex.I * Z)
    (spectralQ ell 1 b z) (spectralQ ell (-1) b z) ρ (by decide) (by simp)
    (by simpa using hZ) (hq 1) (hq (-1)) hρ hρ1

/-- The same height controls every larger rectangle to the right, because
points beyond real part eight already lie in the excluded right half-plane. -/
theorem exists_spectral_counting_boundary_oai (ell : Fin 4) :
    ∃ V : ℝ, 0 < V ∧ ∀ b Z ρ : ℝ, ∀ z : ℂ,
      |100000000 * b - 33477607| ≤ 2 → |100000000 * Z - 270506819| ≤ 2 →
      0 ≤ ρ → ρ ≤ 1 →
      (z.re = -(1 / 32 : ℝ) ∨ 8 ≤ z.re ∨
        (-(1 / 32 : ℝ) ≤ z.re ∧ V < |z.im|)) →
      spectralHomotopyDeterminant ell b Z ρ z ≠ 0 := by
  obtain ⟨V, hV, he⟩ := exists_uniform_horizontal_exclusion ell 8
    (33477605 / 100000000) (33477609 / 100000000)
    (270506817 / 100000000) (270506821 / 100000000) (by norm_num)
  refine ⟨V, hV, ?_⟩
  intro b Z ρ z hb hZ hρ hρ1 hedge
  have hb' : b ∈ Set.Icc (33477605 / 100000000 : ℝ) (33477609 / 100000000) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hb
    constructor <;> linarith
  have hZ' : Z ∈ Set.Icc (270506817 / 100000000 : ℝ) (270506821 / 100000000) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hZ
    constructor <;> linarith
  have hZ0 : Z ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hZ'.1)
  rcases hedge with hleft | hright | ⟨hlo, hheight⟩
  · exact spectralHomotopyDeterminant_left ell b Z ρ z hb hZ hρ hρ1 hleft
  · exact spectralHomotopyDeterminant_right ell b Z ρ z hZ0 hρ hρ1 hright
  · by_cases hright : 8 ≤ z.re
    · exact spectralHomotopyDeterminant_right ell b Z ρ z hZ0 hρ hρ1 hright
    · rw [spectralHomotopyDeterminant_horizontal]
      exact he z.re b Z z.im ρ ⟨hlo, (lt_of_not_ge hright).le⟩ hb' hZ' hheight hρ hρ1

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.exists_spectral_counting_boundary_oai := @OAI.DefocusingNLS.exists_spectral_counting_boundary_oai
