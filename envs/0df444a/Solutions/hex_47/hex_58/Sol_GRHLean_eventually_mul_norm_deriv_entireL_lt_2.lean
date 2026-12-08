-- Prove2me | solution 2 for GRHLean.eventually_mul_norm_deriv_entireL_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T09:24:11.551333+00:00
-- url     : https://prove2.me/submissions/f3490ccb-522a-4711-ac4e-5ce560fac499

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_22.hex_43.Def_GRHLeanT001
import Definitions.hex_64.hex_42.Def_GRHLeanT009
import Definitions.hex_e4.hex_77.Def_GRHLeanT339
import Definitions.hex_6b.hex_a0.Def_GRHLeanT366
import Definitions.hex_48.hex_a3.Def_GRHLeanT370
import Definitions.hex_e7.hex_df.Def_GRHLeanT377
import Theorems.hex_b7.hex_c4.Thm_GRHLean_entireL_ne_zero
import Theorems.hex_1a.hex_b4.Thm_GRHLean_exists_norm_LFunction_le

-- Compact edition of the Lean proof of GRH for Dirichlet L-functions (lsernau/grh-lean @72fead1, grh-compact;
-- Anthropic, Apache-2.0; the proof is Levent Alpöge's, with Claude), as ported to Prove2Me by @dbenbenn.
-- https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/NOTICE
-- Readable route: the original proof with its hidden local lemmas replaced by imports of their own nodes.

section
-- module Solutions.GRHLean.Lib.Analytic.DirichletTheta.MellinTheta
attribute [-instance] _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
attribute [-simp] _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.conjugate_ne_self
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: the transformation formula and the Mellin transform of the theta series of a
Dirichlet character. The transformation is proved only in absolute value, so no root number appears,
first for any non-principal character against its finite Fourier transform and then for a primitive
character against itself. The Mellin formula holds for any bounded coefficients to the right of 1
and for such characters to the right of 0. Source: Davenport, Multiplicative Number Theory;
Montgomery–Vaughan ch. 10.

This file: Gaussian theta series of a character: Poisson symmetry, Mellin transform is Gamma times
L. -/

open _root_.Complex _root_.Filter _root_.HurwitzZeta _root_.MeasureTheory _root_.Real _root_.Set _root_.ZMod

variable {j : Fin 2} {c : ℕ → ℂ} {q} {t : ℝ} {s : ℂ} [NeZero q] {χ : DirichletCharacter ℂ q}
attribute [local simp] Real.log_mul Real.log_div Real.log_rpow Real.log_sqrt DirichletCharacter.norm_le_one NeZero.ne NeZero.pos Complex.norm_cpow_eq_rpow_re_of_pos

variable (h1 : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.1)

include h1 hp

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Analytic.Landau.PolarLandau
attribute [-instance] _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Landau's lemma on Dirichlet integrals of one sign. The form here allows real
simple poles of non-negative residue. It concludes that no pole lies right of the exponent of the
one-sided bound. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Lemma 15.1
(Widder, The Laplace Transform, 1941, II Thm 5b).

This file: Landau's lemma for one-sided bounds; Laplace transforms of
powers; logarithmic derivatives of
L-functions. -/

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory
  _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real Calc


variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Analytic.Primes.AuxiliaryPrimes
attribute [-instance] _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: A prime in a long window (weak form of the Siegel-Walfisz theorem). From a small
zero-free disc at 1, this file only finds one prime congruent to 1 modulo a power of a fixed
multiple of 4, with its logarithm in a long window. It gives no asymptotic count. Source: Montgomery
and Vaughan, Multiplicative Number Theory I, 2007, Cor. 11.19.

This file: A prime 1 modulo M^k with logarithm in a long window; zero-free disc. -/

attribute [-instance] IdemSemiring.toCanonicallyOrderedAdd IdemSemiring.toMulLeftMono
open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.LSeries _root_.DirichletCharacter.LSeries _root_.GRHLean.Finset _root_.Finset _root_.Set.Finset _root_.Real
  _root_.Topology _root_.ArithmeticFunction.vonMangoldt _root_.Chebyshev _root_.Polynomial _root_.Real.Polynomial _root_.ZMod _root_.MulChar

attribute [local simp] Real.log_mul Real.log_div Real.log_rpow Real.log_sqrt DirichletCharacter.norm_le_one NeZero.ne NeZero.pos Complex.norm_cpow_eq_rpow_re_of_pos
/-- Let M > 0 be a multiple of 4 and A natural. For small η > 0, all k ≥ 2 with M^k ≤ η^{−A},
all characters χ mod M^k and |s − 1| ≤ η, one has η|L̃′(s, χ)| < |L̃(s, χ)|, where L̃ is
`entireL`. -/
lemma eventually_mul_norm_deriv_entireL_lt_oai A {M : ℕ} [NeZero M] (e : 4 ∣ M) : ∀ᶠ η : ℝ in 𝓝[>] 0,
  ∀ k > 1, ∀ χ s,
  M ^ k ≤ (η ^ A)⁻¹ → dist s 1 ≤ η → ¬‖entireL χ s‖ ≤ η * ‖deriv (@entireL (M ^ k) _ χ) s‖ := by
  obtain ⟨⟨r, h0, _⟩, m, f⟩ := exists_pos_mul_lt one_pos (20 * A + 18 : ℝ), e
  have ⟨K, _, hC⟩ := exists_norm_LFunction_le (add_pos h0 h0) (by nlinarith)
  filter_upwards [mem_inf_of_left (eventually_closedBall_subset (by
    simp; intro; and_intros <;> apply ContinuousAt.eventually_lt <;> first
      | fun_prop (disch := grind) | simp (disch := bound) [entireL_ne_zero] : ∀ᶠ x in 𝓝 (0, 1), ∀ f
    ∈ range (@entireL (M ^ 2) _), x.1 * ‖deriv f x.2‖ < ‖f x.2‖ ∧ x.1 ^ (-A * (2 * (r + r)) * 5 + 1)
    * ‖f x.2‖ ^ 3 * (3 / r) ^ 4 * K ^ 5 < 1)), Ioc_mem_nhdsGT h0] with η H ⟨hη, j⟩ k o χ s hk hs h7
  have H {s} hs χ (h : χ ^ 2 = 1) := @H (η, s) (max_le (c := η) (by simp; grind) hs) (entireL χ)
    (((χ.factorsThrough_iff_ker_unitsMap (pow_dvd_pow M o)).2 fun u hu ↦
    ((intCast_eq_intCast_iff_dvd_sub u.1.cast 1 _).1 (by simp; use congr($hu.1))).elim fun t a ↦ by
    obtain ⟨⟨c⟩⟩ := (C (M * m * t) + X ^ 2 + X).existsUnique_nilpotent_sub_and_aeval_eq_zero
      (x := 0 * u.1) ⟨k, by simp [mul_pow, natCast_pow_eq_zero_of_le]⟩ (by simp), congr($a + u.1)
    ext; simpa [show u = (1 + 2 * c) ^ 2 by simp [f, map_ofNat] at *; grind, ← pow_apply', h] using
      one_apply_coe u).2.imp fun g a ↦ by ext s; fun_cases entireL g <;> by_cases s =
    1 <;> simp [LFunction_changeLevel, Nat.primeFactors_pow, *, entireL, o.ne_zero,
    LFunctionTrivChar_eq_mul_riemannZeta] <;>
    simpa [*, Nat.primeFactors_pow] using g.LFunction_changeLevel dvd_rfl)
  have ⟨h, n, h1⟩ : χ ^ 2 ≠ 1 ∧ χ ≠ 1 ∧ dist (1 + η : ℂ) 1 ≤ η := by simp; grind [one_pow]
  have hd (z : ℂ) (b : dist z 1 ≤ η) := norm_deriv_le_of_forall_mem_sphere_norm_le h0
    (differentiable_LFunction n).diffContOnCl fun w a ↦ hC n (by grw [dist_triangle, a.le, b, j])
  apply ((H h1 1 (by simp)).2.trans_le (norm_LFunction_product_ge_one χ hη 0)).not_ge
  simp [entireL, hη.ne', abs_of_pos, rpow_add, rpow_mul hη.le, *, -neg_mul] at h7 ⊢
  nth_grw 1 [norm_le_insert' (χ.LFunction _), h7, hd, (convex_closedBall
    ..).norm_image_sub_le_of_norm_deriv_le (by fun_prop) hd hs h1, ← dist_eq_norm,
    dist_triangle_right, hs, h1, hC h, ← hk] <;> grind


end GRHLean
end

theorem solution : type_of% @GRHLean.eventually_mul_norm_deriv_entireL_lt_oai := @GRHLean.eventually_mul_norm_deriv_entireL_lt_oai
