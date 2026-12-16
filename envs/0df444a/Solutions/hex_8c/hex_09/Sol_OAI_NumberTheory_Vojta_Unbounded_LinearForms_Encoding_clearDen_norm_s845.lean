-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_norm_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T06:56:36.218709+00:00
-- url     : https://prove2.me/submissions/d7a7cd1f-f98a-4b0e-90c2-7a2cd60c3bd4

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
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
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_01.hex_8b.Def_OAIQ845VU014
import Theorems.hex_49.hex_33.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_s845
import Theorems.hex_9d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s845
import Theorems.hex_d2.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_s845
import Theorems.hex_f9.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_s845
import Theorems.hex_c0.hex_ec.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_s845
import Theorems.hex_8d.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_s845
import Theorems.hex_8e.hex_b2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_s845
import Theorems.hex_ae.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_s845
import Theorems.hex_40.hex_3f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_s845
import Theorems.hex_d2.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_s845
import Theorems.hex_26.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_s845
import Theorems.hex_df.hex_4a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s845
import Theorems.hex_56.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s845
import Theorems.hex_55.hex_93.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s845
import Theorems.hex_4a.hex_b1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s845
import Theorems.hex_af.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s845
import Theorems.hex_e3.hex_4e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s845
import Theorems.hex_04.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s845
import Theorems.hex_b9.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s845
import Theorems.hex_a6.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s845
import Theorems.hex_63.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s845
import Theorems.hex_c7.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s845
import Theorems.hex_2f.hex_df.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s845
import Theorems.hex_e6.hex_37.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s845
import Theorems.hex_96.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s845
import Theorems.hex_2e.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s845
import Theorems.hex_b5.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s845
import Theorems.hex_9f.hex_a4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s845
import Theorems.hex_67.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s845
import Theorems.hex_a0.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s845
import Theorems.hex_6f.hex_37.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe_s845
import Theorems.hex_54.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s845
import Theorems.hex_4a.hex_27.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s845
import Theorems.hex_d3.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s845
import Theorems.hex_5f.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLt_s845
import Theorems.hex_63.hex_59.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_s845
import Theorems.hex_15.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_s845
import Theorems.hex_f7.hex_4c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_s845
import Theorems.hex_db.hex_76.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s845
import Theorems.hex_c7.hex_a1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s845
import Theorems.hex_22.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_s845
import Theorems.hex_3a.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_s845
import Theorems.hex_2f.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_s845
import Theorems.hex_81.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt_s845
import Theorems.hex_d8.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s845
import Theorems.hex_a5.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s845
import Theorems.hex_58.hex_1f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s845
import Theorems.hex_3e.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s845
import Theorems.hex_29.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s845
import Theorems.hex_f6.hex_4f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_s845
import Theorems.hex_7f.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s845
import Theorems.hex_b4.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules_s845
import Theorems.hex_fb.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s845
import Theorems.hex_06.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_s845
import Theorems.hex_bb.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s845
import Theorems.hex_ad.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s845
import Theorems.hex_d6.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s845
import Theorems.hex_e7.hex_a3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s845
import Theorems.hex_7e.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLt_s845
import Theorems.hex_b1.hex_87.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_ec98938_5534_1_469_s845

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl

@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]

@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a

@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Denominators
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the denominator

Given the quotient of integer polynomials, introduce a new variable to obtain a genuine
integer polynomial, still having the correct jet. Explicit cost bound.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s : ℕ}

/-! ## Functoriality (base change and adding variables) -/

/-! ## Finite geometric series -/

variable {κ : Type*}

variable {M : ℕ}

variable {R J : ℝ}

lemma mul_X_bound (t : κ) (p : MvPolynomial κ ℤ) : ‖p * X t‖ ≤ ‖p‖ :=
  (norm_mul_le ..).trans (by simp)

private theorem ec98938_5036_1_12 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec98938_5036_1_144 :
    ∀ (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec98938_5036_1_138 R))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98938_5036_1_138 R))) (ec98938_5036_1_138 R)) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 (ec98938_5036_1_138 R)

private theorem ec98938_5036_1_148 :
    ∀ (R : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec98938_5036_1_138 R)) :=
  fun (R : Real) ↦ (ec98938_5036_1_144 R).1

private theorem ec98938_5036_1_149 :
    ∀ (R : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98938_5036_1_138 R))) (ec98938_5036_1_138 R) :=
  fun (R : Real) ↦ (ec98938_5036_1_144 R).2

private theorem ec98938_5036_1_165 :
    ∀ (R : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec98938_5036_1_22 (ec98938_5036_1_146 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98938_5036_1_22 (ec98938_5036_1_146 R)) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 ec98938_5036_1_22 (ec98938_5036_1_146 R)

private theorem ec98938_5036_1_177 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171 ec98938_5036_1_13 ec98938_5036_1_171 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171

private theorem ec98938_5036_1_178 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171

private theorem ec98938_5036_1_179 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171

private theorem ec98938_5036_1_181 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98938_5036_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98938_5036_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec98938_5036_1_176

private theorem ec98938_5036_1_182 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98938_5036_1_176 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98938_5036_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec98938_5036_1_176

private theorem ec98938_5036_1_185 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_15 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R)

private theorem ec98938_5036_1_186 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_15 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R)

private theorem ec98938_5036_1_189 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R) ec98938_5036_1_15 (ec98938_5036_1_180 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R)

private theorem ec98938_5036_1_192 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_188 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_188 R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_188 R) (Nat.add k l) Bool.true :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_5036_1_188 R)

private theorem ec98938_5036_1_198 :
    ∀ (R : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec98938_5036_1_138 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) R)) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 (ec98938_5036_1_138 R) R Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec98938_5036_1_105 R Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 4)))

private theorem ec98938_5036_1_199 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R) ec98938_5036_1_33 (ec98938_5036_1_183 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R)

private theorem ec98938_5036_1_200 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_33 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R)

private theorem ec98938_5036_1_201 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_33 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R)

private theorem ec98938_5036_1_203 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R)

private theorem ec98938_5036_1_207 :
    ∀ (R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_188 R) ec98938_5036_1_50 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_188 R) (Nat.mul (Nat.succ n) ec98938_5036_1_50) Bool.true :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_5036_1_188 R) ec98938_5036_1_50 Bool.true

private theorem ec98938_5036_1_216 :
    ∀ (R : Real) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_188 R) ec98938_5036_1_106 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_188 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_188 R) (Nat.add ec98938_5036_1_106 l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5036_1_188 R) ec98938_5036_1_106

private theorem ec98938_5036_1_223 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_30 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R)

private theorem ec98938_5036_1_224 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R)

private theorem ec98938_5036_1_225 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R) ec98938_5036_1_26 (ec98938_5036_1_221 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R)

private theorem ec98938_5036_1_226 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_26 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R)

private theorem ec98938_5036_1_228 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_26 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R)

private theorem ec98938_5036_1_229 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R)

private theorem ec98938_5036_1_230 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R) ec98938_5036_1_30 (ec98938_5036_1_220 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R)

private theorem ec98938_5036_1_232 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_30 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R)

private theorem ec98938_5036_1_236 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_47 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R)

private theorem ec98938_5036_1_237 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R)

private theorem ec98938_5036_1_239 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_47 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R)

private theorem ec98938_5036_1_240 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) ec98938_5036_1_47 (ec98938_5036_1_235 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R)

private theorem ec98938_5036_1_241 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_238 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_238 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5036_1_238 R)

private theorem ec98938_5036_1_242 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_238 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_238 R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_238 R) (Nat.add k l) Bool.true :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_5036_1_238 R)

private theorem ec98938_5036_1_243 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_238 R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_238 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_5036_1_238 R)

private theorem ec98938_5036_1_244 :
    ∀ (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_238 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_238 R) (Nat.mul (Nat.succ n) k) s :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_5036_1_238 R)

private theorem ec98938_5036_1_245 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_238 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_238 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_238 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5036_1_238 R)

private theorem ec98938_5036_1_247 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171 ec98938_5036_1_8 ec98938_5036_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171 ec98938_5036_1_8 ec98938_5036_1_112 ec98938_5036_1_68 ec98938_5036_1_177

private theorem ec98938_5036_1_251 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R) ec98938_5036_1_11 ec98938_5036_1_69 :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R) ec98938_5036_1_11 (ec98938_5036_1_146 R) ec98938_5036_1_69 (ec98938_5036_1_189 R)

private theorem ec98938_5036_1_252 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5036_1_146 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_15 ec98938_5036_1_11) :=
  fun (R : Real) ↦ ec98938_5036_1_185 R ec98938_5036_1_11 (ec98938_5036_1_146 R) ec98938_5036_1_69 (ec98938_5036_1_189 R)

private theorem ec98938_5036_1_255 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R) ec98938_5036_1_18 (ec98938_5036_1_101 R) :=
  fun (R : Real) ↦ ec98938_5036_1_203 R ec98938_5036_1_18 (ec98938_5036_1_138 R) (ec98938_5036_1_101 R) (ec98938_5036_1_199 R)

private theorem ec98938_5036_1_257 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R)) ec98938_5036_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_15 (nat_lit 1)) :=
  fun (R : Real) ↦ ec98938_5036_1_186 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec98938_5036_1_251 R)

private theorem ec98938_5036_1_260 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R) ec98938_5036_1_9 ec98938_5036_1_73 :=
  fun (R : Real) ↦ ec98938_5036_1_203 R ec98938_5036_1_9 R ec98938_5036_1_73 (ec98938_5036_1_255 R)

private theorem ec98938_5036_1_262 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R)) (ec98938_5036_1_146 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_30 ec98938_5036_1_14) :=
  fun (R : Real) ↦ ec98938_5036_1_223 R ec98938_5036_1_14 (ec98938_5036_1_146 R) (ec98938_5036_1_197 R) (ec98938_5036_1_230 R)

private theorem ec98938_5036_1_263 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R) ec98938_5036_1_16 (ec98938_5036_1_196 R) :=
  fun (R : Real) ↦ ec98938_5036_1_229 R ec98938_5036_1_16 (ec98938_5036_1_146 R) (ec98938_5036_1_196 R) (ec98938_5036_1_225 R)

private theorem ec98938_5036_1_264 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R) ec98938_5036_1_14 (ec98938_5036_1_197 R) :=
  fun (R : Real) ↦ ec98938_5036_1_224 R ec98938_5036_1_14 (ec98938_5036_1_146 R) (ec98938_5036_1_197 R) (ec98938_5036_1_230 R)

private theorem ec98938_5036_1_266 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_108 (ec98938_5036_1_265 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)

private theorem ec98938_5036_1_267 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_108 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)

private theorem ec98938_5036_1_269 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_108 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)

private theorem ec98938_5036_1_270 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)

private theorem ec98938_5036_1_271 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add k l) Bool.false :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_5036_1_268 R)

private theorem ec98938_5036_1_272 :
    ∀ (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.mul (Nat.succ n) k) s :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_5036_1_268 R)

private theorem ec98938_5036_1_273 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add k l) Bool.true :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_5036_1_268 R)

private theorem ec98938_5036_1_274 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5036_1_268 R)

private theorem ec98938_5036_1_275 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add k l) Bool.false :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_5036_1_268 R)

private theorem ec98938_5036_1_276 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5036_1_268 R)

private theorem ec98938_5036_1_277 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_5036_1_268 R)

private theorem ec98938_5036_1_278 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_5036_1_268 R)

private theorem ec98938_5036_1_279 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_188 R) (Nat.add (nat_lit 0) ec98938_5036_1_29) Bool.true :=
  fun (R : Real) ↦ ec98938_5036_1_192 R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5036_1_22 (nat_lit 0) ec98938_5036_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_5036_1_188 R)) (ec98938_5036_1_257 R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845

private theorem ec98938_5036_1_280 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) ec98938_5036_1_32 ec98938_5036_1_193 :=
  fun (R : Real) ↦ ec98938_5036_1_237 R ec98938_5036_1_32 (ec98938_5036_1_175 R) ec98938_5036_1_193 (ec98938_5036_1_240 R)

private theorem ec98938_5036_1_281 :
    ∀ (R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) ec98938_5036_1_112 ec98938_5036_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5036_1_268 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec98938_5036_1_112) (Nat.mul n ec98938_5036_1_132) :=
  fun (R : Real) ↦ ec98938_5036_1_278 R ec98938_5036_1_112 ec98938_5036_1_132

private theorem ec98938_5036_1_283 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R) ec98938_5036_1_4 ec98938_5036_1_71 :=
  fun (R : Real) ↦ ec98938_5036_1_229 R ec98938_5036_1_4 (ec98938_5036_1_174 R) ec98938_5036_1_71 (ec98938_5036_1_263 R)

private theorem ec98938_5036_1_284 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R) ec98938_5036_1_1 ec98938_5036_1_67 :=
  fun (R : Real) ↦ ec98938_5036_1_224 R ec98938_5036_1_1 (ec98938_5036_1_174 R) ec98938_5036_1_67 (ec98938_5036_1_264 R)

private theorem ec98938_5036_1_285 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) ec98938_5036_1_17 ec98938_5036_1_130 :=
  fun (R : Real) ↦ ec98938_5036_1_237 R ec98938_5036_1_17 ec98938_5036_1_112 ec98938_5036_1_130 (ec98938_5036_1_280 R)

private theorem ec98938_5036_1_286 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R)) ec98938_5036_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_26 (nat_lit 1)) :=
  fun (R : Real) ↦ ec98938_5036_1_226 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 136)) (ec98938_5036_1_283 R)

private theorem ec98938_5036_1_287 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) ec98938_5036_1_2 ec98938_5036_1_78 :=
  fun (R : Real) ↦ ec98938_5036_1_237 R ec98938_5036_1_2 ec98938_5036_1_39 ec98938_5036_1_78 (ec98938_5036_1_285 R)

private theorem ec98938_5036_1_288 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R)) ec98938_5036_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_47 (nat_lit 1)) :=
  fun (R : Real) ↦ ec98938_5036_1_239 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 440)) (ec98938_5036_1_287 R)

private theorem ec98938_5036_1_289 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_100 (ec98938_5036_1_259 R) :=
  fun (R : Real) ↦ ec98938_5036_1_270 R ec98938_5036_1_100 (ec98938_5036_1_175 R) (ec98938_5036_1_259 R) (ec98938_5036_1_266 R)

private theorem ec98938_5036_1_290 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_96 (ec98938_5036_1_256 R) :=
  fun (R : Real) ↦ ec98938_5036_1_270 R ec98938_5036_1_96 (ec98938_5036_1_143 R) (ec98938_5036_1_256 R) (ec98938_5036_1_289 R)

private theorem ec98938_5036_1_291 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_91 (ec98938_5036_1_250 R) :=
  fun (R : Real) ↦ ec98938_5036_1_270 R ec98938_5036_1_91 (ec98938_5036_1_154 R) (ec98938_5036_1_250 R) (ec98938_5036_1_290 R)

private theorem ec98938_5036_1_292 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)) (ec98938_5036_1_154 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_108 ec98938_5036_1_91) :=
  fun (R : Real) ↦ ec98938_5036_1_267 R ec98938_5036_1_91 (ec98938_5036_1_154 R) (ec98938_5036_1_250 R) (ec98938_5036_1_290 R)

private theorem ec98938_5036_1_293 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_75 (ec98938_5036_1_234 R) :=
  fun (R : Real) ↦ ec98938_5036_1_270 R ec98938_5036_1_75 (ec98938_5036_1_138 R) (ec98938_5036_1_234 R) (ec98938_5036_1_291 R)

private theorem ec98938_5036_1_294 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_61 (ec98938_5036_1_208 R) :=
  fun (R : Real) ↦ ec98938_5036_1_270 R ec98938_5036_1_61 (ec98938_5036_1_155 R) (ec98938_5036_1_208 R) (ec98938_5036_1_293 R)

private theorem ec98938_5036_1_295 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_31 ec98938_5036_1_191 :=
  fun (R : Real) ↦ ec98938_5036_1_270 R ec98938_5036_1_31 R ec98938_5036_1_191 (ec98938_5036_1_294 R)

private theorem ec98938_5036_1_296 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)) ec98938_5036_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_108 ec98938_5036_1_19) :=
  fun (R : Real) ↦ ec98938_5036_1_267 R ec98938_5036_1_19 ec98938_5036_1_112 ec98938_5036_1_129 (ec98938_5036_1_295 R)

private theorem ec98938_5036_1_297 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_19 ec98938_5036_1_129 :=
  fun (R : Real) ↦ ec98938_5036_1_270 R ec98938_5036_1_19 ec98938_5036_1_112 ec98938_5036_1_129 (ec98938_5036_1_295 R)

private theorem ec98938_5036_1_298 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) ec98938_5036_1_3 ec98938_5036_1_65 :=
  fun (R : Real) ↦ ec98938_5036_1_270 R ec98938_5036_1_3 ec98938_5036_1_39 ec98938_5036_1_65 (ec98938_5036_1_297 R)

private theorem ec98938_5036_1_299 :
    ∀ (R : Real), @LT.lt Real Real.instLT (ec98938_5036_1_48 ec98938_5036_1_121) (ec98938_5036_1_154 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add ec98938_5036_1_190 ec98938_5036_1_162) Bool.true :=
  fun (R : Real) ↦ ec98938_5036_1_273 R (ec98938_5036_1_48 ec98938_5036_1_121) (ec98938_5036_1_154 R) ec98938_5036_1_190 ec98938_5036_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_5036_1_268 R) ec98938_5036_1_39 ec98938_5036_1_121 ec98938_5036_1_119 ec98938_5036_1_142 (ec98938_5036_1_269 R ec98938_5036_1_3 ec98938_5036_1_39 ec98938_5036_1_65 (ec98938_5036_1_297 R)) (ec98938_5036_1_276 R ec98938_5036_1_112 ec98938_5036_1_134 (nat_lit 4) (ec98938_5036_1_269 R ec98938_5036_1_19 ec98938_5036_1_112 ec98938_5036_1_129 (ec98938_5036_1_295 R)))) (ec98938_5036_1_292 R)

private theorem ec98938_5036_1_300 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add ec98938_5036_1_210 ec98938_5036_1_217) (Bool.or Bool.false Bool.false) :=
  fun (R : Real) ↦ ec98938_5036_1_274 R ec98938_5036_1_210 ec98938_5036_1_217 Bool.false Bool.false (ec98938_5036_1_272 R ec98938_5036_1_205 Bool.false (nat_lit 99) (ec98938_5036_1_271 R (ec98938_5036_1_0 R) (ec98938_5036_1_138 R) ec98938_5036_1_151 ec98938_5036_1_159 (ec98938_5036_1_276 R R ec98938_5036_1_136 (nat_lit 4) (ec98938_5036_1_269 R ec98938_5036_1_31 R ec98938_5036_1_191 (ec98938_5036_1_294 R))) (ec98938_5036_1_267 R ec98938_5036_1_75 (ec98938_5036_1_138 R) (ec98938_5036_1_234 R) (ec98938_5036_1_291 R)) (ec98938_5036_1_198 R))) (ec98938_5036_1_272 R ec98938_5036_1_214 Bool.false (nat_lit 199) (ec98938_5036_1_275 R (ec98938_5036_1_154 R) (ec98938_5036_1_143 R) ec98938_5036_1_161 ec98938_5036_1_170 (ec98938_5036_1_269 R ec98938_5036_1_91 (ec98938_5036_1_154 R) (ec98938_5036_1_250 R) (ec98938_5036_1_290 R)) (ec98938_5036_1_267 R ec98938_5036_1_96 (ec98938_5036_1_143 R) (ec98938_5036_1_256 R) (ec98938_5036_1_289 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 (ec98938_5036_1_143 R)).2))

private theorem ec98938_5036_1_301 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) ec98938_5036_1_258 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add ec98938_5036_1_249 ec98938_5036_1_258) (Bool.or Bool.false Bool.true) :=
  fun (R : Real) ↦ ec98938_5036_1_274 R ec98938_5036_1_249 ec98938_5036_1_258 Bool.false Bool.true (ec98938_5036_1_300 R)

private theorem ec98938_5036_1_302 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add ec98938_5036_1_195 ec98938_5036_1_209) (Bool.or Bool.true Bool.false) :=
  fun (R : Real) ↦ ec98938_5036_1_274 R ec98938_5036_1_195 ec98938_5036_1_209 Bool.true Bool.false (ec98938_5036_1_272 R ec98938_5036_1_184 Bool.true (nat_lit 2) (ec98938_5036_1_273 R (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec98938_5036_1_22) ec98938_5036_1_120 ec98938_5036_1_118 ec98938_5036_1_139 (ec98938_5036_1_276 R ec98938_5036_1_22 ec98938_5036_1_113 (nat_lit 69) (ec98938_5036_1_269 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7228)) (ec98938_5036_1_298 R))) (ec98938_5036_1_281 R (nat_lit 100) (ec98938_5036_1_296 R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (ec98938_5036_1_272 R ec98938_5036_1_204 Bool.false (nat_lit 99) (ec98938_5036_1_271 R (ec98938_5036_1_138 R) (ec98938_5036_1_155 R) ec98938_5036_1_157 ec98938_5036_1_150 (ec98938_5036_1_269 R ec98938_5036_1_75 (ec98938_5036_1_138 R) (ec98938_5036_1_234 R) (ec98938_5036_1_291 R)) (ec98938_5036_1_267 R ec98938_5036_1_61 (ec98938_5036_1_155 R) (ec98938_5036_1_208 R) (ec98938_5036_1_293 R)) (ec98938_5036_1_149 R)))

private theorem ec98938_5036_1_303 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_268 R) (Nat.add ec98938_5036_1_147 ec98938_5036_1_246) (Bool.or Bool.false Bool.true) :=
  fun (R : Real) ↦ ec98938_5036_1_274 R ec98938_5036_1_147 ec98938_5036_1_246 Bool.false Bool.true (ec98938_5036_1_272 R ec98938_5036_1_133 Bool.false (nat_lit 99) (ec98938_5036_1_271 R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5036_1_39 (nat_lit 0) ec98938_5036_1_124 (ec98938_5036_1_277 R) (ec98938_5036_1_267 R ec98938_5036_1_3 ec98938_5036_1_39 ec98938_5036_1_65 (ec98938_5036_1_297 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))) (ec98938_5036_1_302 R)

private theorem ec98938_5036_1_304 :
    ∀ (R : Real), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R)) → @LT.lt Real Real.instLT (ec98938_5036_1_145 R) (ec98938_5036_1_174 R) :=
  fun (R : Real) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 (ec98938_5036_1_174 R) (ec98938_5036_1_145 R) h

private theorem ec98938_5036_1_305 :
    ∀ (R : Real), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5036_1_145 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5036_1_174 R)) :=
  fun (R : Real) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.false (ec98938_5036_1_145 R) (ec98938_5036_1_174 R) (ec98938_5036_1_304 R h) (ec98938_5036_1_148 R)

private theorem ec98938_5036_1_306 :
    ∀ (R : Real), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5036_1_174 R) :=
  fun (R : Real) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5036_1_145 R) (ec98938_5036_1_174 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5036_1_145 R) (ec98938_5036_1_148 R)) (ec98938_5036_1_304 R h)

private theorem ec98938_5036_1_307 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5036_1_188 R) (Nat.add ec98938_5036_1_56 ec98938_5036_1_57) Bool.true :=
  fun (R : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R))) ↦ ec98938_5036_1_192 R ec98938_5036_1_40 (ec98938_5036_1_146 R) ec98938_5036_1_56 ec98938_5036_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5036_1_188 R) ec98938_5036_1_22 ec98938_5036_1_28 (nat_lit 31) (ec98938_5036_1_185 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec98938_5036_1_251 R))) (ec98938_5036_1_186 R ec98938_5036_1_11 (ec98938_5036_1_146 R) ec98938_5036_1_69 (ec98938_5036_1_189 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R) (Nat.add ec98938_5036_1_127 ec98938_5036_1_168) ec98938_5036_1_40 (ec98938_5036_1_146 R) (Nat.mul (nat_lit 31) ec98938_5036_1_46) (ec98938_5036_1_44 ec98938_5036_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_5036_1_227 R) ec98938_5036_1_22 ec98938_5036_1_46 (nat_lit 31) (ec98938_5036_1_286 R)) (ec98938_5036_1_228 R ec98938_5036_1_16 (ec98938_5036_1_146 R) (ec98938_5036_1_196 R) (ec98938_5036_1_225 R)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5036_1_227 R) ec98938_5036_1_127 ec98938_5036_1_168 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_5036_1_227 R) ec98938_5036_1_45 (ec98938_5036_1_174 R) ec98938_5036_1_70 ec98938_5036_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5036_1_227 R) ec98938_5036_1_22 ec98938_5036_1_59 (nat_lit 32) (ec98938_5036_1_228 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 136)) (ec98938_5036_1_283 R))) (ec98938_5036_1_226 R ec98938_5036_1_4 (ec98938_5036_1_174 R) ec98938_5036_1_71 (ec98938_5036_1_263 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 (ec98938_5036_1_174 R) ec98938_5036_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98938_5036_1_174 R) ec98938_5036_1_45) (ec98938_5036_1_175 R) ec98938_5036_1_160 (ec98938_5036_1_12 (nat_lit 5) (ec98938_5036_1_174 R) ec98938_5036_1_22 (ec98938_5036_1_306 R h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R) (Nat.add ec98938_5036_1_194 ec98938_5036_1_187) ec98938_5036_1_160 (ec98938_5036_1_175 R) (Nat.add ec98938_5036_1_92 ec98938_5036_1_99) (ec98938_5036_1_63 ec98938_5036_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_5036_1_238 R) ec98938_5036_1_39 ec98938_5036_1_122 ec98938_5036_1_92 ec98938_5036_1_99 (ec98938_5036_1_239 R ec98938_5036_1_2 ec98938_5036_1_39 ec98938_5036_1_78 (ec98938_5036_1_285 R)) (ec98938_5036_1_243 R ec98938_5036_1_112 ec98938_5036_1_95 (nat_lit 5) (ec98938_5036_1_239 R ec98938_5036_1_17 ec98938_5036_1_112 ec98938_5036_1_130 (ec98938_5036_1_280 R)))) (ec98938_5036_1_236 R ec98938_5036_1_32 (ec98938_5036_1_175 R) ec98938_5036_1_193 (ec98938_5036_1_240 R)) (nat_lit 9) ((by decide +kernel)) (ec98938_5036_1_245 R ec98938_5036_1_194 ec98938_5036_1_187 Bool.true Bool.true (ec98938_5036_1_245 R ec98938_5036_1_104 ec98938_5036_1_164 Bool.false Bool.true (ec98938_5036_1_244 R ec98938_5036_1_94 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5036_1_238 R) ec98938_5036_1_39 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5036_1_85 (nat_lit 0) (ec98938_5036_1_236 R ec98938_5036_1_2 ec98938_5036_1_39 ec98938_5036_1_78 (ec98938_5036_1_285 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_5036_1_238 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec98938_5036_1_39 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)))) (ec98938_5036_1_244 R ec98938_5036_1_158 Bool.true (nat_lit 4) (ec98938_5036_1_242 R ec98938_5036_1_123 ec98938_5036_1_43 ec98938_5036_1_102 ec98938_5036_1_87 (ec98938_5036_1_241 R ec98938_5036_1_112 ec98938_5036_1_97 (nat_lit 10) (ec98938_5036_1_236 R ec98938_5036_1_17 ec98938_5036_1_112 ec98938_5036_1_130 (ec98938_5036_1_280 R))) (ec98938_5036_1_243 R ec98938_5036_1_22 ec98938_5036_1_80 (nat_lit 7) (ec98938_5036_1_288 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171 (Nat.add ec98938_5036_1_64 ec98938_5036_1_55) ec98938_5036_1_123 ec98938_5036_1_43 (Nat.mul (nat_lit 10) ec98938_5036_1_58) (Nat.mul (nat_lit 7) ec98938_5036_1_34) (ec98938_5036_1_182 ec98938_5036_1_112 ec98938_5036_1_58 (nat_lit 10) (ec98938_5036_1_179 ec98938_5036_1_8 ec98938_5036_1_112 ec98938_5036_1_68 ec98938_5036_1_177)) (ec98938_5036_1_181 ec98938_5036_1_22 ec98938_5036_1_34 (nat_lit 7) (ec98938_5036_1_178 (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec98938_5036_1_247)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec98938_5036_1_176 ec98938_5036_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec98938_5036_1_22) ec98938_5036_1_64 ec98938_5036_1_55 (ec98938_5036_1_181 ec98938_5036_1_112 ec98938_5036_1_54 (nat_lit 100) (ec98938_5036_1_178 ec98938_5036_1_8 ec98938_5036_1_112 ec98938_5036_1_68 ec98938_5036_1_177)) (ec98938_5036_1_182 ec98938_5036_1_22 ec98938_5036_1_27 (nat_lit 70) (ec98938_5036_1_179 (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec98938_5036_1_247)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.2))))) (ec98938_5036_1_245 R ec98938_5036_1_163 ec98938_5036_1_98 Bool.true Bool.true (ec98938_5036_1_244 R ec98938_5036_1_156 Bool.true (nat_lit 9) (ec98938_5036_1_242 R ec98938_5036_1_38 (ec98938_5036_1_175 R) ec98938_5036_1_89 ec98938_5036_1_103 (ec98938_5036_1_241 R ec98938_5036_1_22 ec98938_5036_1_66 (nat_lit 4) (ec98938_5036_1_236 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 440)) (ec98938_5036_1_287 R))) (ec98938_5036_1_239 R ec98938_5036_1_32 (ec98938_5036_1_175 R) ec98938_5036_1_193 (ec98938_5036_1_240 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 ec98938_5036_1_38 (ec98938_5036_1_155 R) (ec98938_5036_1_175 R) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec98938_5036_1_38 (ec98938_5036_1_138 R) (ec98938_5036_1_155 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R) (Nat.add ec98938_5036_1_131 ec98938_5036_1_137) ec98938_5036_1_38 (ec98938_5036_1_138 R) (Nat.mul (nat_lit 4) ec98938_5036_1_49) (ec98938_5036_1_42 ec98938_5036_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_5036_1_202 R) ec98938_5036_1_22 ec98938_5036_1_49 (nat_lit 4) (ec98938_5036_1_200 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec98938_5036_1_260 R))) (ec98938_5036_1_201 R ec98938_5036_1_18 (ec98938_5036_1_138 R) (ec98938_5036_1_101 R) (ec98938_5036_1_199 R)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5036_1_202 R) ec98938_5036_1_131 ec98938_5036_1_137 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_5036_1_202 R) ec98938_5036_1_114 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5036_1_202 R) ec98938_5036_1_22 R ec98938_5036_1_60 ec98938_5036_1_72 (ec98938_5036_1_201 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec98938_5036_1_260 R)) (ec98938_5036_1_200 R ec98938_5036_1_9 R ec98938_5036_1_73 (ec98938_5036_1_255 R)) hR)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_5036_1_202 R) (ec98938_5036_1_0 R) (ec98938_5036_1_138 R) ec98938_5036_1_83 ec98938_5036_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5036_1_202 R) R ec98938_5036_1_76 (nat_lit 4) (ec98938_5036_1_201 R ec98938_5036_1_9 R ec98938_5036_1_73 (ec98938_5036_1_255 R))) (ec98938_5036_1_200 R ec98938_5036_1_18 (ec98938_5036_1_138 R) (ec98938_5036_1_101 R) (ec98938_5036_1_199 R)) (ec98938_5036_1_198 R)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 (ec98938_5036_1_155 R) (ec98938_5036_1_138 R) (ec98938_5036_1_149 R))) (ec98938_5036_1_305 R h)))) (ec98938_5036_1_244 R ec98938_5036_1_88 Bool.true (nat_lit 4) (ec98938_5036_1_242 R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5036_1_22 (nat_lit 0) ec98938_5036_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_5036_1_238 R)) (ec98938_5036_1_288 R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_5036_1_227 R) (ec98938_5036_1_174 R) (ec98938_5036_1_169 R) ec98938_5036_1_77 ec98938_5036_1_116 (ec98938_5036_1_228 R ec98938_5036_1_4 (ec98938_5036_1_174 R) ec98938_5036_1_71 (ec98938_5036_1_263 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_5036_1_227 R) ec98938_5036_1_22 (ec98938_5036_1_146 R) ec98938_5036_1_46 ec98938_5036_1_90 (ec98938_5036_1_286 R) (ec98938_5036_1_226 R ec98938_5036_1_16 (ec98938_5036_1_146 R) (ec98938_5036_1_196 R) (ec98938_5036_1_225 R))) (ec98938_5036_1_165 R))))

private theorem ec98938_5036_1_308 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R)) → False :=
  fun (R : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R) (Nat.add ec98938_5036_1_261 ec98938_5036_1_282) (ec98938_5036_1_274 R ec98938_5036_1_261 ec98938_5036_1_282 Bool.true Bool.true (ec98938_5036_1_274 R ec98938_5036_1_248 ec98938_5036_1_253 Bool.true Bool.true (ec98938_5036_1_274 R ec98938_5036_1_233 ec98938_5036_1_135 Bool.false Bool.true (ec98938_5036_1_272 R ec98938_5036_1_222 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5036_1_268 R) (ec98938_5036_1_175 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5036_1_154 R) ec98938_5036_1_117) ec98938_5036_1_172 ec98938_5036_1_206 (ec98938_5036_1_269 R ec98938_5036_1_100 (ec98938_5036_1_175 R) (ec98938_5036_1_259 R) (ec98938_5036_1_266 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_5036_1_268 R) (ec98938_5036_1_154 R) ec98938_5036_1_117 ec98938_5036_1_162 ec98938_5036_1_140 (ec98938_5036_1_292 R) (ec98938_5036_1_281 R (nat_lit 1) (ec98938_5036_1_296 R))) (ec98938_5036_1_12 (nat_lit 1) (ec98938_5036_1_174 R) (ec98938_5036_1_146 R) (ec98938_5036_1_306 R h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R) (Nat.add ec98938_5036_1_166 ec98938_5036_1_128) (ec98938_5036_1_174 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98938_5036_1_146 R)) (ec98938_5036_1_35 ec98938_5036_1_1) (Nat.mul (nat_lit 2) ec98938_5036_1_93) (ec98938_5036_1_223 R ec98938_5036_1_1 (ec98938_5036_1_174 R) ec98938_5036_1_67 (ec98938_5036_1_264 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5036_1_231 R) (ec98938_5036_1_146 R) ec98938_5036_1_93 (nat_lit 2) (ec98938_5036_1_232 R ec98938_5036_1_14 (ec98938_5036_1_146 R) (ec98938_5036_1_197 R) (ec98938_5036_1_230 R))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5036_1_231 R) ec98938_5036_1_166 ec98938_5036_1_128 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_5036_1_231 R) (ec98938_5036_1_174 R) (ec98938_5036_1_169 R) ec98938_5036_1_74 ec98938_5036_1_126 (ec98938_5036_1_232 R ec98938_5036_1_1 (ec98938_5036_1_174 R) ec98938_5036_1_67 (ec98938_5036_1_264 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_5036_1_231 R) ec98938_5036_1_22 (ec98938_5036_1_146 R) ec98938_5036_1_52 ec98938_5036_1_86 (ec98938_5036_1_223 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec98938_5036_1_284 R)) (ec98938_5036_1_262 R)) (ec98938_5036_1_165 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5036_1_231 R) ec98938_5036_1_22 (ec98938_5036_1_146 R) ec98938_5036_1_51 ec98938_5036_1_86 (ec98938_5036_1_232 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec98938_5036_1_284 R)) (ec98938_5036_1_262 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R) (ec98938_5036_1_111 ec98938_5036_1_82) ec98938_5036_1_22 (ec98938_5036_1_146 R) ec98938_5036_1_29 ec98938_5036_1_53 (ec98938_5036_1_257 R) (ec98938_5036_1_252 R) (nat_lit 0) ((by decide +kernel)) Bool.true (ec98938_5036_1_216 R ec98938_5036_1_82 Bool.true Bool.true (ec98938_5036_1_307 R hR h) (ec98938_5036_1_207 R (nat_lit 29) (ec98938_5036_1_279 R)))))))))) (ec98938_5036_1_272 R ec98938_5036_1_125 Bool.true (nat_lit 206) (ec98938_5036_1_273 R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5036_1_22 (nat_lit 0) ec98938_5036_1_115 (ec98938_5036_1_277 R) (ec98938_5036_1_267 R (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7228)) (ec98938_5036_1_298 R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (ec98938_5036_1_303 R)) (ec98938_5036_1_301 R (ec98938_5036_1_274 R ec98938_5036_1_213 ec98938_5036_1_254 Bool.false Bool.true (ec98938_5036_1_272 R ec98938_5036_1_211 Bool.false (nat_lit 199) (ec98938_5036_1_275 R (ec98938_5036_1_143 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) R) ec98938_5036_1_167 ec98938_5036_1_153 (ec98938_5036_1_269 R ec98938_5036_1_96 (ec98938_5036_1_143 R) (ec98938_5036_1_256 R) (ec98938_5036_1_289 R)) (ec98938_5036_1_278 R R ec98938_5036_1_141 (nat_lit 2) (ec98938_5036_1_267 R ec98938_5036_1_31 R ec98938_5036_1_191 (ec98938_5036_1_294 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 (ec98938_5036_1_143 R) R Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec98938_5036_1_107 R Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 2)))))) (ec98938_5036_1_274 R ec98938_5036_1_215 ec98938_5036_1_219 Bool.true Bool.true (ec98938_5036_1_272 R ec98938_5036_1_212 Bool.true (nat_lit 99) (ec98938_5036_1_273 R (ec98938_5036_1_155 R) (ec98938_5036_1_175 R) ec98938_5036_1_152 ec98938_5036_1_173 (ec98938_5036_1_269 R ec98938_5036_1_61 (ec98938_5036_1_155 R) (ec98938_5036_1_208 R) (ec98938_5036_1_293 R)) (ec98938_5036_1_267 R ec98938_5036_1_100 (ec98938_5036_1_175 R) (ec98938_5036_1_259 R) (ec98938_5036_1_266 R)) (ec98938_5036_1_305 R h))) (ec98938_5036_1_272 R ec98938_5036_1_218 Bool.true (nat_lit 99) (ec98938_5036_1_299 R (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_s845 Bool.false Bool.false Bool.false (nat_lit 4) (nat_lit 0) ec98938_5036_1_22 (ec98938_5036_1_146 R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R) (ec98938_5036_1_111 ec98938_5036_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) ec98938_5036_1_22) (ec98938_5036_1_146 R) (Nat.mul (nat_lit 16) ec98938_5036_1_29) ec98938_5036_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_5036_1_188 R) ec98938_5036_1_22 ec98938_5036_1_29 (nat_lit 16) (ec98938_5036_1_257 R)) (ec98938_5036_1_252 R) (nat_lit 0) ((by decide +kernel)) (ec98938_5036_1_216 R ec98938_5036_1_81 Bool.true Bool.true (ec98938_5036_1_307 R hR h) (ec98938_5036_1_207 R (nat_lit 14) (ec98938_5036_1_279 R))))))))))) ((by decide +kernel))

private theorem ec98938_5534_1_9 :
    ∀ (R x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 32)) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 32)) y) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_s845 R (nat_lit 32)

private theorem ec98938_5534_1_19 :
    ∀ (s : Nat), @Eq Real (ec98938_5534_1_12 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_12 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec98938_5534_1_12 s)

private theorem ec98938_5534_1_20 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_12 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_12 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 (ec98938_5534_1_12 s)

private theorem ec98938_5534_1_36 :
    ∀ (s : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_12 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (ec98938_5534_1_12 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_12 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec98938_5534_1_12 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_12 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (ec98938_5534_1_12 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_12 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec98938_5534_1_12 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_12 s) → @LE.le Real Real.instLE (ec98938_5534_1_12 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_12 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_12 s)))))))))))))) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false R (ec98938_5534_1_12 s)

private theorem ec98938_5534_1_39 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec98938_5534_1_17) (@Nat.cast Real Real.instNatCast s)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec98938_5534_1_17) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast s)) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec98938_5534_1_17 s hs

private theorem ec98938_5534_1_41 :
    ∀ (y : Real), @LE.le Real Real.instLE ec98938_5534_1_28 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec98938_5534_1_28 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec98938_5534_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false ec98938_5534_1_28

private theorem ec98938_5534_1_49 :
    ∀ (R b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec98938_5534_1_28 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R ec98938_5534_1_28) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R c) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_s845 R ec98938_5534_1_28

private theorem ec98938_5534_1_52 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_5534_1_35) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec98938_5534_1_35

private theorem ec98938_5534_1_54 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_5534_1_35) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec98938_5534_1_35 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec98938_5534_1_35

private theorem ec98938_5534_1_57 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_5534_1_35) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec98938_5534_1_35

private theorem ec98938_5534_1_62 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_5534_1_35) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec98938_5534_1_35

private theorem ec98938_5534_1_63 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_5534_1_35), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 s ec98938_5534_1_35 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec98938_5534_1_35

private theorem ec98938_5534_1_64 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_38 → @LE.le Real Real.instLE ec98938_5534_1_38 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_38

private theorem ec98938_5534_1_66 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec98938_5534_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R) :=
  fun (R : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_41 R hR OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845

private theorem ec98938_5534_1_78 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R :=
  fun (R : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_28 R OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hR

private theorem ec98938_5534_1_80 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_5534_1_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)

private theorem ec98938_5534_1_119 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec98938_5534_1_101 (ec98938_5534_1_12 s)) (ec98938_5534_1_12 s) Bool.false (nat_lit 32) (nat_lit 1) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec98938_5534_1_101 (ec98938_5534_1_12 s) Bool.false (nat_lit 32) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 32))

private theorem ec98938_5534_1_124 :
    ∀ (s : Nat), @Eq Real (ec98938_5534_1_122 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec98938_5534_1_122 s)

private theorem ec98938_5534_1_127 :
    ∀ (s : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_122 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_122 s) → @LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_122 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_122 s) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_122 s) → @LE.le Real Real.instLE (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_122 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_122 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R))))))))))))) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec98938_5534_1_122 s) R

private theorem ec98938_5534_1_129 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_43 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_5534_1_43 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec98938_5534_1_43 ec98938_5534_1_28 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec98938_5534_1_17))

private theorem ec98938_5534_1_136 :
    ∀ (s : Nat) (R : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_122 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_122 s) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_122 s) → @LE.le Real Real.instLE (ec98938_5534_1_122 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_122 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_122 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_122 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R))))))))) :=
  fun (s : Nat) (R : Real) ↦ (ec98938_5534_1_127 s R).2.2.2.2

private theorem ec98938_5534_1_140 :
    ∀ (R J : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec98938_5534_1_134 R J))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98938_5534_1_134 R J))) (ec98938_5534_1_134 R J)) :=
  fun (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 (ec98938_5534_1_134 R J)

private theorem ec98938_5534_1_147 :
    ∀ (s : Nat) (R : Real), @Eq Real (ec98938_5534_1_145 s R) (ec98938_5534_1_145 s R) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec98938_5534_1_145 s R)

private theorem ec98938_5534_1_157 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_35 d) :=
  fun (s : Nat) ↦ ec98938_5534_1_52 (ec98938_5534_1_137 s)

private theorem ec98938_5534_1_158 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_35 d) :=
  fun (s : Nat) ↦ ec98938_5534_1_62 (ec98938_5534_1_137 s)

private theorem ec98938_5534_1_159 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s) ec98938_5534_1_35 (ec98938_5534_1_137 s) :=
  fun (s : Nat) ↦ ec98938_5534_1_63 (ec98938_5534_1_137 s)

private theorem ec98938_5534_1_161 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s) d t :=
  fun (s : Nat) ↦ ec98938_5534_1_57 (ec98938_5534_1_137 s)

private theorem ec98938_5534_1_162 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_156 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_156 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_156 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5534_1_156 s)

private theorem ec98938_5534_1_168 :
    ∀ (s : Nat) (R J : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec98938_5534_1_165 s R J))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98938_5534_1_165 s R J))) (ec98938_5534_1_165 s R J)) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 (ec98938_5534_1_165 s R J)

private theorem ec98938_5534_1_170 :
    ∀ (s : Nat) (R J : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec98938_5534_1_165 s R J)) :=
  fun (s : Nat) (R J : Real) ↦ (ec98938_5534_1_168 s R J).1

private theorem ec98938_5534_1_173 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R) d t :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_57 (ec98938_5534_1_149 s R)

private theorem ec98938_5534_1_174 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_35 d) :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_62 (ec98938_5534_1_149 s R)

private theorem ec98938_5534_1_175 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R) ec98938_5534_1_35 (ec98938_5534_1_149 s R) :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_63 (ec98938_5534_1_149 s R)

private theorem ec98938_5534_1_177 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_35 d) :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_52 (ec98938_5534_1_149 s R)

private theorem ec98938_5534_1_181 :
    ∀ (s : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_180 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_5534_1_180 s R)

private theorem ec98938_5534_1_182 :
    ∀ (s : Nat) (R : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_180 s R) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_180 s R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_180 s R) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5534_1_180 s R)

private theorem ec98938_5534_1_184 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_22 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s)

private theorem ec98938_5534_1_187 :
    ∀ (s : Nat) (R y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_180 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_180 s R) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_180 s R) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5534_1_180 s R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec98938_5534_1_190 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s) ec98938_5534_1_22 (ec98938_5534_1_160 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s)

private theorem ec98938_5534_1_191 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_22 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s)

private theorem ec98938_5534_1_194 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_193 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_5534_1_193 s)

private theorem ec98938_5534_1_195 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_193 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_5534_1_193 s)

private theorem ec98938_5534_1_203 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_12 s) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_43 (ec98938_5534_1_12 s) ec98938_5534_1_129 (ec98938_5534_1_39 s hs).1

private theorem ec98938_5534_1_220 :
    ∀ (s : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_193 s) ec98938_5534_1_75 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_193 s) (Nat.mul (Nat.succ n) ec98938_5534_1_75) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_5534_1_193 s) ec98938_5534_1_75

private theorem ec98938_5534_1_224 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s) ec98938_5534_1_37 (ec98938_5534_1_206 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s)

private theorem ec98938_5534_1_225 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s)

private theorem ec98938_5534_1_226 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_37 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s)

private theorem ec98938_5534_1_227 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_37 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s)

private theorem ec98938_5534_1_230 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec98938_5534_1_122 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 32) (ec98938_5534_1_12 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 (ec98938_5534_1_122 s) (ec98938_5534_1_12 s) Bool.false (nat_lit 32) (nat_lit 0) (ec98938_5534_1_119 s)

private theorem ec98938_5534_1_239 :
    ∀ (s : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (ec98938_5534_1_12 s)) :=
  fun (s : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (ec98938_5534_1_36 s R).1 (ec98938_5534_1_78 R hR) (ec98938_5534_1_203 s hs)

private theorem ec98938_5534_1_253 :
    ∀ (s : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_193 s) ec98938_5534_1_89 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_193 s) ec98938_5534_1_99 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_193 s) (Nat.add ec98938_5534_1_89 ec98938_5534_1_99) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5534_1_193 s) ec98938_5534_1_89 ec98938_5534_1_99

private theorem ec98938_5534_1_265 :
    ∀ (s : Nat) (R J : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_139 R J) → @LE.le Real Real.instLE (ec98938_5534_1_231 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_5534_1_139 R J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_231 s R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_5534_1_139 R J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec98938_5534_1_231 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_139 R J) → @LE.le Real Real.instLE (ec98938_5534_1_139 R J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_231 s R) → @LE.le Real Real.instLE (ec98938_5534_1_231 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_139 R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_231 s R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_139 R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_231 s R))))))))) :=
  fun (s : Nat) (R J : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)).2.2.2.2.2

private theorem ec98938_5534_1_274 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s) ec98938_5534_1_16 ec98938_5534_1_109 :=
  fun (s : Nat) ↦ ec98938_5534_1_161 s ec98938_5534_1_16 (ec98938_5534_1_12 s) ec98938_5534_1_109 (ec98938_5534_1_159 s)

private theorem ec98938_5534_1_282 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R) ec98938_5534_1_16 (ec98938_5534_1_123 s R) :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_173 s R ec98938_5534_1_16 (ec98938_5534_1_6 R) (ec98938_5534_1_123 s R) (ec98938_5534_1_175 s R)

private theorem ec98938_5534_1_289 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s) ec98938_5534_1_3 (ec98938_5534_1_131 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s) ec98938_5534_1_3 (ec98938_5534_1_12 s) (ec98938_5534_1_131 s) (ec98938_5534_1_190 s)

private theorem ec98938_5534_1_290 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s)) (ec98938_5534_1_12 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_22 ec98938_5534_1_3) :=
  fun (s : Nat) ↦ ec98938_5534_1_184 s ec98938_5534_1_3 (ec98938_5534_1_12 s) (ec98938_5534_1_131 s) (ec98938_5534_1_190 s)

private theorem ec98938_5534_1_307 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s) ec98938_5534_1_18 (ec98938_5534_1_164 s) :=
  fun (s : Nat) ↦ ec98938_5534_1_225 s ec98938_5534_1_18 (ec98938_5534_1_12 s) (ec98938_5534_1_164 s) (ec98938_5534_1_224 s)

private theorem ec98938_5534_1_308 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_137 s) ec98938_5534_1_0 ec98938_5534_1_77 :=
  fun (s : Nat) ↦ ec98938_5534_1_161 s ec98938_5534_1_0 ec98938_5534_1_43 ec98938_5534_1_77 (ec98938_5534_1_274 s)

private theorem ec98938_5534_1_312 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_5534_1_35 (ec98938_5534_1_149 s R) ec98938_5534_1_0 (ec98938_5534_1_67 s) :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_173 s R ec98938_5534_1_0 (ec98938_5534_1_88 s R) (ec98938_5534_1_67 s) (ec98938_5534_1_282 s R)

private theorem ec98938_5534_1_317 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_122 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_22 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec98938_5534_1_191 s (nat_lit 1) (ec98938_5534_1_122 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132)) (ec98938_5534_1_289 s)

private theorem ec98938_5534_1_332 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s) ec98938_5534_1_2 ec98938_5534_1_65 :=
  fun (s : Nat) ↦ ec98938_5534_1_225 s ec98938_5534_1_2 (ec98938_5534_1_122 s) ec98938_5534_1_65 (ec98938_5534_1_307 s)

private theorem ec98938_5534_1_346 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_193 s) (Nat.add ec98938_5534_1_73 ec98938_5534_1_31) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_5534_1_193 s) (ec98938_5534_1_26 s) (ec98938_5534_1_122 s) ec98938_5534_1_73 ec98938_5534_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5534_1_193 s) (ec98938_5534_1_12 s) ec98938_5534_1_55 (nat_lit 32) (ec98938_5534_1_191 s ec98938_5534_1_3 (ec98938_5534_1_12 s) (ec98938_5534_1_131 s) (ec98938_5534_1_190 s))) (ec98938_5534_1_184 s (nat_lit 1) (ec98938_5534_1_122 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132)) (ec98938_5534_1_289 s)) (ec98938_5534_1_230 s)

private theorem ec98938_5534_1_351 :
    ∀ (s : Nat) (R : Real), @Eq Real (ec98938_5534_1_50 R (ec98938_5534_1_122 s)) (ec98938_5534_1_143 s R) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec98938_5534_1_50 R (ec98938_5534_1_122 s)) (ec98938_5534_1_143 s R) (ec98938_5534_1_185 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 R (ec98938_5534_1_122 s) (ec98938_5534_1_90 R) (ec98938_5534_1_153 s) (ec98938_5534_1_185 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (ec98938_5534_1_124 s) (ec98938_5534_1_49 R (ec98938_5534_1_153 s) (ec98938_5534_1_153 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 (ec98938_5534_1_153 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec98938_5534_1_122 s) R (ec98938_5534_1_153 s) (ec98938_5534_1_90 R) (ec98938_5534_1_185 s R) (ec98938_5534_1_124 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 R (ec98938_5534_1_153 s) ec98938_5534_1_28 (ec98938_5534_1_153 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 (ec98938_5534_1_153 s))))

private theorem ec98938_5534_1_363 :
    ∀ (s : Nat) (R J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 d) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

private theorem ec98938_5534_1_364 :
    ∀ (s : Nat) (R J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 d) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

private theorem ec98938_5534_1_365 :
    ∀ (s : Nat) (R J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) d t :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

private theorem ec98938_5534_1_367 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

private theorem ec98938_5534_1_368 :
    ∀ (s : Nat) (R J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_369 :
    ∀ (s : Nat) (R J : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_370 :
    ∀ (s : Nat) (R J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_371 :
    ∀ (s : Nat) (R J : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_372 :
    ∀ (s : Nat) (R J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_373 :
    ∀ (s : Nat) (R J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_374 :
    ∀ (s : Nat) (R J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_375 :
    ∀ (s : Nat) (R J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_376 :
    ∀ (s : Nat) (R J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_377 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_378 :
    ∀ (s : Nat) (R J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add k l) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_381 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_163 (ec98938_5534_1_360 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_163 ec98938_5534_1_13 (ec98938_5534_1_360 s R J) (ec98938_5534_1_367 s R J)

private theorem ec98938_5534_1_382 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_154 (ec98938_5534_1_359 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_154 (ec98938_5534_1_151 s R) (ec98938_5534_1_359 s R J) (ec98938_5534_1_381 s R J)

private theorem ec98938_5534_1_383 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_150 (ec98938_5534_1_357 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_150 (ec98938_5534_1_116 R) (ec98938_5534_1_357 s R J) (ec98938_5534_1_382 s R J)

private theorem ec98938_5534_1_384 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) R) ec98938_5534_1_219 → @Eq Real (ec98938_5534_1_116 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_257 ec98938_5534_1_219) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_368 s R J (ec98938_5534_1_116 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) R) ec98938_5534_1_257 ec98938_5534_1_219 (ec98938_5534_1_363 s R J ec98938_5534_1_150 (ec98938_5534_1_116 R) (ec98938_5534_1_357 s R J) (ec98938_5534_1_382 s R J))

private theorem ec98938_5534_1_385 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_146 (ec98938_5534_1_356 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_146 (ec98938_5534_1_6 R) (ec98938_5534_1_356 s R J) (ec98938_5534_1_383 s R J)

private theorem ec98938_5534_1_386 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_6 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_146) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_146 (ec98938_5534_1_6 R) (ec98938_5534_1_356 s R J) (ec98938_5534_1_383 s R J)

private theorem ec98938_5534_1_387 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_6 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_146) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_146 (ec98938_5534_1_6 R) (ec98938_5534_1_356 s R J) (ec98938_5534_1_383 s R J)

private theorem ec98938_5534_1_388 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_126 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_141) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_141 (ec98938_5534_1_126 s) (ec98938_5534_1_355 s R J) (ec98938_5534_1_385 s R J)

private theorem ec98938_5534_1_390 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_141 (ec98938_5534_1_355 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_141 (ec98938_5534_1_126 s) (ec98938_5534_1_355 s R J) (ec98938_5534_1_385 s R J)

private theorem ec98938_5534_1_391 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_6 R)) ec98938_5534_1_254 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_126 s) (ec98938_5534_1_6 R))) (Nat.add ec98938_5534_1_250 ec98938_5534_1_254) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_375 s R J (ec98938_5534_1_126 s) (ec98938_5534_1_6 R) ec98938_5534_1_250 ec98938_5534_1_254 (ec98938_5534_1_388 s R J)

private theorem ec98938_5534_1_392 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_148 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_138) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_138 (ec98938_5534_1_148 s R) (ec98938_5534_1_354 s R J) (ec98938_5534_1_390 s R J)

private theorem ec98938_5534_1_393 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_138 (ec98938_5534_1_354 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_138 (ec98938_5534_1_148 s R) (ec98938_5534_1_354 s R J) (ec98938_5534_1_390 s R J)

private theorem ec98938_5534_1_394 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_148 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_138) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_138 (ec98938_5534_1_148 s R) (ec98938_5534_1_354 s R J) (ec98938_5534_1_390 s R J)

private theorem ec98938_5534_1_395 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98938_5534_1_148 s R))) (Nat.mul (nat_lit 65536) ec98938_5534_1_249) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_376 s R J (ec98938_5534_1_148 s R) ec98938_5534_1_249 (nat_lit 65536) (ec98938_5534_1_392 s R J)

private theorem ec98938_5534_1_396 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_128 (ec98938_5534_1_352 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_128 (ec98938_5534_1_155 s R) (ec98938_5534_1_352 s R J) (ec98938_5534_1_393 s R J)

private theorem ec98938_5534_1_397 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_155 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_128) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_128 (ec98938_5534_1_155 s R) (ec98938_5534_1_352 s R J) (ec98938_5534_1_393 s R J)

private theorem ec98938_5534_1_398 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_155 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_128) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_128 (ec98938_5534_1_155 s R) (ec98938_5534_1_352 s R J) (ec98938_5534_1_393 s R J)

private theorem ec98938_5534_1_399 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_143 s R) ec98938_5534_1_48) ec98938_5534_1_275 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98938_5534_1_148 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_143 s R) ec98938_5534_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_252 ec98938_5534_1_275) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_378 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98938_5534_1_148 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_143 s R) ec98938_5534_1_48) ec98938_5534_1_252 ec98938_5534_1_275 (ec98938_5534_1_395 s R J)

private theorem ec98938_5534_1_400 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_151 s R) ec98938_5534_1_259 → @Eq Real (ec98938_5534_1_155 s R) (ec98938_5534_1_151 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_247 ec98938_5534_1_259) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_368 s R J (ec98938_5534_1_155 s R) (ec98938_5534_1_151 s R) ec98938_5534_1_247 ec98938_5534_1_259 (ec98938_5534_1_397 s R J)

private theorem ec98938_5534_1_402 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_25 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_125) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_125 (ec98938_5534_1_25 s) (ec98938_5534_1_350 s R J) (ec98938_5534_1_396 s R J)

private theorem ec98938_5534_1_403 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_125 (ec98938_5534_1_350 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_125 (ec98938_5534_1_25 s) (ec98938_5534_1_350 s R J) (ec98938_5534_1_396 s R J)

private theorem ec98938_5534_1_405 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_155 s R) ec98938_5534_1_246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_25 s) (ec98938_5534_1_155 s R)) (Nat.add ec98938_5534_1_245 ec98938_5534_1_246) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_372 s R J (ec98938_5534_1_25 s) (ec98938_5534_1_155 s R) ec98938_5534_1_245 ec98938_5534_1_246 (ec98938_5534_1_402 s R J)

private theorem ec98938_5534_1_406 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_120 (ec98938_5534_1_348 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_120 (ec98938_5534_1_134 R J) (ec98938_5534_1_348 s R J) (ec98938_5534_1_403 s R J)

private theorem ec98938_5534_1_407 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_134 R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_120) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_120 (ec98938_5534_1_134 R J) (ec98938_5534_1_348 s R J) (ec98938_5534_1_403 s R J)

private theorem ec98938_5534_1_408 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_134 R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_120) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_120 (ec98938_5534_1_134 R J) (ec98938_5534_1_348 s R J) (ec98938_5534_1_403 s R J)

private theorem ec98938_5534_1_409 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_116 R)) ec98938_5534_1_302 → @Eq Real (ec98938_5534_1_134 R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_116 R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_242 ec98938_5534_1_302) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_368 s R J (ec98938_5534_1_134 R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_116 R)) ec98938_5534_1_242 ec98938_5534_1_302 (ec98938_5534_1_407 s R J)

private theorem ec98938_5534_1_410 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_143 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_115) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_115 (ec98938_5534_1_143 s R) (ec98938_5534_1_345 s R J) (ec98938_5534_1_406 s R J)

private theorem ec98938_5534_1_411 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_143 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_115) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_115 (ec98938_5534_1_143 s R) (ec98938_5534_1_345 s R J) (ec98938_5534_1_406 s R J)

private theorem ec98938_5534_1_412 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_115 (ec98938_5534_1_345 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_115 (ec98938_5534_1_143 s R) (ec98938_5534_1_345 s R J) (ec98938_5534_1_406 s R J)

private theorem ec98938_5534_1_414 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) ec98938_5534_1_48 ec98938_5534_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_143 s R) ec98938_5534_1_48) (Nat.add ec98938_5534_1_241 ec98938_5534_1_183) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_372 s R J (ec98938_5534_1_143 s R) ec98938_5534_1_48 ec98938_5534_1_241 ec98938_5534_1_183 (ec98938_5534_1_411 s R J)

private theorem ec98938_5534_1_415 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_155 s R) (ec98938_5534_1_151 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_247 ec98938_5534_1_259) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_400 s R J (ec98938_5534_1_364 s R J ec98938_5534_1_154 (ec98938_5534_1_151 s R) (ec98938_5534_1_359 s R J) (ec98938_5534_1_381 s R J))

private theorem ec98938_5534_1_416 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_247 ec98938_5534_1_259) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_415 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules_s845 Bool.false (ec98938_5534_1_118 R) s).2.2.1

private theorem ec98938_5534_1_417 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_111) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_111 J (ec98938_5534_1_343 s R J) (ec98938_5534_1_412 s R J)

private theorem ec98938_5534_1_418 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_111 (ec98938_5534_1_343 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_111 J (ec98938_5534_1_343 s R J) (ec98938_5534_1_412 s R J)

private theorem ec98938_5534_1_419 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) J (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_111) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_111 J (ec98938_5534_1_343 s R J) (ec98938_5534_1_412 s R J)

private theorem ec98938_5534_1_420 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_126 s) (ec98938_5534_1_6 R))) (Nat.add ec98938_5534_1_250 ec98938_5534_1_254) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_391 s R J (ec98938_5534_1_387 s R J)

private theorem ec98938_5534_1_422 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_304) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_304 Bool.false (nat_lit 327679) (ec98938_5534_1_416 s R J)

private theorem ec98938_5534_1_423 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_143 s R)) ec98938_5534_1_240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_143 s R))) (Nat.add ec98938_5534_1_238 ec98938_5534_1_240) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_375 s R J J (ec98938_5534_1_143 s R) ec98938_5534_1_238 ec98938_5534_1_240 (ec98938_5534_1_417 s R J)

private theorem ec98938_5534_1_424 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_116 R) ec98938_5534_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_116 R)) (Nat.add ec98938_5534_1_237 ec98938_5534_1_258) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_372 s R J J (ec98938_5534_1_116 R) ec98938_5534_1_237 ec98938_5534_1_258 (ec98938_5534_1_419 s R J)

private theorem ec98938_5534_1_425 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_234 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_106) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_106 (ec98938_5534_1_234 s R) (ec98938_5534_1_339 s R J) (ec98938_5534_1_418 s R J)

private theorem ec98938_5534_1_426 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_234 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_106) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_106 (ec98938_5534_1_234 s R) (ec98938_5534_1_339 s R J) (ec98938_5534_1_418 s R J)

private theorem ec98938_5534_1_427 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_106 (ec98938_5534_1_339 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_106 (ec98938_5534_1_234 s R) (ec98938_5534_1_339 s R J) (ec98938_5534_1_418 s R J)

private theorem ec98938_5534_1_428 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_148 s R) ec98938_5534_1_248 → @Eq Real (ec98938_5534_1_148 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_126 s) (ec98938_5534_1_6 R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_303 ec98938_5534_1_248) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_126 s) (ec98938_5534_1_6 R)) (ec98938_5534_1_148 s R) ec98938_5534_1_303 ec98938_5534_1_248 (ec98938_5534_1_420 s R J)

private theorem ec98938_5534_1_429 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_306 ec98938_5534_1_334) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_306 ec98938_5534_1_334 Bool.false Bool.false (ec98938_5534_1_422 s R J)

private theorem ec98938_5534_1_430 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_29 s (ec98938_5534_1_155 s R)) ec98938_5534_1_301 → @Eq Real (ec98938_5534_1_234 s R) (ec98938_5534_1_29 s (ec98938_5534_1_155 s R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_235 ec98938_5534_1_301) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_368 s R J (ec98938_5534_1_234 s R) (ec98938_5534_1_29 s (ec98938_5534_1_155 s R)) ec98938_5534_1_235 ec98938_5534_1_301 (ec98938_5534_1_425 s R J)

private theorem ec98938_5534_1_431 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_144 R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_104) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_104 (ec98938_5534_1_144 R J) (ec98938_5534_1_338 s R J) (ec98938_5534_1_427 s R J)

private theorem ec98938_5534_1_432 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_144 R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_104) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_104 (ec98938_5534_1_144 R J) (ec98938_5534_1_338 s R J) (ec98938_5534_1_427 s R J)

private theorem ec98938_5534_1_433 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_104 (ec98938_5534_1_338 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_104 (ec98938_5534_1_144 R J) (ec98938_5534_1_338 s R J) (ec98938_5534_1_427 s R J)

private theorem ec98938_5534_1_434 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_134 R J) ec98938_5534_1_243 → @Eq Real (ec98938_5534_1_144 R J) (ec98938_5534_1_134 R J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_232 ec98938_5534_1_243) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_368 s R J (ec98938_5534_1_144 R J) (ec98938_5534_1_134 R J) ec98938_5534_1_232 ec98938_5534_1_243 (ec98938_5534_1_431 s R J)

private theorem ec98938_5534_1_435 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_234 s R) ec98938_5534_1_236 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_144 R J) (ec98938_5534_1_234 s R)) (Nat.add ec98938_5534_1_233 ec98938_5534_1_236) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_372 s R J (ec98938_5534_1_144 R J) (ec98938_5534_1_234 s R) ec98938_5534_1_233 ec98938_5534_1_236 (ec98938_5534_1_432 s R J)

private theorem ec98938_5534_1_436 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_269 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_102) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_102 (ec98938_5534_1_269 s R J) (ec98938_5534_1_330 s R J) (ec98938_5534_1_433 s R J)

private theorem ec98938_5534_1_437 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_269 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_102) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_102 (ec98938_5534_1_269 s R J) (ec98938_5534_1_330 s R J) (ec98938_5534_1_433 s R J)

private theorem ec98938_5534_1_438 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_102 (ec98938_5534_1_330 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_102 (ec98938_5534_1_269 s R J) (ec98938_5534_1_330 s R J) (ec98938_5534_1_433 s R J)

private theorem ec98938_5534_1_439 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_165 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_96) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_96 (ec98938_5534_1_165 s R J) (ec98938_5534_1_316 s R J) (ec98938_5534_1_438 s R J)

private theorem ec98938_5534_1_440 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_96 (ec98938_5534_1_316 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_96 (ec98938_5534_1_165 s R J) (ec98938_5534_1_316 s R J) (ec98938_5534_1_438 s R J)

private theorem ec98938_5534_1_441 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_165 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_96) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_96 (ec98938_5534_1_165 s R J) (ec98938_5534_1_316 s R J) (ec98938_5534_1_438 s R J)

private theorem ec98938_5534_1_442 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_144 R J) (ec98938_5534_1_234 s R)) ec98938_5534_1_286 → @Eq Real (ec98938_5534_1_269 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_144 R J) (ec98938_5534_1_234 s R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_229 ec98938_5534_1_286) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_368 s R J (ec98938_5534_1_269 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_144 R J) (ec98938_5534_1_234 s R)) ec98938_5534_1_229 ec98938_5534_1_286 (ec98938_5534_1_436 s R J)

private theorem ec98938_5534_1_443 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_176 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_93) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_93 (ec98938_5534_1_176 s R J) (ec98938_5534_1_299 s R) (ec98938_5534_1_440 s R J)

private theorem ec98938_5534_1_444 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_176 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_93) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_93 (ec98938_5534_1_176 s R J) (ec98938_5534_1_299 s R) (ec98938_5534_1_440 s R J)

private theorem ec98938_5534_1_445 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_93 (ec98938_5534_1_299 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_93 (ec98938_5534_1_176 s R J) (ec98938_5534_1_299 s R) (ec98938_5534_1_440 s R J)

private theorem ec98938_5534_1_446 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_176 s R J) ec98938_5534_1_217 → @Eq Real (ec98938_5534_1_176 s R J) (ec98938_5534_1_165 s R J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_221 ec98938_5534_1_217) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J (ec98938_5534_1_165 s R J) (ec98938_5534_1_176 s R J) ec98938_5534_1_221 ec98938_5534_1_217 (ec98938_5534_1_441 s R J)

private theorem ec98938_5534_1_447 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) R (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_82) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_82 R (ec98938_5534_1_285 s R) (ec98938_5534_1_445 s R J)

private theorem ec98938_5534_1_448 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_82) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_82 R (ec98938_5534_1_285 s R) (ec98938_5534_1_445 s R J)

private theorem ec98938_5534_1_449 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_82 (ec98938_5534_1_285 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_82 R (ec98938_5534_1_285 s R) (ec98938_5534_1_445 s R J)

private theorem ec98938_5534_1_450 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_269 s R J) ec98938_5534_1_228 → @LT.lt Real Real.instLT (ec98938_5534_1_176 s R J) (ec98938_5534_1_269 s R J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_218 ec98938_5534_1_228) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_378 s R J (ec98938_5534_1_176 s R J) (ec98938_5534_1_269 s R J) ec98938_5534_1_218 ec98938_5534_1_228 (ec98938_5534_1_443 s R J)

private theorem ec98938_5534_1_451 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_116 R)) (Nat.add ec98938_5534_1_237 ec98938_5534_1_258) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_424 s R J (ec98938_5534_1_364 s R J ec98938_5534_1_150 (ec98938_5534_1_116 R) (ec98938_5534_1_357 s R J) (ec98938_5534_1_382 s R J))

private theorem ec98938_5534_1_452 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) R) (Nat.mul (nat_lit 2) ec98938_5534_1_214) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_373 s R J R ec98938_5534_1_214 (nat_lit 2) (ec98938_5534_1_447 s R J)

private theorem ec98938_5534_1_453 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) R)) (Nat.mul (nat_lit 32) ec98938_5534_1_215) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_376 s R J R ec98938_5534_1_215 (nat_lit 32) (ec98938_5534_1_448 s R J)

private theorem ec98938_5534_1_454 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_74 (ec98938_5534_1_256 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_74 (ec98938_5534_1_145 s R) (ec98938_5534_1_256 s R) (ec98938_5534_1_449 s R J)

private theorem ec98938_5534_1_455 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_145 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_74) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_74 (ec98938_5534_1_145 s R) (ec98938_5534_1_256 s R) (ec98938_5534_1_449 s R J)

private theorem ec98938_5534_1_456 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_145 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_74) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_74 (ec98938_5534_1_145 s R) (ec98938_5534_1_256 s R) (ec98938_5534_1_449 s R J)

private theorem ec98938_5534_1_457 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_60 (ec98938_5534_1_204 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_60 ec98938_5534_1_105 (ec98938_5534_1_204 s R) (ec98938_5534_1_454 s R J)

private theorem ec98938_5534_1_458 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_5534_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_60) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_60 ec98938_5534_1_105 (ec98938_5534_1_204 s R) (ec98938_5534_1_454 s R J)

private theorem ec98938_5534_1_459 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) ec98938_5534_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_60) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_60 ec98938_5534_1_105 (ec98938_5534_1_204 s R) (ec98938_5534_1_454 s R J)

private theorem ec98938_5534_1_460 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_143 s R) ec98938_5534_1_241 → @LE.le Real Real.instLE (ec98938_5534_1_10 R) (ec98938_5534_1_143 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_216 ec98938_5534_1_241) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_370 s R J (ec98938_5534_1_10 R) (ec98938_5534_1_143 s R) ec98938_5534_1_216 ec98938_5534_1_241 (ec98938_5534_1_453 s R J)

private theorem ec98938_5534_1_461 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_91 s R) ec98938_5534_1_209 → @Eq Real (ec98938_5534_1_145 s R) (ec98938_5534_1_91 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_212 ec98938_5534_1_209) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_368 s R J (ec98938_5534_1_145 s R) (ec98938_5534_1_91 s R) ec98938_5534_1_212 ec98938_5534_1_209 (ec98938_5534_1_456 s R J)

private theorem ec98938_5534_1_462 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_25 s) (ec98938_5534_1_155 s R)) (Nat.add ec98938_5534_1_245 ec98938_5534_1_246) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_405 s R J (ec98938_5534_1_398 s R J)

private theorem ec98938_5534_1_463 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_5534_1_81 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_33) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_33 (ec98938_5534_1_81 s R) ec98938_5534_1_135 (ec98938_5534_1_457 s R J)

private theorem ec98938_5534_1_464 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (ec98938_5534_1_81 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_33) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_33 (ec98938_5534_1_81 s R) ec98938_5534_1_135 (ec98938_5534_1_457 s R J)

private theorem ec98938_5534_1_465 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_33 ec98938_5534_1_135 :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_33 (ec98938_5534_1_81 s R) ec98938_5534_1_135 (ec98938_5534_1_457 s R J)

private theorem ec98938_5534_1_466 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98938_5534_1_105) (Nat.mul (nat_lit 100) ec98938_5534_1_207) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_373 s R J ec98938_5534_1_105 ec98938_5534_1_207 (nat_lit 100) (ec98938_5534_1_459 s R J)

private theorem ec98938_5534_1_467 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) ec98938_5534_1_15 ec98938_5534_1_198 → @Eq Real ec98938_5534_1_15 ec98938_5534_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_208 ec98938_5534_1_198) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J ec98938_5534_1_105 ec98938_5534_1_15 ec98938_5534_1_208 ec98938_5534_1_198 (ec98938_5534_1_458 s R J)

private theorem ec98938_5534_1_470 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) ec98938_5534_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_21) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_21 ec98938_5534_1_15 ec98938_5534_1_110 (ec98938_5534_1_465 s R J)

private theorem ec98938_5534_1_471 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_5534_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_21) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_21 ec98938_5534_1_15 ec98938_5534_1_110 (ec98938_5534_1_465 s R J)

private theorem ec98938_5534_1_472 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_21 ec98938_5534_1_110 :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_21 ec98938_5534_1_15 ec98938_5534_1_110 (ec98938_5534_1_465 s R J)

private theorem ec98938_5534_1_473 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec98938_5534_1_81 s R))) (Nat.mul (nat_lit 32) ec98938_5534_1_202) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_376 s R J (ec98938_5534_1_81 s R) ec98938_5534_1_202 (nat_lit 32) (ec98938_5534_1_463 s R J)

private theorem ec98938_5534_1_474 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec98938_5534_1_81 s R)) (Nat.mul (nat_lit 4) ec98938_5534_1_200) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_373 s R J (ec98938_5534_1_81 s R) ec98938_5534_1_200 (nat_lit 4) (ec98938_5534_1_464 s R J)

private theorem ec98938_5534_1_475 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_325) Bool.false :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_325 Bool.false (nat_lit 327679) (ec98938_5534_1_469_s845 s R J hs)

private theorem ec98938_5534_1_476 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_5534_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_5) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_5 ec98938_5534_1_38 ec98938_5534_1_69 (ec98938_5534_1_472 s R J)

private theorem ec98938_5534_1_477 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_5 ec98938_5534_1_69 :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_5 ec98938_5534_1_38 ec98938_5534_1_69 (ec98938_5534_1_472 s R J)

private theorem ec98938_5534_1_478 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) ec98938_5534_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 ec98938_5534_1_5) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J ec98938_5534_1_5 ec98938_5534_1_38 ec98938_5534_1_69 (ec98938_5534_1_472 s R J)

private theorem ec98938_5534_1_479 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15)) (Nat.mul (nat_lit 5) ec98938_5534_1_197) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_376 s R J ec98938_5534_1_15 ec98938_5534_1_197 (nat_lit 5) (ec98938_5534_1_471 s R J)

private theorem ec98938_5534_1_480 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_143 s R) ec98938_5534_1_241 → @Eq Real (ec98938_5534_1_143 s R) (ec98938_5534_1_92 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_210 ec98938_5534_1_241) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J (ec98938_5534_1_92 s R) (ec98938_5534_1_143 s R) ec98938_5534_1_210 ec98938_5534_1_241 (ec98938_5534_1_473 s R J)

private theorem ec98938_5534_1_481 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_148 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_126 s) (ec98938_5534_1_6 R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_303 ec98938_5534_1_248) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_428 s R J (ec98938_5534_1_394 s R J)

private theorem ec98938_5534_1_482 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) ec98938_5534_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 (nat_lit 1)) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_364 s R J (nat_lit 1) ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 117242624)) (ec98938_5534_1_477 s R J)

private theorem ec98938_5534_1_483 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_5534_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 (nat_lit 1)) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J (nat_lit 1) ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 117242624)) (ec98938_5534_1_477 s R J)

private theorem ec98938_5534_1_484 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_6 R) ec98938_5534_1_255 → @LE.le Real Real.instLE ec98938_5534_1_38 (ec98938_5534_1_6 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_192 ec98938_5534_1_255) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_370 s R J ec98938_5534_1_38 (ec98938_5534_1_6 R) ec98938_5534_1_192 ec98938_5534_1_255 (ec98938_5534_1_476 s R J)

private theorem ec98938_5534_1_485 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) ec98938_5534_1_13 ec98938_5534_1_262 → @Eq Real ec98938_5534_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) ec98938_5534_1_13 ec98938_5534_1_201 ec98938_5534_1_262 (ec98938_5534_1_479 s R J)

private theorem ec98938_5534_1_486 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_303 ec98938_5534_1_248) Bool.false :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_481 s R J ((ec98938_5534_1_136 s R).2.2.2.2.2.2.1 ((ec98938_5534_1_127 s R).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s) ec98938_5534_1_130 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_122 s) (nat_lit 0) ec98938_5534_1_30 (ec98938_5534_1_195 s) (ec98938_5534_1_317 s) (nat_lit 0) ((by decide +kernel)) (ec98938_5534_1_253 s Bool.true Bool.false (ec98938_5534_1_220 s Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_5534_1_193 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_12 s) (nat_lit 0) ec98938_5534_1_53 (ec98938_5534_1_194 s) (ec98938_5534_1_290 s) (ec98938_5534_1_203 s hs))) (ec98938_5534_1_346 s))) (ec98938_5534_1_78 R hR)))

private theorem ec98938_5534_1_487 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_151 s R) (ec98938_5534_1_145 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_260 ec98938_5534_1_213) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_368 s R J (ec98938_5534_1_151 s R) (ec98938_5534_1_145 s R) ec98938_5534_1_260 ec98938_5534_1_213 (ec98938_5534_1_363 s R J ec98938_5534_1_154 (ec98938_5534_1_151 s R) (ec98938_5534_1_359 s R J) (ec98938_5534_1_381 s R J)) (ec98938_5534_1_455 s R J)

private theorem ec98938_5534_1_488 :
    ∀ (s : Nat) (R J : Real), @Eq Real ec98938_5534_1_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add (nat_lit 0) ec98938_5534_1_186) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_38 (nat_lit 0) ec98938_5534_1_186 (ec98938_5534_1_377 s R J) (ec98938_5534_1_478 s R J)

private theorem ec98938_5534_1_489 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add (nat_lit 0) ec98938_5534_1_186) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_488 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)

private theorem ec98938_5534_1_490 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec98938_5534_1_28) (Nat.mul (nat_lit 1048576) ec98938_5534_1_178) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_373 s R J ec98938_5534_1_28 ec98938_5534_1_178 (nat_lit 1048576) (ec98938_5534_1_482 s R J)

private theorem ec98938_5534_1_491 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec98938_5534_1_28)) (Nat.mul (nat_lit 69) ec98938_5534_1_179) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_376 s R J ec98938_5534_1_28 ec98938_5534_1_179 (nat_lit 69) (ec98938_5534_1_483 s R J)

private theorem ec98938_5534_1_492 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_81 s R) ec98938_5534_1_200 → @LE.le Real Real.instLE ec98938_5534_1_28 (ec98938_5534_1_81 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_179 ec98938_5534_1_200) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_370 s R J ec98938_5534_1_28 (ec98938_5534_1_81 s R) ec98938_5534_1_179 ec98938_5534_1_200 (ec98938_5534_1_483 s R J)

private theorem ec98938_5534_1_493 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_260 ec98938_5534_1_213) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_487 s R J (ec98938_5534_1_20 s (ec98938_5534_1_121 R) (ec98938_5534_1_117 R) (ec98938_5534_1_151 s R) (ec98938_5534_1_145 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec98938_5534_1_151 s R)) (ec98938_5534_1_147 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 (ec98938_5534_1_117 R)).2)

private theorem ec98938_5534_1_494 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_324) Bool.false :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_324 Bool.false (nat_lit 327679) (ec98938_5534_1_486 s R J hs hR)

private theorem ec98938_5534_1_495 :
    ∀ (s : Nat) (R J : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add (nat_lit 0) ec98938_5534_1_178) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_378 s R J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_28 (nat_lit 0) ec98938_5534_1_178 (ec98938_5534_1_377 s R J) (ec98938_5534_1_482 s R J)

private theorem ec98938_5534_1_496 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add (nat_lit 0) ec98938_5534_1_178) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_495 s R J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845

private theorem ec98938_5534_1_497 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_196) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_196 Bool.false (nat_lit 327679) (ec98938_5534_1_489 s R J)

private theorem ec98938_5534_1_498 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98938_5534_1_105) ec98938_5534_1_211 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec98938_5534_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98938_5534_1_105) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_188 ec98938_5534_1_211) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_378 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec98938_5534_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98938_5534_1_105) ec98938_5534_1_188 ec98938_5534_1_211 (ec98938_5534_1_491 s R J)

private theorem ec98938_5534_1_499 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_295) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_295 Bool.false (nat_lit 327679) (ec98938_5534_1_493 s R J)

private theorem ec98938_5534_1_500 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_116 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_257 ec98938_5534_1_219) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_384 s R J (ec98938_5534_1_452 s R J)

private theorem ec98938_5534_1_501 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_257 ec98938_5534_1_219) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_500 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 (ec98938_5534_1_116 R) R Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec98938_5534_1_98 R Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 2))))

private theorem ec98938_5534_1_502 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 4407135)) ec98938_5534_1_189) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_189 Bool.true (nat_lit 4407135) (ec98938_5534_1_496 s R J)

private theorem ec98938_5534_1_503 :
    ∀ (s : Nat) (R J : Real), @Eq Real ec98938_5534_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_485 s R J (ec98938_5534_1_364 s R J ec98938_5534_1_163 ec98938_5534_1_13 (ec98938_5534_1_360 s R J) (ec98938_5534_1_367 s R J))

private theorem ec98938_5534_1_504 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_503 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.false (nat_lit 32) (nat_lit 5) (nat_lit 2) ((by decide +kernel)))

private theorem ec98938_5534_1_505 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_322 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_205 ec98938_5534_1_322) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_205 ec98938_5534_1_322 Bool.false Bool.true (ec98938_5534_1_497 s R J)

private theorem ec98938_5534_1_506 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_327 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_326 ec98938_5534_1_327) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_326 ec98938_5534_1_327 Bool.false Bool.false (ec98938_5534_1_494 s R J hs hR)

private theorem ec98938_5534_1_507 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_297) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_297 Bool.false (nat_lit 327679) (ec98938_5534_1_501 s R J)

private theorem ec98938_5534_1_508 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_293) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_293 Bool.false (nat_lit 327679) (ec98938_5534_1_504 s R J)

private theorem ec98938_5534_1_509 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_300 ec98938_5534_1_296) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_300 ec98938_5534_1_296 Bool.false Bool.false (ec98938_5534_1_507 s R J)

private theorem ec98938_5534_1_510 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_143 s R))) (Nat.add ec98938_5534_1_238 ec98938_5534_1_240) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_423 s R J (ec98938_5534_1_410 s R J)

private theorem ec98938_5534_1_511 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (ec98938_5534_1_165 s R J) ec98938_5534_1_222 → @Eq Real (ec98938_5534_1_165 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_143 s R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_292 ec98938_5534_1_222) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_143 s R)) (ec98938_5534_1_165 s R J) ec98938_5534_1_292 ec98938_5534_1_222 (ec98938_5534_1_510 s R J)

private theorem ec98938_5534_1_512 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_144 R J) (ec98938_5534_1_134 R J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_232 ec98938_5534_1_243) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_434 s R J (ec98938_5534_1_408 s R J)

private theorem ec98938_5534_1_513 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_232 ec98938_5534_1_243) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_512 s R J (ec98938_5534_1_140 R J).2

private theorem ec98938_5534_1_514 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_291) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_291 Bool.false (nat_lit 327679) (ec98938_5534_1_513 s R J)

private theorem ec98938_5534_1_515 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE ec98938_5534_1_38 (ec98938_5534_1_6 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_192 ec98938_5534_1_255) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_484 s R J (ec98938_5534_1_386 s R J)

private theorem ec98938_5534_1_516 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_192 ec98938_5534_1_255) Bool.false :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_515 s R J (ec98938_5534_1_66 R hR)

private theorem ec98938_5534_1_517 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_321 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_294 ec98938_5534_1_321) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_294 ec98938_5534_1_321 Bool.false Bool.false (ec98938_5534_1_514 s R J)

private theorem ec98938_5534_1_518 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_284) Bool.false :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_284 Bool.false (nat_lit 327679) (ec98938_5534_1_516 s R J hR)

private theorem ec98938_5534_1_519 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_280 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_288 ec98938_5534_1_280) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_288 ec98938_5534_1_280 Bool.false Bool.true (ec98938_5534_1_518 s R J hR)

private theorem ec98938_5534_1_520 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_144 R J) (ec98938_5534_1_234 s R)) (Nat.add ec98938_5534_1_233 ec98938_5534_1_236) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_435 s R J (ec98938_5534_1_426 s R J)

private theorem ec98938_5534_1_521 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_134 R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_116 R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_242 ec98938_5534_1_302) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_409 s R J (ec98938_5534_1_451 s R J)

private theorem ec98938_5534_1_522 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_242 ec98938_5534_1_302) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_521 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 J (ec98938_5534_1_116 R))

private theorem ec98938_5534_1_523 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_320) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_320 Bool.false (nat_lit 327679) (ec98938_5534_1_522 s R J)

private theorem ec98938_5534_1_524 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (ec98938_5534_1_10 R) (ec98938_5534_1_143 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_216 ec98938_5534_1_241) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_460 s R J (ec98938_5534_1_411 s R J)

private theorem ec98938_5534_1_525 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_143 s R) (ec98938_5534_1_92 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_210 ec98938_5534_1_241) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_480 s R J (ec98938_5534_1_411 s R J)

private theorem ec98938_5534_1_526 :
    ∀ (s : Nat) (R J : Real), @LT.lt Real Real.instLT (ec98938_5534_1_176 s R J) (ec98938_5534_1_269 s R J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_218 ec98938_5534_1_228) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_450 s R J (ec98938_5534_1_437 s R J)

private theorem ec98938_5534_1_527 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_210 ec98938_5534_1_241) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_525 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 R (ec98938_5534_1_122 s) (ec98938_5534_1_26 s) (ec98938_5534_1_143 s R) (ec98938_5534_1_92 s R) (ec98938_5534_1_351 s R) (ec98938_5534_1_9 R (ec98938_5534_1_12 s) (ec98938_5534_1_81 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec98938_5534_1_81 s R))) (ec98938_5534_1_230 s))

private theorem ec98938_5534_1_528 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_216 ec98938_5534_1_241) Bool.false :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_524 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe_s845 R ec98938_5534_1_47 (ec98938_5534_1_122 s) (ec98938_5534_1_10 R) (ec98938_5534_1_143 s R) (ec98938_5534_1_9 R ec98938_5534_1_28 R (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec98938_5534_1_90 R) R (ec98938_5534_1_90 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 R ec98938_5534_1_28 (ec98938_5534_1_90 R) ec98938_5534_1_28 (ec98938_5534_1_90 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec98938_5534_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 (ec98938_5534_1_90 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R))) (ec98938_5534_1_351 s R) (ec98938_5534_1_78 R hR) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s) (Nat.add ec98938_5534_1_113 ec98938_5534_1_114) ec98938_5534_1_47 (ec98938_5534_1_122 s) (Nat.mul (nat_lit 32) ec98938_5534_1_51) (ec98938_5534_1_45 ec98938_5534_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_5534_1_223 s) ec98938_5534_1_28 ec98938_5534_1_51 (nat_lit 32) (ec98938_5534_1_227 s (nat_lit 1) ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec98938_5534_1_332 s))) (ec98938_5534_1_226 s ec98938_5534_1_2 (ec98938_5534_1_122 s) ec98938_5534_1_65 (ec98938_5534_1_307 s)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5534_1_223 s) ec98938_5534_1_113 ec98938_5534_1_114 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_5534_1_223 s) ec98938_5534_1_108 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5534_1_223 s) ec98938_5534_1_28 (ec98938_5534_1_12 s) ec98938_5534_1_61 ec98938_5534_1_87 (ec98938_5534_1_226 s (nat_lit 1) ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec98938_5534_1_332 s)) (ec98938_5534_1_227 s ec98938_5534_1_18 (ec98938_5534_1_12 s) (ec98938_5534_1_164 s) (ec98938_5534_1_224 s)) (ec98938_5534_1_54 (ec98938_5534_1_137 s) (Nat.add ec98938_5534_1_84 ec98938_5534_1_133) ec98938_5534_1_28 (ec98938_5534_1_12 s) ec98938_5534_1_59 ec98938_5534_1_85 (ec98938_5534_1_157 s (nat_lit 1) ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_5534_1_308 s)) (ec98938_5534_1_158 s ec98938_5534_1_16 (ec98938_5534_1_12 s) ec98938_5534_1_109 (ec98938_5534_1_159 s)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_5534_1_156 s) ec98938_5534_1_84 ec98938_5534_1_133 Bool.false Bool.false (ec98938_5534_1_162 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_5534_1_43 (nat_lit 0) ec98938_5534_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_5534_1_156 s)) (ec98938_5534_1_157 s ec98938_5534_1_0 ec98938_5534_1_43 ec98938_5534_1_77 (ec98938_5534_1_274 s)) ec98938_5534_1_129) (ec98938_5534_1_162 s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98938_5534_1_43 ec98938_5534_1_28) (ec98938_5534_1_12 s) ec98938_5534_1_103 ec98938_5534_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_5534_1_156 s) ec98938_5534_1_43 ec98938_5534_1_28 ec98938_5534_1_68 ec98938_5534_1_58 (ec98938_5534_1_158 s ec98938_5534_1_0 ec98938_5534_1_43 ec98938_5534_1_77 (ec98938_5534_1_274 s)) (ec98938_5534_1_158 s (nat_lit 1) ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_5534_1_308 s))) (ec98938_5534_1_157 s ec98938_5534_1_16 (ec98938_5534_1_12 s) ec98938_5534_1_109 (ec98938_5534_1_159 s)) (ec98938_5534_1_39 s hs).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_5534_1_223 s) (ec98938_5534_1_26 s) (ec98938_5534_1_122 s) ec98938_5534_1_95 ec98938_5534_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5534_1_223 s) (ec98938_5534_1_12 s) ec98938_5534_1_86 (nat_lit 32) (ec98938_5534_1_226 s ec98938_5534_1_18 (ec98938_5534_1_12 s) (ec98938_5534_1_164 s) (ec98938_5534_1_224 s))) (ec98938_5534_1_227 s ec98938_5534_1_2 (ec98938_5534_1_122 s) ec98938_5534_1_65 (ec98938_5534_1_307 s)) (ec98938_5534_1_230 s)))))

private theorem ec98938_5534_1_529 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_234 s R) (ec98938_5534_1_29 s (ec98938_5534_1_155 s R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_235 ec98938_5534_1_301) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_430 s R J (ec98938_5534_1_462 s R J)

private theorem ec98938_5534_1_530 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_176 s R J) (ec98938_5534_1_165 s R J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_221 ec98938_5534_1_217) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_446 s R J (ec98938_5534_1_444 s R J)

private theorem ec98938_5534_1_531 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_221 ec98938_5534_1_217) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_530 s R J (ec98938_5534_1_168 s R J).2

private theorem ec98938_5534_1_532 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 307194)) ec98938_5534_1_279) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_279 Bool.false (nat_lit 307194) (ec98938_5534_1_527 s R J)

private theorem ec98938_5534_1_533 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 20479)) ec98938_5534_1_283) Bool.false :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_283 Bool.false (nat_lit 20479) (ec98938_5534_1_528 s R J hs hR)

private theorem ec98938_5534_1_534 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_276) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_276 Bool.false (nat_lit 327679) (ec98938_5534_1_531 s R J)

private theorem ec98938_5534_1_535 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_143 s R) ec98938_5534_1_48) (Nat.add ec98938_5534_1_241 ec98938_5534_1_183) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_414 s R J (ec98938_5534_1_490 s R J)

private theorem ec98938_5534_1_536 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_281 ec98938_5534_1_298) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_281 ec98938_5534_1_298 Bool.false Bool.false (ec98938_5534_1_532 s R J)

private theorem ec98938_5534_1_537 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_145 s R) (ec98938_5534_1_91 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_212 ec98938_5534_1_209) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_461 s R J (ec98938_5534_1_474 s R J)

private theorem ec98938_5534_1_538 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_212 ec98938_5534_1_209) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_537 s R J (ec98938_5534_1_20 s (ec98938_5534_1_117 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) R) (ec98938_5534_1_145 s R) (ec98938_5534_1_91 s R) (ec98938_5534_1_147 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_s845 (ec98938_5534_1_12 s) (nat_lit 4) R (ec98938_5534_1_81 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec98938_5534_1_70 s R) (ec98938_5534_1_81 s R) (ec98938_5534_1_112 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec98938_5534_1_12 s) R (ec98938_5534_1_97 s) (ec98938_5534_1_90 R) (ec98938_5534_1_112 s R) (ec98938_5534_1_19 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 R (ec98938_5534_1_97 s) ec98938_5534_1_28 (ec98938_5534_1_97 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 (ec98938_5534_1_97 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 R (ec98938_5534_1_12 s) (ec98938_5534_1_90 R) (ec98938_5534_1_97 s) (ec98938_5534_1_112 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (ec98938_5534_1_19 s) (ec98938_5534_1_49 R (ec98938_5534_1_97 s) (ec98938_5534_1_97 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 (ec98938_5534_1_97 s)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 (ec98938_5534_1_117 R) R Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec98938_5534_1_100 R Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 4)))))

private theorem ec98938_5534_1_539 :
    ∀ (s : Nat) (R J : Real), @Eq Real ec98938_5534_1_15 ec98938_5534_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_208 ec98938_5534_1_198) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_467 s R J (ec98938_5534_1_470 s R J)

private theorem ec98938_5534_1_540 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_208 ec98938_5534_1_198) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_539 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false)

private theorem ec98938_5534_1_541 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_272) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_272 Bool.false (nat_lit 327679) (ec98938_5534_1_538 s R J)

private theorem ec98938_5534_1_542 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 1638399)) ec98938_5534_1_268) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_268 Bool.false (nat_lit 1638399) (ec98938_5534_1_540 s R J)

private theorem ec98938_5534_1_543 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_329 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_273 ec98938_5534_1_329) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_273 ec98938_5534_1_329 Bool.false Bool.true (ec98938_5534_1_541 s R J)

private theorem ec98938_5534_1_544 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_331 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_270 ec98938_5534_1_331) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_270 ec98938_5534_1_331 Bool.false Bool.false (ec98938_5534_1_542 s R J)

private theorem ec98938_5534_1_545 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE ec98938_5534_1_28 (ec98938_5534_1_81 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_179 ec98938_5534_1_200) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_492 s R J (ec98938_5534_1_464 s R J)

private theorem ec98938_5534_1_546 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_165 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add J (ec98938_5534_1_143 s R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_292 ec98938_5534_1_222) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_511 s R J (ec98938_5534_1_439 s R J)

private theorem ec98938_5534_1_547 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_292 ec98938_5534_1_222) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_546 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 J (ec98938_5534_1_143 s R))

private theorem ec98938_5534_1_548 :
    ∀ (s : Nat) (R J : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec98938_5534_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98938_5534_1_105) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_188 ec98938_5534_1_211) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_498 s R J (ec98938_5534_1_466 s R J)

private theorem ec98938_5534_1_549 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_188 ec98938_5534_1_211) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_548 s R J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1

private theorem ec98938_5534_1_550 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 327679)) ec98938_5534_1_313) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_313 Bool.false (nat_lit 327679) (ec98938_5534_1_547 s R J)

private theorem ec98938_5534_1_551 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_179 ec98938_5534_1_200) Bool.false :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_545 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_s845 (ec98938_5534_1_81 s R) ec98938_5534_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.revLt_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec98938_5534_1_81 s R) ec98938_5534_1_28) (ec98938_5534_1_88 s R) ec98938_5534_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_s845 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec98938_5534_1_81 s R) ec98938_5534_1_28 (ec98938_5534_1_239 s R hs hR)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec98938_5534_1_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_88 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec98938_5534_1_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)) (ec98938_5534_1_54 (ec98938_5534_1_149 s R) (Nat.add ec98938_5534_1_94 ec98938_5534_1_167) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_88 s R) (nat_lit 0) ec98938_5534_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_5534_1_180 s R)) (ec98938_5534_1_174 s R ec98938_5534_1_0 (ec98938_5534_1_88 s R) (ec98938_5534_1_67 s) (ec98938_5534_1_282 s R)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec98938_5534_1_182 s R ec98938_5534_1_94 ec98938_5534_1_167 Bool.false Bool.false (ec98938_5534_1_187 s R (ec98938_5534_1_6 R) (nat_lit 0) ec98938_5534_1_83 (ec98938_5534_1_181 s R) (ec98938_5534_1_177 s R ec98938_5534_1_16 (ec98938_5534_1_6 R) (ec98938_5534_1_123 s R) (ec98938_5534_1_175 s R)) (ec98938_5534_1_64 (ec98938_5534_1_6 R) ec98938_5534_1_80 (ec98938_5534_1_66 R hR))) (ec98938_5534_1_182 s R ec98938_5534_1_72 ec98938_5534_1_132 Bool.false Bool.false (ec98938_5534_1_187 s R (ec98938_5534_1_25 s) (nat_lit 0) ec98938_5534_1_59 (ec98938_5534_1_181 s R) (ec98938_5534_1_177 s R (nat_lit 1) (ec98938_5534_1_25 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_5534_1_312 s R)) (ec98938_5534_1_64 (ec98938_5534_1_25 s) ec98938_5534_1_80 (ec98938_5534_1_41 (ec98938_5534_1_12 s) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 s).2 (ec98938_5534_1_203 s hs)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_5534_1_180 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_6 R) (ec98938_5534_1_25 s)) (ec98938_5534_1_88 s R) ec98938_5534_1_107 ec98938_5534_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_5534_1_180 s R) (ec98938_5534_1_6 R) (ec98938_5534_1_25 s) ec98938_5534_1_85 ec98938_5534_1_58 (ec98938_5534_1_174 s R ec98938_5534_1_16 (ec98938_5534_1_6 R) (ec98938_5534_1_123 s R) (ec98938_5534_1_175 s R)) (ec98938_5534_1_174 s R (nat_lit 1) (ec98938_5534_1_25 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_5534_1_312 s R))) (ec98938_5534_1_177 s R ec98938_5534_1_0 (ec98938_5534_1_88 s R) (ec98938_5534_1_67 s) (ec98938_5534_1_282 s R)) ((ec98938_5534_1_36 s R).2.2.2.2.2.2.2.2.2.2.1 (ec98938_5534_1_239 s R hs hR)))))))))

private theorem ec98938_5534_1_552 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 16383)) ec98938_5534_1_266) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_266 Bool.true (nat_lit 16383) (ec98938_5534_1_549 s R J)

private theorem ec98938_5534_1_553 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_315 ec98938_5534_1_335) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_315 ec98938_5534_1_335 Bool.false Bool.false (ec98938_5534_1_550 s R J)

private theorem ec98938_5534_1_554 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 8519519)) ec98938_5534_1_263) Bool.false :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_263 Bool.false (nat_lit 8519519) (ec98938_5534_1_551 s R J hs hR)

private theorem ec98938_5534_1_555 :
    ∀ (s : Nat) (R J : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98938_5534_1_148 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_143 s R) ec98938_5534_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_252 ec98938_5534_1_275) Bool.true :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_399 s R J (ec98938_5534_1_535 s R J)

private theorem ec98938_5534_1_556 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_278 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_271 ec98938_5534_1_278) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_271 ec98938_5534_1_278 Bool.true Bool.false (ec98938_5534_1_552 s R J)

private theorem ec98938_5534_1_557 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_326 ec98938_5534_1_327) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_506 s R J hs hR (ec98938_5534_1_475 s R J hs)

private theorem ec98938_5534_1_558 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_264 ec98938_5534_1_287) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_264 ec98938_5534_1_287 Bool.false Bool.false (ec98938_5534_1_554 s R J hs hR)

private theorem ec98938_5534_1_559 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_252 ec98938_5534_1_275) Bool.true :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_555 s R J ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s845 Bool.false (ec98938_5534_1_143 s R)).2.1 ((ec98938_5534_1_136 s R).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s) ec98938_5534_1_130 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_122 s) (nat_lit 0) ec98938_5534_1_30 (ec98938_5534_1_195 s) (ec98938_5534_1_317 s) (nat_lit 0) ((by decide +kernel)) Bool.false (ec98938_5534_1_253 s Bool.false Bool.false (ec98938_5534_1_220 s Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_5534_1_193 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_12 s) (nat_lit 0) ec98938_5534_1_53 (ec98938_5534_1_194 s) (ec98938_5534_1_290 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 s).1)) (ec98938_5534_1_346 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R (ec98938_5534_1_78 R hR))))

private theorem ec98938_5534_1_560 :
    ∀ (s : Nat) (R J : Real), @Eq Real (ec98938_5534_1_269 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_144 R J) (ec98938_5534_1_234 s R)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_229 ec98938_5534_1_286) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_442 s R J (ec98938_5534_1_520 s R J)

private theorem ec98938_5534_1_561 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ (nat_lit 4)) ec98938_5534_1_311) Bool.true :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_369 s R J ec98938_5534_1_311 Bool.true (nat_lit 4) (ec98938_5534_1_559 s R J hR)

private theorem ec98938_5534_1_562 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_199 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_314 ec98938_5534_1_199) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_314 ec98938_5534_1_199 Bool.true Bool.true (ec98938_5534_1_561 s R J hR)

private theorem ec98938_5534_1_563 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_300 ec98938_5534_1_296) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_509 s R J (ec98938_5534_1_508 s R J)

private theorem ec98938_5534_1_564 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_294 ec98938_5534_1_321) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_517 s R J (ec98938_5534_1_523 s R J)

private theorem ec98938_5534_1_565 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_281 ec98938_5534_1_298) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_536 s R J (ec98938_5534_1_499 s R J)

private theorem ec98938_5534_1_566 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_306 ec98938_5534_1_334) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_429 s R J (ec98938_5534_1_563 s R J)

private theorem ec98938_5534_1_567 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_314 ec98938_5534_1_199) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_562 s R J hR (ec98938_5534_1_502 s R J)

private theorem ec98938_5534_1_568 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_333 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_328 ec98938_5534_1_333) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_328 ec98938_5534_1_333 Bool.true Bool.true (ec98938_5534_1_567 s R J hR)

private theorem ec98938_5534_1_569 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_271 ec98938_5534_1_278) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_556 s R J (ec98938_5534_1_534 s R J)

private theorem ec98938_5534_1_570 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_264 ec98938_5534_1_287) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_558 s R J hs hR (ec98938_5534_1_533 s R J hs hR)

private theorem ec98938_5534_1_571 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_270 ec98938_5534_1_331) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_544 s R J (ec98938_5534_1_565 s R J)

private theorem ec98938_5534_1_572 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_336 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_337 ec98938_5534_1_336) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_337 ec98938_5534_1_336 Bool.false Bool.true (ec98938_5534_1_571 s R J)

private theorem ec98938_5534_1_573 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_315 ec98938_5534_1_335) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_553 s R J (ec98938_5534_1_564 s R J)

private theorem ec98938_5534_1_574 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_205 ec98938_5534_1_322) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_505 s R J (ec98938_5534_1_569 s R J)

private theorem ec98938_5534_1_575 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_347 ec98938_5534_1_340) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_347 ec98938_5534_1_340 Bool.false Bool.false (ec98938_5534_1_573 s R J)

private theorem ec98938_5534_1_576 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_347 ec98938_5534_1_340) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_575 s R J (ec98938_5534_1_566 s R J)

private theorem ec98938_5534_1_577 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_328 ec98938_5534_1_333) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_568 s R J hR (ec98938_5534_1_574 s R J)

private theorem ec98938_5534_1_578 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_358 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_344 ec98938_5534_1_358) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_344 ec98938_5534_1_358 Bool.true Bool.false (ec98938_5534_1_577 s R J hR)

private theorem ec98938_5534_1_579 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_344 ec98938_5534_1_358) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_578 s R J hR (ec98938_5534_1_576 s R J)

private theorem ec98938_5534_1_580 :
    ∀ (s : Nat) (R J : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) ec98938_5534_1_380 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_379 ec98938_5534_1_380) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (R J : Real) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec98938_5534_1_371 s R J ec98938_5534_1_379 ec98938_5534_1_380 Bool.true Bool.true (ec98938_5534_1_579 s R J hR)

private theorem ec98938_5534_1_583 :
    ∀ (s : Nat) (R J : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_371 s R J

private theorem ec98938_5534_1_585 :
    ∀ (s : Nat) (R J : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_369 s R J

private theorem ec98938_5534_1_586 :
    ∀ (s : Nat) (R J : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec98938_5534_1_165 s R J)) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_170 s R J

private theorem ec98938_5534_1_587 :
    ∀ (s : Nat) (R J : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_139 R J) → @LE.le Real Real.instLE (ec98938_5534_1_231 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_5534_1_139 R J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_231 s R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_5534_1_139 R J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec98938_5534_1_231 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_139 R J) → @LE.le Real Real.instLE (ec98938_5534_1_139 R J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_5534_1_231 s R) → @LE.le Real Real.instLE (ec98938_5534_1_231 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_139 R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_231 s R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_139 R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_231 s R))))))))) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_265 s R J

private theorem ec98938_5534_1_588 :
    ∀ (s : Nat) (R J : Real), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5534_1_267 s R J) (ec98938_5534_1_166 s R J)) → @LT.lt Real Real.instLT (ec98938_5534_1_584 s R J) (ec98938_5534_1_582 s R J) :=
  fun (s : Nat) (R J : Real) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5534_1_267 s R J) (ec98938_5534_1_166 s R J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 (ec98938_5534_1_582 s R J) (ec98938_5534_1_584 s R J) h

private theorem ec98938_5534_1_589 :
    ∀ (s : Nat) (R J : Real), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5534_1_267 s R J) (ec98938_5534_1_166 s R J)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_582 s R J) :=
  fun (s : Nat) (R J : Real) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5534_1_267 s R J) (ec98938_5534_1_166 s R J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_584 s R J) (ec98938_5534_1_582 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_584 s R J) (ec98938_5534_1_586 s R J)) (ec98938_5534_1_588 s R J h)

private theorem ec98938_5534_1_590 :
    ∀ (s : Nat) (R J : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5534_1_267 s R J) (ec98938_5534_1_166 s R J)) → False :=
  fun (s : Nat) (R J : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5534_1_267 s R J) (ec98938_5534_1_166 s R J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) (Nat.add ec98938_5534_1_379 ec98938_5534_1_380) (ec98938_5534_1_580 s R J hR (ec98938_5534_1_583 s R J ec98938_5534_1_353 ec98938_5534_1_361 Bool.true Bool.false (ec98938_5534_1_572 s R J (ec98938_5534_1_543 s R J (ec98938_5534_1_519 s R J hR (ec98938_5534_1_585 s R J ec98938_5534_1_277 Bool.true (nat_lit 327679) (ec98938_5534_1_526 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.false (ec98938_5534_1_584 s R J) (ec98938_5534_1_582 s R J) (ec98938_5534_1_588 s R J h) (ec98938_5534_1_586 s R J))))))) (ec98938_5534_1_583 s R J ec98938_5534_1_349 ec98938_5534_1_341 Bool.false Bool.false (ec98938_5534_1_583 s R J ec98938_5534_1_310 ec98938_5534_1_342 Bool.false Bool.false (ec98938_5534_1_585 s R J ec98938_5534_1_309 Bool.false (nat_lit 327679) (ec98938_5534_1_560 s R J ((ec98938_5534_1_587 s R J).2.2.2.2.2.1 (ec98938_5534_1_589 s R J h)))) (ec98938_5534_1_557 s R J hs hR)) (ec98938_5534_1_583 s R J ec98938_5534_1_319 ec98938_5534_1_323 Bool.false Bool.false (ec98938_5534_1_585 s R J ec98938_5534_1_318 Bool.false (nat_lit 327679) (ec98938_5534_1_529 s R J ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec98938_5534_1_79 s) (ec98938_5534_1_152 s R)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 (ec98938_5534_1_581 s R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98938_5534_1_581 s R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec98938_5534_1_582 s R J) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec98938_5534_1_587 s R J).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_5534_1_139 R J) (ec98938_5534_1_140 R J).1)) (ec98938_5534_1_589 s R J h)))))) (ec98938_5534_1_570 s R J hs hR))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma clearDen_norm_s845_oai (hs : 0 < s) (t : κ) {p q : MvPolynomial κ ℤ}
    (hR : 1 ≤ R) (hp : ‖p‖ ≤ exp (2 * R)) (hq : ‖q‖ ≤ exp (J + 2 * R)) :
    ‖clearDen s t p q‖ ≤ exp (J + 32 * s * R) := by
  have h : ‖1 - p * X t‖ ≤ exp (4 * R) := by
    refine (norm_sub_le ..).trans ((add_le_add norm_one.le ((mul_X_bound ..).trans hp)).trans ?_)
    exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5036_1_174 R) (ec98938_5036_1_145 R)) (ec98938_5036_1_308 R hR))
  have hi (i : ℕ) (hi : i ∈ Finset.range s) : ‖(1 - p * X t) ^ i‖ ≤ exp (4 * R) ^ s := by
    refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) h _).trans ?_)
    exact pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (Finset.mem_range.mp hi).le
  refine (norm_mul_le ..).trans ((mul_le_mul ((mul_X_bound ..).trans hq)
    (norm_sum_le_of_le _ hi) (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec98938_5534_1_267 s R J) (ec98938_5534_1_166 s R J)) (ec98938_5534_1_590 s R J hs hR))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

theorem solution.{u_1} : type_of% @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_norm_s845_oai.{u_1} := @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_norm_s845_oai.{u_1}
