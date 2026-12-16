-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_505_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T06:56:40.010098+00:00
-- url     : https://prove2.me/submissions/fafe1c7e-65f5-4074-b700-05f2040931d5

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
import Theorems.hex_70.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe_s845
import Theorems.hex_49.hex_33.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_s845
import Theorems.hex_9d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s845
import Theorems.hex_de.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add_s845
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
import Theorems.hex_5f.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLt_s845
import Theorems.hex_63.hex_59.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_s845
import Theorems.hex_15.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_s845
import Theorems.hex_f7.hex_4c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_s845
import Theorems.hex_7a.hex_58.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_s845
import Theorems.hex_db.hex_76.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s845
import Theorems.hex_02.hex_4a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_s845
import Theorems.hex_c7.hex_a1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s845
import Theorems.hex_22.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_s845
import Theorems.hex_3a.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_s845
import Theorems.hex_b7.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_s845
import Theorems.hex_81.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt_s845
import Theorems.hex_a5.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s845
import Theorems.hex_29.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s845
import Theorems.hex_f6.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add_s845
import Theorems.hex_e3.hex_86.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul_s845
import Theorems.hex_f6.hex_4f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_s845
import Theorems.hex_7f.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s845
import Theorems.hex_fb.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s845
import Theorems.hex_06.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_s845
import Theorems.hex_bb.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s845
import Theorems.hex_ad.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s845
import Theorems.hex_7e.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLt_s845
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
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Denominators
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec98938_5534_1_374 :
    ∀ (s : Nat) (R J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_376 :
    ∀ (s : Nat) (R J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_381 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_163 (ec98938_5534_1_360 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_163 ec98938_5534_1_13 (ec98938_5534_1_360 s R J) (ec98938_5534_1_367 s R J)

private theorem ec98938_5534_1_382 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_154 (ec98938_5534_1_359 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_154 (ec98938_5534_1_151 s R) (ec98938_5534_1_359 s R J) (ec98938_5534_1_381 s R J)

private theorem ec98938_5534_1_383 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_150 (ec98938_5534_1_357 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_150 (ec98938_5534_1_116 R) (ec98938_5534_1_357 s R J) (ec98938_5534_1_382 s R J)

private theorem ec98938_5534_1_385 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_146 (ec98938_5534_1_356 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_146 (ec98938_5534_1_6 R) (ec98938_5534_1_356 s R J) (ec98938_5534_1_383 s R J)

private theorem ec98938_5534_1_390 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_141 (ec98938_5534_1_355 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_141 (ec98938_5534_1_126 s) (ec98938_5534_1_355 s R J) (ec98938_5534_1_385 s R J)

private theorem ec98938_5534_1_393 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_138 (ec98938_5534_1_354 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_138 (ec98938_5534_1_148 s R) (ec98938_5534_1_354 s R J) (ec98938_5534_1_390 s R J)

private theorem ec98938_5534_1_396 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_128 (ec98938_5534_1_352 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_128 (ec98938_5534_1_155 s R) (ec98938_5534_1_352 s R J) (ec98938_5534_1_393 s R J)

private theorem ec98938_5534_1_403 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_125 (ec98938_5534_1_350 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_125 (ec98938_5534_1_25 s) (ec98938_5534_1_350 s R J) (ec98938_5534_1_396 s R J)

private theorem ec98938_5534_1_406 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_120 (ec98938_5534_1_348 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_120 (ec98938_5534_1_134 R J) (ec98938_5534_1_348 s R J) (ec98938_5534_1_403 s R J)

private theorem ec98938_5534_1_412 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_115 (ec98938_5534_1_345 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_115 (ec98938_5534_1_143 s R) (ec98938_5534_1_345 s R J) (ec98938_5534_1_406 s R J)

private theorem ec98938_5534_1_418 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_111 (ec98938_5534_1_343 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_111 J (ec98938_5534_1_343 s R J) (ec98938_5534_1_412 s R J)

private theorem ec98938_5534_1_427 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_106 (ec98938_5534_1_339 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_106 (ec98938_5534_1_234 s R) (ec98938_5534_1_339 s R J) (ec98938_5534_1_418 s R J)

private theorem ec98938_5534_1_433 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_104 (ec98938_5534_1_338 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_104 (ec98938_5534_1_144 R J) (ec98938_5534_1_338 s R J) (ec98938_5534_1_427 s R J)

private theorem ec98938_5534_1_438 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_102 (ec98938_5534_1_330 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_102 (ec98938_5534_1_269 s R J) (ec98938_5534_1_330 s R J) (ec98938_5534_1_433 s R J)

private theorem ec98938_5534_1_440 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_96 (ec98938_5534_1_316 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_96 (ec98938_5534_1_165 s R J) (ec98938_5534_1_316 s R J) (ec98938_5534_1_438 s R J)

private theorem ec98938_5534_1_445 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_93 (ec98938_5534_1_299 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_93 (ec98938_5534_1_176 s R J) (ec98938_5534_1_299 s R) (ec98938_5534_1_440 s R J)

private theorem ec98938_5534_1_449 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_82 (ec98938_5534_1_285 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_82 R (ec98938_5534_1_285 s R) (ec98938_5534_1_445 s R J)

private theorem ec98938_5534_1_454 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_74 (ec98938_5534_1_256 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_74 (ec98938_5534_1_145 s R) (ec98938_5534_1_256 s R) (ec98938_5534_1_449 s R J)

private theorem ec98938_5534_1_457 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_60 (ec98938_5534_1_204 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_60 ec98938_5534_1_105 (ec98938_5534_1_204 s R) (ec98938_5534_1_454 s R J)

private theorem ec98938_5534_1_465 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_33 ec98938_5534_1_135 :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_33 (ec98938_5534_1_81 s R) ec98938_5534_1_135 (ec98938_5534_1_457 s R J)

private theorem ec98938_5534_1_471 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_5534_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_21) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_21 ec98938_5534_1_15 ec98938_5534_1_110 (ec98938_5534_1_465 s R J)

private theorem ec98938_5534_1_479 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15)) (Nat.mul (nat_lit 5) ec98938_5534_1_197) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_376 s R J ec98938_5534_1_15 ec98938_5534_1_197 (nat_lit 5) (ec98938_5534_1_471 s R J)

private theorem ec98938_5534_1_485 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) ec98938_5534_1_13 ec98938_5534_1_262 → @Eq Real ec98938_5534_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) ec98938_5534_1_13 ec98938_5534_1_201 ec98938_5534_1_262 (ec98938_5534_1_479 s R J)

private theorem ec98938_5534_1_503 :
    ∀ (s : Nat) (R J : Real), @Eq Real ec98938_5534_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_485 s R J (ec98938_5534_1_364 s R J ec98938_5534_1_163 ec98938_5534_1_13 (ec98938_5534_1_360 s R J) (ec98938_5534_1_367 s R J))

private theorem ec98938_5534_1_504 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_503 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.false (nat_lit 32) (nat_lit 5) (nat_lit 2) ((by decide +kernel)))

private theorem ec98938_7219_1_8 :
    ∀ (R x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) R (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 32)) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 32)) y) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_s845 R (nat_lit 32)

private theorem ec98938_7219_1_22 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec98938_7219_1_17 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_17 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec98938_7219_1_17 s)

private theorem ec98938_7219_1_23 :
    ∀ (s : Nat), @Eq Real (ec98938_7219_1_17 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_17 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec98938_7219_1_17 s)

private theorem ec98938_7219_1_24 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_17 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_17 s) y) b → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7219_1_17 s) → @LE.le Real Real.instLE x y → @LE.le Real Real.instLE a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe_s845 (ec98938_7219_1_17 s)

private theorem ec98938_7219_1_49 :
    @Eq Real ec98938_7219_1_35 ec98938_7219_1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec98938_7219_1_35

private theorem ec98938_7219_1_50 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec98938_7219_1_35 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec98938_7219_1_35 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec98938_7219_1_35

private theorem ec98938_7219_1_51 :
    ∀ (M : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) M ec98938_7219_1_29)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast M) (@Nat.cast Real Real.instNatCast ec98938_7219_1_29)) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add_s845 M ec98938_7219_1_29

private theorem ec98938_7219_1_59 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec98938_7219_1_19) (@Nat.cast Real Real.instNatCast s)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec98938_7219_1_19) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast s)) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec98938_7219_1_19 s hs

private theorem ec98938_7219_1_68 :
    ∀ (M : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec98938_7219_1_29) (@Nat.cast Real Real.instNatCast M) :=
  fun (M : Nat) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 ec98938_7219_1_29 M hM

private theorem ec98938_7219_1_88 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_69 → @LE.le Real Real.instLE ec98938_7219_1_69 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_69

private theorem ec98938_7219_1_94 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 32) ec98938_7219_1_73

private theorem ec98938_7219_1_95 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_73) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 32) ec98938_7219_1_73 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 32) ec98938_7219_1_73

private theorem ec98938_7219_1_102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 32) ec98938_7219_1_73

private theorem ec98938_7219_1_104 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 32) ec98938_7219_1_73

private theorem ec98938_7219_1_105 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_73), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 s ec98938_7219_1_73 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 32) ec98938_7219_1_73

private theorem ec98938_7219_1_124 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7219_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true)

private theorem ec98938_7219_1_153 :
    ∀ (R : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_145 R) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec98938_7219_1_145 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 (ec98938_7219_1_145 R)

private theorem ec98938_7219_1_194 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec98938_7219_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec98938_7219_1_35)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec98938_7219_1_65 ec98938_7219_1_35 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec98938_7219_1_29)

private theorem ec98938_7219_1_207 :
    ∀ (s M : Nat), @Eq Real (ec98938_7219_1_206 s M) (ec98938_7219_1_206 s M) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec98938_7219_1_206 s M)

private theorem ec98938_7219_1_213 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec98938_7219_1_172 (ec98938_7219_1_17 s)) (ec98938_7219_1_17 s) Bool.false (nat_lit 32) (nat_lit 1) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec98938_7219_1_172 (ec98938_7219_1_17 s) Bool.false (nat_lit 32) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 32))

private theorem ec98938_7219_1_221 :
    ∀ (s : Nat), @Eq Real (ec98938_7219_1_216 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec98938_7219_1_216 s)

private theorem ec98938_7219_1_227 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec98938_7219_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec98938_7219_1_35)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec98938_7219_1_182 ec98938_7219_1_35 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_s845

private theorem ec98938_7219_1_234 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7219_1_58 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec98938_7219_1_58 ec98938_7219_1_35 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec98938_7219_1_19))

private theorem ec98938_7219_1_237 :
    ∀ (s : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7219_1_216 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7219_1_216 s) → @LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7219_1_216 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7219_1_216 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7219_1_216 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7219_1_216 s) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7219_1_216 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7219_1_216 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7219_1_216 s) → @LE.le Real Real.instLE (ec98938_7219_1_216 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7219_1_216 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7219_1_216 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R))))))))))))) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec98938_7219_1_216 s) R

private theorem ec98938_7219_1_250 :
    @LE.le Real Real.instLE ec98938_7219_1_35 ec98938_7219_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7219_1_65 ec98938_7219_1_35 ec98938_7219_1_194

private theorem ec98938_7219_1_251 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222

private theorem ec98938_7219_1_253 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222

private theorem ec98938_7219_1_255 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222 ec98938_7219_1_52 ec98938_7219_1_222 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222

private theorem ec98938_7219_1_256 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222

private theorem ec98938_7219_1_266 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s) ec98938_7219_1_39 (ec98938_7219_1_239 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s)

private theorem ec98938_7219_1_267 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_39 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s)

private theorem ec98938_7219_1_268 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s)

private theorem ec98938_7219_1_269 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_39 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s)

private theorem ec98938_7219_1_272 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_270 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_270 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_270 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7219_1_270 s)

private theorem ec98938_7219_1_283 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_26 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s)

private theorem ec98938_7219_1_284 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s) ec98938_7219_1_26 (ec98938_7219_1_265 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s)

private theorem ec98938_7219_1_286 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_26 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s)

private theorem ec98938_7219_1_290 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7219_1_17 s) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_58 (ec98938_7219_1_17 s) ec98938_7219_1_234 (ec98938_7219_1_59 s hs).1

private theorem ec98938_7219_1_291 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_35 ec98938_7219_1_65 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 ec98938_7219_1_250

private theorem ec98938_7219_1_301 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s) ec98938_7219_1_54 (ec98938_7219_1_293 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s)

private theorem ec98938_7219_1_303 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_54 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s)

private theorem ec98938_7219_1_304 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s)

private theorem ec98938_7219_1_305 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_54 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s)

private theorem ec98938_7219_1_306 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec98938_7219_1_216 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 32) (ec98938_7219_1_17 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 (ec98938_7219_1_216 s) (ec98938_7219_1_17 s) Bool.false (nat_lit 32) (nat_lit 0) (ec98938_7219_1_213 s)

private theorem ec98938_7219_1_310 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_71 d) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M)

private theorem ec98938_7219_1_312 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_71 d) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M)

private theorem ec98938_7219_1_314 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) ec98938_7219_1_71 (ec98938_7219_1_295 M) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M)

private theorem ec98938_7219_1_315 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) d t :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M)

private theorem ec98938_7219_1_316 :
    ∀ (M k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_311 M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_311 M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_311 M) (Nat.add k l) (Bool.or s t) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_311 M)

private theorem ec98938_7219_1_326 :
    ∀ (M : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7219_1_15 M) :=
  fun (M : Nat) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_65 (ec98938_7219_1_15 M) ec98938_7219_1_291 (ec98938_7219_1_68 M hM)

private theorem ec98938_7219_1_327 :
    ∀ (M : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_311 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7219_1_35) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_311 M) y l → @LE.le Real Real.instLE ec98938_7219_1_35 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_311 M) (Nat.add k l) Bool.false :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7219_1_311 M) ec98938_7219_1_35

private theorem ec98938_7219_1_332 :
    ∀ (M : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_116 d) :=
  fun (M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R)

private theorem ec98938_7219_1_333 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s) d t :=
  fun (s : Nat) ↦ ec98938_7219_1_102 (ec98938_7219_1_318 s)

private theorem ec98938_7219_1_334 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s) ec98938_7219_1_73 (ec98938_7219_1_318 s) :=
  fun (s : Nat) ↦ ec98938_7219_1_105 (ec98938_7219_1_318 s)

private theorem ec98938_7219_1_335 :
    ∀ (M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) ec98938_7219_1_116 (ec98938_7219_1_317 M R) :=
  fun (M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R)

private theorem ec98938_7219_1_337 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_73 d) :=
  fun (s : Nat) ↦ ec98938_7219_1_94 (ec98938_7219_1_318 s)

private theorem ec98938_7219_1_338 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_73 d) :=
  fun (s : Nat) ↦ ec98938_7219_1_104 (ec98938_7219_1_318 s)

private theorem ec98938_7219_1_339 :
    ∀ (M : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_116 d) :=
  fun (M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R)

private theorem ec98938_7219_1_341 :
    ∀ (M : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) d t :=
  fun (M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R)

private theorem ec98938_7219_1_342 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_340 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_340 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_340 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7219_1_340 s)

private theorem ec98938_7219_1_343 :
    ∀ (M : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_331 M R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_331 M R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_331 M R) (Nat.add k l) (Bool.or s t) :=
  fun (M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_331 M R)

private theorem ec98938_7219_1_344 :
    ∀ (M : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_331 M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_331 M R) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_331 M R) (Nat.add k l) Bool.false :=
  fun (M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_7219_1_331 M R)

private theorem ec98938_7219_1_345 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_340 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_340 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_340 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_340 s)

private theorem ec98938_7219_1_346 :
    ∀ (M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R :=
  fun (M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7219_1_15 M) R (ec98938_7219_1_326 M hM) hR

private theorem ec98938_7219_1_357 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222 ec98938_7219_1_31 ec98938_7219_1_177 :=
  ec98938_7219_1_256 ec98938_7219_1_31 ec98938_7219_1_14 ec98938_7219_1_177 ec98938_7219_1_255

private theorem ec98938_7219_1_360 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_84 d) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R)

private theorem ec98938_7219_1_361 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) d t :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R)

private theorem ec98938_7219_1_363 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_84 d) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R)

private theorem ec98938_7219_1_364 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) ec98938_7219_1_84 (ec98938_7219_1_354 s R) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R)

private theorem ec98938_7219_1_365 :
    ∀ (s : Nat) (R : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_362 s R) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_362 s R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_362 s R) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_362 s R)

private theorem ec98938_7219_1_366 :
    ∀ (s : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_362 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_362 s R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_362 s R) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7219_1_362 s R)

private theorem ec98938_7219_1_372 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_73 d) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_104 (ec98938_7219_1_355 s R)

private theorem ec98938_7219_1_373 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_73 d) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_94 (ec98938_7219_1_355 s R)

private theorem ec98938_7219_1_374 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R) ec98938_7219_1_73 (ec98938_7219_1_355 s R) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_105 (ec98938_7219_1_355 s R)

private theorem ec98938_7219_1_375 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R) d t :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_102 (ec98938_7219_1_355 s R)

private theorem ec98938_7219_1_377 :
    ∀ (s : Nat) (R : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_376 s R) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_376 s R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_376 s R) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_376 s R)

private theorem ec98938_7219_1_378 :
    ∀ (s : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_376 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_376 s R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_376 s R) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7219_1_376 s R)

private theorem ec98938_7219_1_379 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s) ec98938_7219_1_28 ec98938_7219_1_191 :=
  fun (s : Nat) ↦ ec98938_7219_1_268 s ec98938_7219_1_28 (ec98938_7219_1_17 s) ec98938_7219_1_191 (ec98938_7219_1_266 s)

private theorem ec98938_7219_1_381 :
    ∀ (s : Nat), @Eq Real (ec98938_7219_1_165 s) (ec98938_7219_1_17 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec98938_7219_1_165 s) (ec98938_7219_1_17 s) (ec98938_7219_1_165 s) (ec98938_7219_1_22 s ec98938_7219_1_35 (ec98938_7219_1_165 s) ec98938_7219_1_35 (ec98938_7219_1_165 s) (ec98938_7219_1_23 s) ec98938_7219_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 (ec98938_7219_1_165 s))) (ec98938_7219_1_23 s)

private theorem ec98938_7219_1_384 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s) ec98938_7219_1_2 (ec98938_7219_1_81 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s) ec98938_7219_1_2 (ec98938_7219_1_216 s) (ec98938_7219_1_81 s) (ec98938_7219_1_284 s)

private theorem ec98938_7219_1_387 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222 ec98938_7219_1_6 ec98938_7219_1_100 :=
  ec98938_7219_1_256 ec98938_7219_1_6 ec98938_7219_1_16 ec98938_7219_1_100 ec98938_7219_1_357

private theorem ec98938_7219_1_391 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s) ec98938_7219_1_10 ec98938_7219_1_98 :=
  fun (s : Nat) ↦ ec98938_7219_1_268 s ec98938_7219_1_10 ec98938_7219_1_58 ec98938_7219_1_98 (ec98938_7219_1_379 s)

private theorem ec98938_7219_1_392 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s) ec98938_7219_1_20 (ec98938_7219_1_178 s) :=
  fun (s : Nat) ↦ ec98938_7219_1_304 s ec98938_7219_1_20 (ec98938_7219_1_216 s) (ec98938_7219_1_178 s) (ec98938_7219_1_301 s)

private theorem ec98938_7219_1_394 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) ec98938_7219_1_40 (ec98938_7219_1_276 M) :=
  fun (M : Nat) ↦ ec98938_7219_1_315 M ec98938_7219_1_40 (ec98938_7219_1_15 M) (ec98938_7219_1_276 M) (ec98938_7219_1_314 M)

private theorem ec98938_7219_1_397 :
    ∀ (M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) ec98938_7219_1_71 (ec98938_7219_1_295 M) :=
  fun (M : Nat) (R : Real) ↦ ec98938_7219_1_341 M R ec98938_7219_1_71 R (ec98938_7219_1_295 M) (ec98938_7219_1_335 M R)

private theorem ec98938_7219_1_398 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s) ec98938_7219_1_47 (ec98938_7219_1_233 s) :=
  fun (s : Nat) ↦ ec98938_7219_1_333 s ec98938_7219_1_47 (ec98938_7219_1_228 s) (ec98938_7219_1_233 s) (ec98938_7219_1_334 s)

private theorem ec98938_7219_1_400 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s) ec98938_7219_1_1 ec98938_7219_1_117 :=
  fun (s : Nat) ↦ ec98938_7219_1_304 s ec98938_7219_1_1 (ec98938_7219_1_17 s) ec98938_7219_1_117 (ec98938_7219_1_392 s)

private theorem ec98938_7219_1_403 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) ec98938_7219_1_18 (ec98938_7219_1_226 M) :=
  fun (M : Nat) ↦ ec98938_7219_1_315 M ec98938_7219_1_18 ec98938_7219_1_65 (ec98938_7219_1_226 M) (ec98938_7219_1_394 M)

private theorem ec98938_7219_1_404 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) ec98938_7219_1_43 ec98938_7219_1_288 :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_361 s R ec98938_7219_1_43 (ec98938_7219_1_254 s R) ec98938_7219_1_288 (ec98938_7219_1_364 s R)

private theorem ec98938_7219_1_406 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R) ec98938_7219_1_47 (ec98938_7219_1_351 s R) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_375 s R ec98938_7219_1_47 (ec98938_7219_1_11 R) (ec98938_7219_1_351 s R) (ec98938_7219_1_374 s R)

private theorem ec98938_7219_1_408 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s) ec98938_7219_1_27 (ec98938_7219_1_186 s) :=
  fun (s : Nat) ↦ ec98938_7219_1_333 s ec98938_7219_1_27 ec98938_7219_1_16 (ec98938_7219_1_186 s) (ec98938_7219_1_398 s)

private theorem ec98938_7219_1_409 :
    ∀ (M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) ec98938_7219_1_40 (ec98938_7219_1_276 M) :=
  fun (M : Nat) (R : Real) ↦ ec98938_7219_1_341 M R ec98938_7219_1_40 (ec98938_7219_1_15 M) (ec98938_7219_1_276 M) (ec98938_7219_1_397 M R)

private theorem ec98938_7219_1_411 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) ec98938_7219_1_0 ec98938_7219_1_106 :=
  fun (M : Nat) ↦ ec98938_7219_1_315 M ec98938_7219_1_0 (ec98938_7219_1_159 M) ec98938_7219_1_106 (ec98938_7219_1_403 M)

private theorem ec98938_7219_1_412 :
    ∀ (s M : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_196 d) :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)

private theorem ec98938_7219_1_413 :
    ∀ (s M : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_196 d) :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)

private theorem ec98938_7219_1_414 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)

private theorem ec98938_7219_1_416 :
    ∀ (s M : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) d t :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)

private theorem ec98938_7219_1_417 :
    ∀ (s M : Nat) (R : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7219_1_415 s M R)

private theorem ec98938_7219_1_418 :
    ∀ (s M : Nat) (R : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_415 s M R)

private theorem ec98938_7219_1_419 :
    ∀ (s M : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add k l) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7219_1_415 s M R)

private theorem ec98938_7219_1_420 :
    ∀ (s M : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add k l) Bool.true :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7219_1_415 s M R)

private theorem ec98938_7219_1_421 :
    ∀ (s M : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_7219_1_415 s M R)

private theorem ec98938_7219_1_422 :
    ∀ (s M : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7219_1_415 s M R)

private theorem ec98938_7219_1_423 :
    ∀ (s M : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add k l) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_7219_1_415 s M R)

private theorem ec98938_7219_1_424 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_318 s) ec98938_7219_1_3 ec98938_7219_1_97 :=
  fun (s : Nat) ↦ ec98938_7219_1_333 s ec98938_7219_1_3 (ec98938_7219_1_32 s) ec98938_7219_1_97 (ec98938_7219_1_408 s)

private theorem ec98938_7219_1_425 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) ec98938_7219_1_25 ec98938_7219_1_193 :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_361 s R ec98938_7219_1_25 ec98938_7219_1_182 ec98938_7219_1_193 (ec98938_7219_1_404 s R)

private theorem ec98938_7219_1_426 :
    ∀ (M : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7219_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_71 (nat_lit 1)) :=
  fun (M : Nat) ↦ ec98938_7219_1_310 M (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec98938_7219_1_411 M)

private theorem ec98938_7219_1_427 :
    ∀ (M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) ec98938_7219_1_18 (ec98938_7219_1_226 M) :=
  fun (M : Nat) (R : Real) ↦ ec98938_7219_1_341 M R ec98938_7219_1_18 ec98938_7219_1_65 (ec98938_7219_1_226 M) (ec98938_7219_1_409 M R)

private theorem ec98938_7219_1_429 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R) ec98938_7219_1_27 (ec98938_7219_1_292 s R) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_375 s R ec98938_7219_1_27 (ec98938_7219_1_228 s) (ec98938_7219_1_292 s R) (ec98938_7219_1_406 s R)

private theorem ec98938_7219_1_430 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) ec98938_7219_1_5 ec98938_7219_1_114 :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_361 s R ec98938_7219_1_5 ec98938_7219_1_69 ec98938_7219_1_114 (ec98938_7219_1_425 s R)

private theorem ec98938_7219_1_431 :
    ∀ (M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) ec98938_7219_1_0 ec98938_7219_1_106 :=
  fun (M : Nat) (R : Real) ↦ ec98938_7219_1_341 M R ec98938_7219_1_0 (ec98938_7219_1_159 M) ec98938_7219_1_106 (ec98938_7219_1_427 M R)

private theorem ec98938_7219_1_433 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7219_1_73 (ec98938_7219_1_355 s R) ec98938_7219_1_3 ec98938_7219_1_97 :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_375 s R ec98938_7219_1_3 (ec98938_7219_1_254 s R) ec98938_7219_1_97 (ec98938_7219_1_429 s R)

private theorem ec98938_7219_1_434 :
    ∀ (s : Nat) (R : Real), @Eq Real (ec98938_7219_1_56 R (ec98938_7219_1_216 s)) (ec98938_7219_1_247 s R) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec98938_7219_1_56 R (ec98938_7219_1_216 s)) (ec98938_7219_1_247 s R) (ec98938_7219_1_287 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 R (ec98938_7219_1_216 s) (ec98938_7219_1_145 R) (ec98938_7219_1_263 s) (ec98938_7219_1_287 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (ec98938_7219_1_221 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_s845 R ec98938_7219_1_35 (ec98938_7219_1_263 s) (ec98938_7219_1_263 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 (ec98938_7219_1_263 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec98938_7219_1_216 s) R (ec98938_7219_1_263 s) (ec98938_7219_1_145 R) (ec98938_7219_1_287 s R) (ec98938_7219_1_221 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 R (ec98938_7219_1_263 s) ec98938_7219_1_35 (ec98938_7219_1_263 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 (ec98938_7219_1_263 s))))

private theorem ec98938_7219_1_435 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_189 (ec98938_7219_1_407 s M R) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_189 (ec98938_7219_1_264 s M) (ec98938_7219_1_407 s M R) (ec98938_7219_1_414 s M R)

private theorem ec98938_7219_1_436 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7219_1_216 s) R) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ (ec98938_7219_1_237 s R).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s) (Nat.add ec98938_7219_1_120 ec98938_7219_1_176) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7219_1_216 s) (nat_lit 0) (ec98938_7219_1_38 ec98938_7219_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_7219_1_285 s)) (ec98938_7219_1_286 s ec98938_7219_1_2 (ec98938_7219_1_216 s) (ec98938_7219_1_81 s) (ec98938_7219_1_284 s)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_285 s) ec98938_7219_1_120 ec98938_7219_1_176 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7219_1_285 s) ec98938_7219_1_74 Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7219_1_285 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7219_1_17 s) (nat_lit 0) ec98938_7219_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7219_1_285 s)) (ec98938_7219_1_283 s (nat_lit 1) (ec98938_7219_1_17 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132)) (ec98938_7219_1_384 s)) (ec98938_7219_1_290 s hs))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7219_1_285 s) (ec98938_7219_1_36 s) (ec98938_7219_1_216 s) ec98938_7219_1_78 ec98938_7219_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7219_1_285 s) (ec98938_7219_1_17 s) ec98938_7219_1_45 (nat_lit 32) (ec98938_7219_1_286 s (nat_lit 1) (ec98938_7219_1_17 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132)) (ec98938_7219_1_384 s))) (ec98938_7219_1_283 s ec98938_7219_1_2 (ec98938_7219_1_216 s) (ec98938_7219_1_81 s) (ec98938_7219_1_284 s)) (ec98938_7219_1_306 s)))) (ec98938_7219_1_346 M R hM hR)

private theorem ec98938_7219_1_437 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_180 (ec98938_7219_1_399 s M R) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_180 (ec98938_7219_1_294 s M) (ec98938_7219_1_399 s M R) (ec98938_7219_1_435 s M R)

private theorem ec98938_7219_1_438 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)) (ec98938_7219_1_247 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_196 ec98938_7219_1_171) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_412 s M R ec98938_7219_1_171 (ec98938_7219_1_247 s R) (ec98938_7219_1_395 s M R) (ec98938_7219_1_437 s M R)

private theorem ec98938_7219_1_439 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_171 (ec98938_7219_1_395 s M R) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_171 (ec98938_7219_1_247 s R) (ec98938_7219_1_395 s M R) (ec98938_7219_1_437 s M R)

private theorem ec98938_7219_1_440 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_162 (ec98938_7219_1_388 s M R) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_162 (ec98938_7219_1_121 s R) (ec98938_7219_1_388 s M R) (ec98938_7219_1_439 s M R)

private theorem ec98938_7219_1_441 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_155 (ec98938_7219_1_385 s M) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_155 R (ec98938_7219_1_385 s M) (ec98938_7219_1_440 s M R)

private theorem ec98938_7219_1_442 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_129 (ec98938_7219_1_383 s M) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_129 (ec98938_7219_1_15 M) (ec98938_7219_1_383 s M) (ec98938_7219_1_441 s M R)

private theorem ec98938_7219_1_443 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_119 (ec98938_7219_1_369 s M) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_119 ec98938_7219_1_65 (ec98938_7219_1_369 s M) (ec98938_7219_1_442 s M R)

private theorem ec98938_7219_1_444 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_80 (ec98938_7219_1_353 s M) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_80 (ec98938_7219_1_17 s) (ec98938_7219_1_353 s M) (ec98938_7219_1_443 s M R)

private theorem ec98938_7219_1_445 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)) (ec98938_7219_1_206 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_196 ec98938_7219_1_48) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_412 s M R ec98938_7219_1_48 (ec98938_7219_1_206 s M) (ec98938_7219_1_298 s M) (ec98938_7219_1_444 s M R)

private theorem ec98938_7219_1_446 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_48 (ec98938_7219_1_298 s M) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_48 (ec98938_7219_1_206 s M) (ec98938_7219_1_298 s M) (ec98938_7219_1_444 s M R)

private theorem ec98938_7219_1_447 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_30 (ec98938_7219_1_229 M) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_30 (ec98938_7219_1_192 s M) (ec98938_7219_1_229 M) (ec98938_7219_1_446 s M R)

private theorem ec98938_7219_1_448 :
    ∀ (s M : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) ec98938_7219_1_4 ec98938_7219_1_108 :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_416 s M R ec98938_7219_1_4 (ec98938_7219_1_159 M) ec98938_7219_1_108 (ec98938_7219_1_447 s M R)

private theorem ec98938_7219_1_449 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)) ec98938_7219_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_196 (nat_lit 1)) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_412 s M R (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5504)) (ec98938_7219_1_448 s M R)

private theorem ec98938_7219_1_450 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7219_1_15 M) ec98938_7219_1_65) (Nat.add ec98938_7219_1_249 ec98938_7219_1_242) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_421 s M R (ec98938_7219_1_15 M) ec98938_7219_1_65 ec98938_7219_1_249 ec98938_7219_1_242 (ec98938_7219_1_412 s M R ec98938_7219_1_129 (ec98938_7219_1_15 M) (ec98938_7219_1_383 s M) (ec98938_7219_1_441 s M R)) (ec98938_7219_1_412 s M R ec98938_7219_1_119 ec98938_7219_1_65 (ec98938_7219_1_369 s M) (ec98938_7219_1_442 s M R))

private theorem ec98938_7219_1_451 :
    ∀ (s M : Nat) (R : Real), @LE.le Real Real.instLE ec98938_7219_1_62 (ec98938_7219_1_247 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_215 ec98938_7219_1_273) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_419 s M R ec98938_7219_1_62 (ec98938_7219_1_247 s R) ec98938_7219_1_215 ec98938_7219_1_273 (ec98938_7219_1_422 s M R ec98938_7219_1_35 ec98938_7219_1_205 (nat_lit 32) (ec98938_7219_1_413 s M R (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5504)) (ec98938_7219_1_448 s M R))) (ec98938_7219_1_438 s M R)

private theorem ec98938_7219_1_452 :
    ∀ (s M : Nat) (R : Real), @Eq Real (ec98938_7219_1_294 s M) (ec98938_7219_1_41 (ec98938_7219_1_264 s M)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_277 ec98938_7219_1_323) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_423 s M R (ec98938_7219_1_294 s M) (ec98938_7219_1_41 (ec98938_7219_1_264 s M)) ec98938_7219_1_277 ec98938_7219_1_323 (ec98938_7219_1_413 s M R ec98938_7219_1_180 (ec98938_7219_1_294 s M) (ec98938_7219_1_399 s M R) (ec98938_7219_1_435 s M R)) (ec98938_7219_1_421 s M R ec98938_7219_1_35 (ec98938_7219_1_264 s M) ec98938_7219_1_201 ec98938_7219_1_282 (ec98938_7219_1_449 s M R) (ec98938_7219_1_412 s M R ec98938_7219_1_189 (ec98938_7219_1_264 s M) (ec98938_7219_1_407 s M R) (ec98938_7219_1_414 s M R)))

private theorem ec98938_7219_1_453 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_277 ec98938_7219_1_323) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_452 s M R (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 ec98938_7219_1_35 (ec98938_7219_1_264 s M))

private theorem ec98938_7219_1_454 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ (nat_lit 31)) ec98938_7219_1_380) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_417 s M R ec98938_7219_1_380 Bool.false (nat_lit 31) (ec98938_7219_1_453 s M R)

private theorem ec98938_7219_1_455 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_260 ec98938_7219_1_273) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_419 s M R (ec98938_7219_1_12 R) (ec98938_7219_1_247 s R) ec98938_7219_1_260 ec98938_7219_1_273 (ec98938_7219_1_422 s M R R ec98938_7219_1_257 (nat_lit 32) (ec98938_7219_1_413 s M R ec98938_7219_1_155 R (ec98938_7219_1_385 s M) (ec98938_7219_1_440 s M R))) (ec98938_7219_1_438 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe_s845 R ec98938_7219_1_62 (ec98938_7219_1_216 s) (ec98938_7219_1_12 R) (ec98938_7219_1_247 s R) (ec98938_7219_1_8 R ec98938_7219_1_35 R (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec98938_7219_1_145 R) R (ec98938_7219_1_145 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 R ec98938_7219_1_35 (ec98938_7219_1_145 R) ec98938_7219_1_35 (ec98938_7219_1_145 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) ec98938_7219_1_49 (ec98938_7219_1_153 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R))) (ec98938_7219_1_434 s R) (ec98938_7219_1_346 M R hM hR) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s) (Nat.add ec98938_7219_1_190 ec98938_7219_1_204) ec98938_7219_1_62 (ec98938_7219_1_216 s) (Nat.mul (nat_lit 32) ec98938_7219_1_82) (ec98938_7219_1_61 ec98938_7219_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_7219_1_302 s) ec98938_7219_1_35 ec98938_7219_1_82 (nat_lit 32) (ec98938_7219_1_303 s (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec98938_7219_1_400 s))) (ec98938_7219_1_305 s ec98938_7219_1_20 (ec98938_7219_1_216 s) (ec98938_7219_1_178 s) (ec98938_7219_1_301 s)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_302 s) ec98938_7219_1_190 ec98938_7219_1_204 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7219_1_302 s) ec98938_7219_1_179 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7219_1_302 s) ec98938_7219_1_35 (ec98938_7219_1_17 s) ec98938_7219_1_77 ec98938_7219_1_115 (ec98938_7219_1_305 s (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec98938_7219_1_400 s)) (ec98938_7219_1_303 s ec98938_7219_1_1 (ec98938_7219_1_17 s) ec98938_7219_1_117 (ec98938_7219_1_392 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s) (Nat.add ec98938_7219_1_137 ec98938_7219_1_240) ec98938_7219_1_35 (ec98938_7219_1_17 s) (ec98938_7219_1_64 (nat_lit 1)) (ec98938_7219_1_66 ec98938_7219_1_28) (ec98938_7219_1_267 s (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_7219_1_391 s)) (ec98938_7219_1_269 s ec98938_7219_1_28 (ec98938_7219_1_17 s) ec98938_7219_1_191 (ec98938_7219_1_266 s)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7219_1_270 s) ec98938_7219_1_137 ec98938_7219_1_240 Bool.false Bool.false (ec98938_7219_1_272 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_58 (nat_lit 0) ec98938_7219_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7219_1_270 s)) (ec98938_7219_1_267 s ec98938_7219_1_10 ec98938_7219_1_58 ec98938_7219_1_98 (ec98938_7219_1_379 s)) ec98938_7219_1_234) (ec98938_7219_1_272 s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98938_7219_1_58 ec98938_7219_1_35) (ec98938_7219_1_17 s) ec98938_7219_1_183 ec98938_7219_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7219_1_270 s) ec98938_7219_1_58 ec98938_7219_1_35 ec98938_7219_1_110 ec98938_7219_1_76 (ec98938_7219_1_269 s ec98938_7219_1_10 ec98938_7219_1_58 ec98938_7219_1_98 (ec98938_7219_1_379 s)) (ec98938_7219_1_269 s (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_7219_1_391 s))) (ec98938_7219_1_267 s ec98938_7219_1_28 (ec98938_7219_1_17 s) ec98938_7219_1_191 (ec98938_7219_1_266 s)) (ec98938_7219_1_59 s hs).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7219_1_302 s) (ec98938_7219_1_36 s) (ec98938_7219_1_216 s) ec98938_7219_1_144 ec98938_7219_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7219_1_302 s) (ec98938_7219_1_17 s) ec98938_7219_1_99 (nat_lit 32) (ec98938_7219_1_305 s ec98938_7219_1_1 (ec98938_7219_1_17 s) ec98938_7219_1_117 (ec98938_7219_1_392 s))) (ec98938_7219_1_303 s ec98938_7219_1_20 (ec98938_7219_1_216 s) (ec98938_7219_1_178 s) (ec98938_7219_1_301 s)) (ec98938_7219_1_306 s)))))

private theorem ec98938_7219_1_456 :
    ∀ (s M : Nat) (R : Real), @LE.le Real Real.instLE (ec98938_7219_1_33 s) (ec98938_7219_1_206 s M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_246 ec98938_7219_1_231) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_419 s M R (ec98938_7219_1_33 s) (ec98938_7219_1_206 s M) ec98938_7219_1_246 ec98938_7219_1_231 (ec98938_7219_1_422 s M R (ec98938_7219_1_17 s) ec98938_7219_1_241 (nat_lit 2) (ec98938_7219_1_413 s M R ec98938_7219_1_80 (ec98938_7219_1_17 s) (ec98938_7219_1_353 s M) (ec98938_7219_1_443 s M R))) (ec98938_7219_1_445 s M R)

private theorem ec98938_7219_1_457 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_376 s R) (Nat.add ec98938_7219_1_214 ec98938_7219_1_307) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_377 s R ec98938_7219_1_214 ec98938_7219_1_307 Bool.false Bool.false (ec98938_7219_1_378 s R ec98938_7219_1_57 (ec98938_7219_1_228 s) ec98938_7219_1_136 ec98938_7219_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7219_1_376 s R) ec98938_7219_1_35 ec98938_7219_1_101 (nat_lit 5) (ec98938_7219_1_372 s R (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec98938_7219_1_433 s R))) (ec98938_7219_1_373 s R ec98938_7219_1_27 (ec98938_7219_1_228 s) (ec98938_7219_1_292 s R) (ec98938_7219_1_406 s R)) (ec98938_7219_1_95 (ec98938_7219_1_318 s) (Nat.add ec98938_7219_1_152 ec98938_7219_1_322) ec98938_7219_1_57 (ec98938_7219_1_228 s) ec98938_7219_1_134 ec98938_7219_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_7219_1_340 s) ec98938_7219_1_35 ec98938_7219_1_109 (nat_lit 5) (ec98938_7219_1_337 s (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec98938_7219_1_424 s))) (ec98938_7219_1_338 s ec98938_7219_1_47 (ec98938_7219_1_228 s) (ec98938_7219_1_233 s) (ec98938_7219_1_334 s)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec98938_7219_1_345 s ec98938_7219_1_152 ec98938_7219_1_322 Bool.false Bool.false (ec98938_7219_1_342 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7219_1_32 s) (nat_lit 0) ec98938_7219_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7219_1_340 s)) (ec98938_7219_1_337 s ec98938_7219_1_3 (ec98938_7219_1_32 s) ec98938_7219_1_97 (ec98938_7219_1_408 s)) (ec98938_7219_1_88 (ec98938_7219_1_32 s) ec98938_7219_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec98938_7219_1_35 (ec98938_7219_1_17 s) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 s).2 (ec98938_7219_1_290 s hs)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (ec98938_7219_1_345 s ec98938_7219_1_214 ec98938_7219_1_278 Bool.false Bool.false (ec98938_7219_1_342 s ec98938_7219_1_57 ec98938_7219_1_16 ec98938_7219_1_136 ec98938_7219_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7219_1_340 s) ec98938_7219_1_35 ec98938_7219_1_101 (nat_lit 5) (ec98938_7219_1_338 s (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec98938_7219_1_424 s))) (ec98938_7219_1_337 s ec98938_7219_1_27 ec98938_7219_1_16 (ec98938_7219_1_186 s) (ec98938_7219_1_398 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222 (Nat.add ec98938_7219_1_198 ec98938_7219_1_200) ec98938_7219_1_57 ec98938_7219_1_16 (Nat.mul (nat_lit 5) ec98938_7219_1_83) (ec98938_7219_1_55 ec98938_7219_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec98938_7219_1_252 ec98938_7219_1_35 ec98938_7219_1_83 (nat_lit 5) (ec98938_7219_1_251 (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec98938_7219_1_387)) (ec98938_7219_1_253 ec98938_7219_1_6 ec98938_7219_1_16 ec98938_7219_1_100 ec98938_7219_1_357) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec98938_7219_1_252 ec98938_7219_1_198 ec98938_7219_1_200 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec98938_7219_1_252 ec98938_7219_1_188 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 ec98938_7219_1_252 ec98938_7219_1_35 ec98938_7219_1_14 ec98938_7219_1_72 ec98938_7219_1_138 (ec98938_7219_1_253 (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec98938_7219_1_387) (ec98938_7219_1_251 ec98938_7219_1_31 ec98938_7219_1_14 ec98938_7219_1_177 ec98938_7219_1_255) (ec98938_7219_1_50 ec98938_7219_1_182 ec98938_7219_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7219_1_182 ec98938_7219_1_35 ec98938_7219_1_227) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7219_1_14 ec98938_7219_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.true))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec98938_7219_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_7219_1_14) ec98938_7219_1_16 ec98938_7219_1_148 ec98938_7219_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec98938_7219_1_252 ec98938_7219_1_14 ec98938_7219_1_142 (nat_lit 5) (ec98938_7219_1_253 ec98938_7219_1_31 ec98938_7219_1_14 ec98938_7219_1_177 ec98938_7219_1_255)) (ec98938_7219_1_251 ec98938_7219_1_6 ec98938_7219_1_16 ec98938_7219_1_100 ec98938_7219_1_357) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 32) (nat_lit 5) (nat_lit 2) ((by decide +kernel))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7219_1_340 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7219_1_32 s) ec98938_7219_1_16) (ec98938_7219_1_228 s) ec98938_7219_1_208 ec98938_7219_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7219_1_340 s) (ec98938_7219_1_32 s) ec98938_7219_1_16 ec98938_7219_1_139 ec98938_7219_1_157 (ec98938_7219_1_338 s ec98938_7219_1_3 (ec98938_7219_1_32 s) ec98938_7219_1_97 (ec98938_7219_1_408 s)) (ec98938_7219_1_338 s ec98938_7219_1_27 ec98938_7219_1_16 (ec98938_7219_1_186 s) (ec98938_7219_1_398 s))) (ec98938_7219_1_337 s ec98938_7219_1_47 (ec98938_7219_1_228 s) (ec98938_7219_1_233 s) (ec98938_7219_1_334 s)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_s845 Bool.true (ec98938_7219_1_216 s) (ec98938_7219_1_17 s) Bool.false (nat_lit 32) (nat_lit 1) (ec98938_7219_1_213 s) ((by decide +kernel))).1 (ec98938_7219_1_290 s hs))))))) (ec98938_7219_1_377 s R ec98938_7219_1_175 ec98938_7219_1_275 Bool.false Bool.false (ec98938_7219_1_378 s R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7219_1_11 R) (nat_lit 0) ec98938_7219_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7219_1_376 s R)) (ec98938_7219_1_373 s R ec98938_7219_1_47 (ec98938_7219_1_11 R) (ec98938_7219_1_351 s R) (ec98938_7219_1_374 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7219_1_37 M) (ec98938_7219_1_11 R) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_86 (ec98938_7219_1_37 M) (ec98938_7219_1_88 ec98938_7219_1_86 ec98938_7219_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7219_1_86 ec98938_7219_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.true ec98938_7219_1_65 ec98938_7219_1_35 ec98938_7219_1_194))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec98938_7219_1_65 (ec98938_7219_1_15 M) (ec98938_7219_1_68 M hM) ec98938_7219_1_291)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true (ec98938_7219_1_15 M) R hR (ec98938_7219_1_326 M hM)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7219_1_376 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7219_1_228 s) (ec98938_7219_1_11 R)) (ec98938_7219_1_254 s R) ec98938_7219_1_232 ec98938_7219_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7219_1_376 s R) (ec98938_7219_1_228 s) (ec98938_7219_1_11 R) ec98938_7219_1_157 ec98938_7219_1_161 (ec98938_7219_1_372 s R ec98938_7219_1_27 (ec98938_7219_1_228 s) (ec98938_7219_1_292 s R) (ec98938_7219_1_406 s R)) (ec98938_7219_1_372 s R ec98938_7219_1_47 (ec98938_7219_1_11 R) (ec98938_7219_1_351 s R) (ec98938_7219_1_374 s R))) (ec98938_7219_1_373 s R ec98938_7219_1_3 (ec98938_7219_1_254 s R) ec98938_7219_1_97 (ec98938_7219_1_429 s R)) ((ec98938_7219_1_237 s R).2.2.2.2.2.2.2.2.2.2.1 (ec98938_7219_1_436 s M R hs hM hR))))

private theorem ec98938_7219_1_458 :
    ∀ (s M : Nat) (R : Real), @Eq Real ec98938_7219_1_65 ec98938_7219_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_243 ec98938_7219_1_201) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_423 s M R ec98938_7219_1_65 ec98938_7219_1_35 ec98938_7219_1_243 ec98938_7219_1_201 (ec98938_7219_1_413 s M R ec98938_7219_1_119 ec98938_7219_1_65 (ec98938_7219_1_369 s M) (ec98938_7219_1_442 s M R)) (ec98938_7219_1_449 s M R)

private theorem ec98938_7219_1_459 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_243 ec98938_7219_1_201) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_458 s M R ec98938_7219_1_194

private theorem ec98938_7219_1_460 :
    ∀ (s M : Nat) (R : Real), @Eq Real (ec98938_7219_1_192 s M) (ec98938_7219_1_206 s M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_220 ec98938_7219_1_231) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_423 s M R (ec98938_7219_1_192 s M) (ec98938_7219_1_206 s M) ec98938_7219_1_220 ec98938_7219_1_231 (ec98938_7219_1_413 s M R ec98938_7219_1_30 (ec98938_7219_1_192 s M) (ec98938_7219_1_229 M) (ec98938_7219_1_446 s M R)) (ec98938_7219_1_445 s M R)

private theorem ec98938_7219_1_461 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_220 ec98938_7219_1_231) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_460 s M R (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_s845 s (ec98938_7219_1_143 M))

private theorem ec98938_7219_1_462 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ (nat_lit 31)) ec98938_7219_1_300) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_417 s M R ec98938_7219_1_300 Bool.false (nat_lit 31) (ec98938_7219_1_459 s M R)

private theorem ec98938_7219_1_463 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ (nat_lit 31)) ec98938_7219_1_299) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_417 s M R ec98938_7219_1_299 Bool.false (nat_lit 31) (ec98938_7219_1_461 s M R)

private theorem ec98938_7219_1_464 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7219_1_415 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7219_1_159 M) (ec98938_7219_1_192 s M)) (Nat.add ec98938_7219_1_210 ec98938_7219_1_224) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_421 s M R (ec98938_7219_1_159 M) (ec98938_7219_1_192 s M) ec98938_7219_1_210 ec98938_7219_1_224 (ec98938_7219_1_412 s M R ec98938_7219_1_4 (ec98938_7219_1_159 M) ec98938_7219_1_108 (ec98938_7219_1_447 s M R)) (ec98938_7219_1_412 s M R ec98938_7219_1_30 (ec98938_7219_1_192 s M) (ec98938_7219_1_229 M) (ec98938_7219_1_446 s M R))

private theorem ec98938_7219_1_465 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) ec98938_7219_1_382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_308 ec98938_7219_1_382) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_308 ec98938_7219_1_382 Bool.false Bool.false (ec98938_7219_1_462 s M R)

private theorem ec98938_7219_1_466 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @LE.le Real Real.instLE ec98938_7219_1_57 (ec98938_7219_1_254 s R) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_95 (ec98938_7219_1_355 s R) (ec98938_7219_1_218 ec98938_7219_1_307) ec98938_7219_1_57 (ec98938_7219_1_254 s R) ec98938_7219_1_134 ec98938_7219_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_7219_1_376 s R) ec98938_7219_1_35 ec98938_7219_1_109 (nat_lit 5) (ec98938_7219_1_373 s R (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec98938_7219_1_433 s R))) (ec98938_7219_1_372 s R ec98938_7219_1_3 (ec98938_7219_1_254 s R) ec98938_7219_1_97 (ec98938_7219_1_429 s R)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec98938_7219_1_457 s M R hs hM hR)

private theorem ec98938_7219_1_467 :
    ∀ (s M : Nat) (R : Real), @Eq Real (ec98938_7219_1_264 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7219_1_159 M) (ec98938_7219_1_192 s M)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_281 ec98938_7219_1_296) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_423 s M R (ec98938_7219_1_264 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7219_1_159 M) (ec98938_7219_1_192 s M)) ec98938_7219_1_281 ec98938_7219_1_296 (ec98938_7219_1_413 s M R ec98938_7219_1_189 (ec98938_7219_1_264 s M) (ec98938_7219_1_407 s M R) (ec98938_7219_1_414 s M R)) (ec98938_7219_1_464 s M R)

private theorem ec98938_7219_1_468 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_281 ec98938_7219_1_296) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_467 s M R (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add_s845 (ec98938_7219_1_143 M) (ec98938_7219_1_181 s M))

private theorem ec98938_7219_1_469 :
    ∀ (s M : Nat) (R : Real), @LE.le Real Real.instLE (ec98938_7219_1_206 s M) (ec98938_7219_1_160 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_236 ec98938_7219_1_328) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_419 s M R (ec98938_7219_1_206 s M) (ec98938_7219_1_160 s R) ec98938_7219_1_236 ec98938_7219_1_328 (ec98938_7219_1_413 s M R ec98938_7219_1_48 (ec98938_7219_1_206 s M) (ec98938_7219_1_298 s M) (ec98938_7219_1_444 s M R)) (ec98938_7219_1_421 s M R (ec98938_7219_1_17 s) (ec98938_7219_1_121 s R) ec98938_7219_1_238 ec98938_7219_1_262 (ec98938_7219_1_412 s M R ec98938_7219_1_80 (ec98938_7219_1_17 s) (ec98938_7219_1_353 s M) (ec98938_7219_1_443 s M R)) (ec98938_7219_1_412 s M R ec98938_7219_1_162 (ec98938_7219_1_121 s R) (ec98938_7219_1_388 s M R) (ec98938_7219_1_439 s M R)))

private theorem ec98938_7219_1_470 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_362 s R) (Nat.add ec98938_7219_1_132 ec98938_7219_1_167) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_366 s R ec98938_7219_1_57 (ec98938_7219_1_254 s R) ec98938_7219_1_132 ec98938_7219_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7219_1_362 s R) ec98938_7219_1_35 ec98938_7219_1_113 (nat_lit 5) (ec98938_7219_1_360 s R (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec98938_7219_1_430 s R))) (ec98938_7219_1_363 s R ec98938_7219_1_43 (ec98938_7219_1_254 s R) ec98938_7219_1_288 (ec98938_7219_1_364 s R)) (ec98938_7219_1_466 s M R hs hM hR)

private theorem ec98938_7219_1_471 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ (nat_lit 31)) ec98938_7219_1_359) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_417 s M R ec98938_7219_1_359 Bool.false (nat_lit 31) (ec98938_7219_1_468 s M R)

private theorem ec98938_7219_1_472 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) ec98938_7219_1_390 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_368 ec98938_7219_1_390) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_368 ec98938_7219_1_390 Bool.false Bool.false (ec98938_7219_1_471 s M R)

private theorem ec98938_7219_1_473 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_246 ec98938_7219_1_231) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ ec98938_7219_1_456 s M R (ec98938_7219_1_24 s ec98938_7219_1_63 (ec98938_7219_1_159 M) (ec98938_7219_1_33 s) (ec98938_7219_1_206 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_s845 (ec98938_7219_1_17 s) (nat_lit 2) ec98938_7219_1_35 (ec98938_7219_1_17 s) (ec98938_7219_1_381 s)) (ec98938_7219_1_207 s M) (ec98938_7219_1_290 s hs) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M) (Nat.add ec98938_7219_1_209 ec98938_7219_1_320) ec98938_7219_1_63 (ec98938_7219_1_159 M) (Nat.mul (nat_lit 2) ec98938_7219_1_111) (ec98938_7219_1_90 ec98938_7219_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_7219_1_311 M) ec98938_7219_1_35 ec98938_7219_1_111 (nat_lit 2) (ec98938_7219_1_312 M (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec98938_7219_1_411 M))) (ec98938_7219_1_310 M ec98938_7219_1_0 (ec98938_7219_1_159 M) ec98938_7219_1_106 (ec98938_7219_1_403 M)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec98938_7219_1_316 M ec98938_7219_1_209 ec98938_7219_1_320 Bool.false Bool.false (ec98938_7219_1_327 M (ec98938_7219_1_15 M) ec98938_7219_1_107 ec98938_7219_1_166 (ec98938_7219_1_426 M) (ec98938_7219_1_312 M ec98938_7219_1_40 (ec98938_7219_1_15 M) (ec98938_7219_1_276 M) (ec98938_7219_1_314 M)) (ec98938_7219_1_50 ec98938_7219_1_65 (ec98938_7219_1_15 M) ec98938_7219_1_250 (ec98938_7219_1_68 M hM))) (ec98938_7219_1_316 M ec98938_7219_1_203 ec98938_7219_1_280 Bool.false Bool.false (ec98938_7219_1_327 M ec98938_7219_1_65 ec98938_7219_1_107 ec98938_7219_1_151 (ec98938_7219_1_426 M) (ec98938_7219_1_312 M ec98938_7219_1_18 ec98938_7219_1_65 (ec98938_7219_1_226 M) (ec98938_7219_1_394 M)) ec98938_7219_1_250) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7219_1_311 M) (ec98938_7219_1_127 M) (ec98938_7219_1_159 M) ec98938_7219_1_235 ec98938_7219_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7219_1_311 M) (ec98938_7219_1_15 M) ec98938_7219_1_65 ec98938_7219_1_168 ec98938_7219_1_154 (ec98938_7219_1_310 M ec98938_7219_1_40 (ec98938_7219_1_15 M) (ec98938_7219_1_276 M) (ec98938_7219_1_314 M)) (ec98938_7219_1_310 M ec98938_7219_1_18 ec98938_7219_1_65 (ec98938_7219_1_226 M) (ec98938_7219_1_394 M))) (ec98938_7219_1_312 M ec98938_7219_1_0 (ec98938_7219_1_159 M) ec98938_7219_1_106 (ec98938_7219_1_403 M)) (ec98938_7219_1_51 M))))))

private theorem ec98938_7219_1_474 :
    ∀ (s M : Nat) (R : Real), @Eq Real (ec98938_7219_1_159 M) (ec98938_7219_1_127 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_212 ec98938_7219_1_324) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_423 s M R (ec98938_7219_1_159 M) (ec98938_7219_1_127 M) ec98938_7219_1_212 ec98938_7219_1_324 (ec98938_7219_1_413 s M R ec98938_7219_1_4 (ec98938_7219_1_159 M) ec98938_7219_1_108 (ec98938_7219_1_447 s M R)) (ec98938_7219_1_450 s M R)

private theorem ec98938_7219_1_475 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_212 ec98938_7219_1_324) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_474 s M R (ec98938_7219_1_51 M)

private theorem ec98938_7219_1_476 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_362 s R) (Nat.add ec98938_7219_1_217 ec98938_7219_1_223) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_365 s R ec98938_7219_1_217 ec98938_7219_1_223 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7219_1_362 s R) ec98938_7219_1_202 Bool.false (nat_lit 4) (ec98938_7219_1_366 s R ec98938_7219_1_182 ec98938_7219_1_35 ec98938_7219_1_156 ec98938_7219_1_96 (ec98938_7219_1_360 s R ec98938_7219_1_25 ec98938_7219_1_182 ec98938_7219_1_193 (ec98938_7219_1_404 s R)) (ec98938_7219_1_363 s R (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec98938_7219_1_430 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec98938_7219_1_182 ec98938_7219_1_35 ec98938_7219_1_227))) (ec98938_7219_1_470 s M R hs hM hR)

private theorem ec98938_7219_1_477 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ (nat_lit 31)) ec98938_7219_1_313) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ ec98938_7219_1_417 s M R ec98938_7219_1_313 Bool.false (nat_lit 31) (ec98938_7219_1_473 s M R hs hM)

private theorem ec98938_7219_1_478 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ (nat_lit 31)) ec98938_7219_1_356) Bool.false :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_417 s M R ec98938_7219_1_356 Bool.false (nat_lit 31) (ec98938_7219_1_475 s M R)

private theorem ec98938_7219_1_479 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) ec98938_7219_1_347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_319 ec98938_7219_1_347) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_319 ec98938_7219_1_347 Bool.false Bool.false (ec98938_7219_1_477 s M R hs hM)

private theorem ec98938_7219_1_480 :
    ∀ (s M : Nat) (R : Real), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_230 ec98938_7219_1_330) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_230 ec98938_7219_1_330 Bool.true Bool.false (ec98938_7219_1_417 s M R ec98938_7219_1_211 Bool.true (nat_lit 863) (ec98938_7219_1_420 s M R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_35 (nat_lit 0) ec98938_7219_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7219_1_415 s M R)) (ec98938_7219_1_449 s M R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (ec98938_7219_1_417 s M R ec98938_7219_1_329 Bool.false (nat_lit 31) (ec98938_7219_1_419 s M R (ec98938_7219_1_15 M) R ec98938_7219_1_248 ec98938_7219_1_258 (ec98938_7219_1_413 s M R ec98938_7219_1_129 (ec98938_7219_1_15 M) (ec98938_7219_1_383 s M) (ec98938_7219_1_441 s M R)) (ec98938_7219_1_412 s M R ec98938_7219_1_155 R (ec98938_7219_1_385 s M) (ec98938_7219_1_440 s M R)) hR))

private theorem ec98938_7219_1_481 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) ec98938_7219_1_309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_358 ec98938_7219_1_309) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_358 ec98938_7219_1_309 Bool.false Bool.false (ec98938_7219_1_478 s M R)

private theorem ec98938_7219_1_482 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_362 s R) (Nat.add ec98938_7219_1_158 ec98938_7219_1_297) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_365 s R ec98938_7219_1_158 ec98938_7219_1_297 Bool.false Bool.false (ec98938_7219_1_366 s R ec98938_7219_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7219_1_135 (nat_lit 0) (ec98938_7219_1_360 s R ec98938_7219_1_5 ec98938_7219_1_69 ec98938_7219_1_114 (ec98938_7219_1_425 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_7219_1_362 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec98938_7219_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true))) (ec98938_7219_1_476 s M R hs hM hR)

private theorem ec98938_7219_1_483 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @LE.le Real Real.instLE ec98938_7219_1_225 (ec98938_7219_1_254 s R) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R) (Nat.add ec98938_7219_1_158 ec98938_7219_1_297) ec98938_7219_1_225 (ec98938_7219_1_254 s R) (Nat.add ec98938_7219_1_133 ec98938_7219_1_163) (ec98938_7219_1_87 ec98938_7219_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_7219_1_362 s R) ec98938_7219_1_69 ec98938_7219_1_187 ec98938_7219_1_133 ec98938_7219_1_163 (ec98938_7219_1_363 s R ec98938_7219_1_5 ec98938_7219_1_69 ec98938_7219_1_114 (ec98938_7219_1_425 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_7219_1_362 s R) ec98938_7219_1_182 ec98938_7219_1_150 (nat_lit 5) (ec98938_7219_1_363 s R ec98938_7219_1_25 ec98938_7219_1_182 ec98938_7219_1_193 (ec98938_7219_1_404 s R)))) (ec98938_7219_1_360 s R ec98938_7219_1_43 (ec98938_7219_1_254 s R) ec98938_7219_1_288 (ec98938_7219_1_364 s R)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec98938_7219_1_482 s M R hs hM hR)

private theorem ec98938_7219_1_484 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec98938_7219_1_247 s R) ec98938_7219_1_62 → False :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLt_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec98938_7219_1_247 s R) ec98938_7219_1_62) (ec98938_7219_1_254 s R) ec98938_7219_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_s845 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 5) (ec98938_7219_1_247 s R) ec98938_7219_1_35 (ec98938_7219_1_436 s M R hs hM hR)) (ec98938_7219_1_483 s M R hs hM hR)

private theorem ec98938_7219_1_485 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @LE.le Real Real.instLE ec98938_7219_1_62 (ec98938_7219_1_247 s R) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_s845 (ec98938_7219_1_247 s R) ec98938_7219_1_62 (ec98938_7219_1_484 s M R hs hM hR)

private theorem ec98938_7219_1_486 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_236 ec98938_7219_1_328) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_469 s M R (ec98938_7219_1_24 s (ec98938_7219_1_159 M) (ec98938_7219_1_67 R) (ec98938_7219_1_206 s M) (ec98938_7219_1_160 s R) (ec98938_7219_1_207 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add_s845 (ec98938_7219_1_17 s) ec98938_7219_1_35 R (ec98938_7219_1_17 s) (ec98938_7219_1_121 s R) (ec98938_7219_1_381 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec98938_7219_1_93 s R) (ec98938_7219_1_121 s R) (ec98938_7219_1_195 s R) (ec98938_7219_1_22 s R (ec98938_7219_1_165 s) (ec98938_7219_1_145 R) (ec98938_7219_1_195 s R) (ec98938_7219_1_23 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_s845 (ec98938_7219_1_17 s) ec98938_7219_1_35 (ec98938_7219_1_145 R) (ec98938_7219_1_145 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 (ec98938_7219_1_145 R)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 R (ec98938_7219_1_17 s) (ec98938_7219_1_145 R) (ec98938_7219_1_165 s) (ec98938_7219_1_195 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 R) (ec98938_7219_1_23 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 (ec98938_7219_1_17 s) (ec98938_7219_1_145 R) ec98938_7219_1_35 (ec98938_7219_1_145 R) (ec98938_7219_1_153 R))))) (ec98938_7219_1_290 s hs) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R) (Nat.add ec98938_7219_1_259 ec98938_7219_1_336) (ec98938_7219_1_159 M) (ec98938_7219_1_67 R) (ec98938_7219_1_122 ec98938_7219_1_0) (Nat.add ec98938_7219_1_140 ec98938_7219_1_184) (ec98938_7219_1_339 M R ec98938_7219_1_0 (ec98938_7219_1_159 M) ec98938_7219_1_106 (ec98938_7219_1_427 M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7219_1_331 M R) ec98938_7219_1_35 R ec98938_7219_1_140 ec98938_7219_1_184 (ec98938_7219_1_332 M R (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec98938_7219_1_431 M R)) (ec98938_7219_1_332 M R ec98938_7219_1_71 R (ec98938_7219_1_295 M) (ec98938_7219_1_335 M R))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec98938_7219_1_343 M R ec98938_7219_1_259 ec98938_7219_1_336 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7219_1_331 M R) (ec98938_7219_1_15 M) R ec98938_7219_1_174 ec98938_7219_1_185 (ec98938_7219_1_332 M R ec98938_7219_1_40 (ec98938_7219_1_15 M) (ec98938_7219_1_276 M) (ec98938_7219_1_397 M R)) (ec98938_7219_1_339 M R ec98938_7219_1_71 R (ec98938_7219_1_295 M) (ec98938_7219_1_335 M R)) hR) (ec98938_7219_1_343 M R ec98938_7219_1_219 ec98938_7219_1_289 Bool.false Bool.false (ec98938_7219_1_344 M R ec98938_7219_1_65 ec98938_7219_1_35 ec98938_7219_1_164 ec98938_7219_1_128 (ec98938_7219_1_332 M R ec98938_7219_1_18 ec98938_7219_1_65 (ec98938_7219_1_226 M) (ec98938_7219_1_409 M R)) (ec98938_7219_1_339 M R (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec98938_7219_1_431 M R)) ec98938_7219_1_194) (ec98938_7219_1_344 M R (ec98938_7219_1_159 M) (ec98938_7219_1_127 M) ec98938_7219_1_147 ec98938_7219_1_245 (ec98938_7219_1_332 M R ec98938_7219_1_0 (ec98938_7219_1_159 M) ec98938_7219_1_106 (ec98938_7219_1_427 M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_7219_1_331 M R) (ec98938_7219_1_15 M) ec98938_7219_1_65 ec98938_7219_1_173 ec98938_7219_1_170 (ec98938_7219_1_339 M R ec98938_7219_1_40 (ec98938_7219_1_15 M) (ec98938_7219_1_276 M) (ec98938_7219_1_397 M R)) (ec98938_7219_1_339 M R ec98938_7219_1_18 ec98938_7219_1_65 (ec98938_7219_1_226 M) (ec98938_7219_1_409 M R))) (ec98938_7219_1_51 M))))))

private theorem ec98938_7219_1_487 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ (nat_lit 63)) ec98938_7219_1_367) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_417 s M R ec98938_7219_1_367 Bool.false (nat_lit 63) (ec98938_7219_1_486 s M R hs hR)

private theorem ec98938_7219_1_488 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) ec98938_7219_1_371 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_370 ec98938_7219_1_371) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_370 ec98938_7219_1_371 Bool.false Bool.true (ec98938_7219_1_487 s M R hs hR)

private theorem ec98938_7219_1_489 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_308 ec98938_7219_1_382) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_465 s M R (ec98938_7219_1_454 s M R)

private theorem ec98938_7219_1_490 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_319 ec98938_7219_1_347) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_479 s M R hs hM (ec98938_7219_1_455 s M R hs hM hR)

private theorem ec98938_7219_1_491 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_358 ec98938_7219_1_309) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_481 s M R (ec98938_7219_1_463 s M R)

private theorem ec98938_7219_1_492 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_215 ec98938_7219_1_273) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_451 s M R (ec98938_7219_1_485 s M R hs hM hR)

private theorem ec98938_7219_1_493 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.mul (Nat.succ (nat_lit 28)) ec98938_7219_1_321) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_417 s M R ec98938_7219_1_321 Bool.false (nat_lit 28) (ec98938_7219_1_492 s M R hs hM hR)

private theorem ec98938_7219_1_494 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_370 ec98938_7219_1_371) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_488 s M R hs hR (ec98938_7219_1_480 s M R hR)

private theorem ec98938_7219_1_495 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_350 ec98938_7219_1_325) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_350 ec98938_7219_1_325 Bool.false Bool.false (ec98938_7219_1_417 s M R ec98938_7219_1_348 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7219_1_415 s M R) (ec98938_7219_1_146 s R) (ec98938_7219_1_247 s R) ec98938_7219_1_271 ec98938_7219_1_273 (ec98938_7219_1_422 s M R (ec98938_7219_1_121 s R) ec98938_7219_1_261 (nat_lit 32) (ec98938_7219_1_413 s M R ec98938_7219_1_162 (ec98938_7219_1_121 s R) (ec98938_7219_1_388 s M R) (ec98938_7219_1_439 s M R))) (ec98938_7219_1_438 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 R (ec98938_7219_1_216 s) (ec98938_7219_1_36 s) (ec98938_7219_1_247 s R) (ec98938_7219_1_146 s R) (ec98938_7219_1_434 s R) (ec98938_7219_1_8 R (ec98938_7219_1_17 s) (ec98938_7219_1_121 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec98938_7219_1_121 s R))) (ec98938_7219_1_306 s)))) (ec98938_7219_1_493 s M R hs hM hR)

private theorem ec98938_7219_1_496 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) ec98938_7219_1_402 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_396 ec98938_7219_1_402) (Bool.or Bool.true Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_396 ec98938_7219_1_402 Bool.true Bool.true (ec98938_7219_1_494 s M R hs hR)

private theorem ec98938_7219_1_497 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) ec98938_7219_1_386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_389 ec98938_7219_1_386) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_389 ec98938_7219_1_386 Bool.false Bool.false (ec98938_7219_1_495 s M R hs hM hR)

private theorem ec98938_7219_1_498 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_368 ec98938_7219_1_390) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_472 s M R (ec98938_7219_1_491 s M R)

private theorem ec98938_7219_1_499 :
    ∀ (s M : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) ec98938_7219_1_405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_401 ec98938_7219_1_405) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_418 s M R ec98938_7219_1_401 ec98938_7219_1_405 Bool.false Bool.false (ec98938_7219_1_498 s M R)

private theorem ec98938_7219_1_500 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_389 ec98938_7219_1_386) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_497 s M R hs hM hR (ec98938_7219_1_490 s M R hs hM hR)

private theorem ec98938_7219_1_501 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add ec98938_7219_1_401 ec98938_7219_1_405) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ ec98938_7219_1_499 s M R (ec98938_7219_1_500 s M R hs hM hR)

private theorem ec98938_7219_1_504 :
    ∀ (s M : Nat) (R : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7219_1_415 s M R) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7219_1_418 s M R

private theorem ec98938_7219_1_505_s845_oai :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → Not (@LE.le Real Real.instLE (ec98938_7219_1_294 s M) (ec98938_7219_1_247 s R)) → False :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (h : Not (@LE.le Real Real.instLE (ec98938_7219_1_294 s M) (ec98938_7219_1_247 s R))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R) (Nat.add ec98938_7219_1_428 ec98938_7219_1_432) (ec98938_7219_1_504 s M R ec98938_7219_1_428 ec98938_7219_1_432 Bool.true Bool.false (ec98938_7219_1_496 s M R hs hR (ec98938_7219_1_504 s M R ec98938_7219_1_352 ec98938_7219_1_393 Bool.true Bool.false (ec98938_7219_1_417 s M R ec98938_7219_1_349 Bool.true (nat_lit 31) (ec98938_7219_1_420 s M R (ec98938_7219_1_503 s R) (ec98938_7219_1_502 s M) ec98938_7219_1_274 ec98938_7219_1_279 (ec98938_7219_1_413 s M R ec98938_7219_1_171 (ec98938_7219_1_503 s R) (ec98938_7219_1_395 s M R) (ec98938_7219_1_437 s M R)) (ec98938_7219_1_412 s M R ec98938_7219_1_180 (ec98938_7219_1_502 s M) (ec98938_7219_1_399 s M R) (ec98938_7219_1_435 s M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 (ec98938_7219_1_502 s M) (ec98938_7219_1_503 s R) h))) (ec98938_7219_1_489 s M R))) (ec98938_7219_1_501 s M R hs hM hR)) ((by decide +kernel))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_505_s845_oai := @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_505_s845_oai
